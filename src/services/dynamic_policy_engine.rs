use cel::Program;
use regex::RegexBuilder;
use serde_json::Value as JsonValue;
use std::borrow::Cow;

/// Result enum for policy evaluation
#[derive(Debug, PartialEq)]
pub enum PolicyEngineError {
    CompilationError(String),
    EvaluationError(String),
    TypeMismatch(String),
}

// --- AUDIT-M03-005 evaluation budgets ---------------------------------------
//
// Rule expressions originate from signed `[immutable]` standard zones but are
// still attacker-influencable content (compromised/malicious issuer, socially
// engineered `.standard` files), and they are evaluated against
// attacker-controlled voucher state. cel-parser/cel-interpreter recursion has
// no built-in depth guard and overflows the thread stack at very small
// nesting depths (measured: paren nesting depth 12 evaluates fine, depth 16
// aborts the whole process with an uncatchable stack-overflow SIGABRT).
// Therefore a cheap STATIC pre-scan runs BEFORE any parsing, and the own AST
// walk enforces recursion/iteration budgets as defense-in-depth.

/// Maximum characters accepted for a single rule expression. Real-world
/// standards use expressions well below this bound; it only rejects
/// pathological inputs.
const MAX_RULE_EXPRESSION_CHARS: usize = 4096;

/// Maximum structural nesting depth of a rule expression. Must stay far below
/// the measured parser stack-overflow cliff (>12) while comfortably above any
/// realistic business rule (~4); also keeps wasm32's small stacks safe.
const MAX_RULE_NESTING_DEPTH: usize = 8;

/// Maximum recursion depth of the project-owned strict AST pre-check.
const MAX_AST_RECURSION_DEPTH: usize = 64;

/// Maximum total comprehension iterations per rule evaluation.
/// Covers 2-3 chained comprehensions over a full-depth voucher chain (`MAX_PATH_DEPTH + 1 = 257`)
/// while capping quadratic blowup on maliciously nested lists (`#13f`).
const MAX_COMPREHENSION_ITERATIONS: usize = 1024;

/// Maximum total operator / field-select tokens in a single rule expression.
/// Prevents unparenthesized left-recursive chains (`1+1+...`, `a.b.c...`) from
/// recursing `cel-parser` beyond `MAX_AST_RECURSION_DEPTH`.
const MAX_RULE_OPERATOR_TOKENS: usize = 64;

/// Maximum byte size of an intermediate or concatenated CEL string value.
const MAX_CEL_STRING_BYTES: usize = 65_536;

/// Maximum number of elements in an intermediate or concatenated CEL array value.
const MAX_CEL_ARRAY_LEN: usize = 1024;

/// Maximum cumulative estimated byte budget for intermediate CEL composite values.
const MAX_CEL_VALUE_BYTES: usize = 262_144;

/// Maximum number of entries in an intermediate or literal CEL map value.
const MAX_CEL_MAP_LEN: usize = MAX_CEL_ARRAY_LEN;

/// Maximum cumulative heap allocations allowed across a single rule evaluation (1 MiB).
const MAX_CEL_TOTAL_ALLOC_BYTES: usize = 1_048_576;

/// Maximum AST nodes permitted in a single compiled CEL expression.
const MAX_AST_NODES: usize = 2048;

/// Maximum `,` and `:` separators permitted in raw CEL expression text.
const MAX_RULE_SEPARATORS: usize = 2048;

/// Maximum recursive structural nodes compared across a single `cel_values_equal` call.
const MAX_CEL_EQUALITY_NODES: usize = 8192;

/// Maximum characters accepted for a regex pattern in CEL `matches` (ReDoS prevention).
const MAX_REGEX_PATTERN_CHARS: usize = 128;

/// Maximum compiled size in bytes for a regex in CEL `matches` (memory exhaustion prevention).
const MAX_REGEX_COMPILED_SIZE_BYTES: usize = 2048;

/// Maximum custom CEL rules allowed in a single voucher standard (`A11`).
pub const MAX_CUSTOM_RULES: usize = 32;

#[derive(Clone, Copy)]
pub(crate) struct EvalBudget {
    iter_remaining: usize,
    alloc_remaining: usize,
}

impl EvalBudget {
    pub(crate) fn new() -> Self {
        Self {
            iter_remaining: MAX_COMPREHENSION_ITERATIONS,
            alloc_remaining: MAX_CEL_TOTAL_ALLOC_BYTES,
        }
    }

    fn charge_alloc(&mut self, bytes: usize) -> Result<(), PolicyEngineError> {
        if bytes > self.alloc_remaining {
            return Err(PolicyEngineError::EvaluationError(format!(
                "CEL evaluation exceeds maximum allowed byte budget ({MAX_CEL_TOTAL_ALLOC_BYTES} bytes)"
            )));
        }
        self.alloc_remaining -= bytes;
        Ok(())
    }
}

fn json_type_name(val: &JsonValue) -> &'static str {
    match val {
        JsonValue::Null => "null",
        JsonValue::Bool(_) => "boolean",
        JsonValue::Number(_) => "number",
        JsonValue::String(_) => "string",
        JsonValue::Array(_) => "array",
        JsonValue::Object(_) => "map",
    }
}

#[derive(Clone, Copy)]
enum CelNum {
    Int(i64),
    UInt(u64),
    Float(f64),
}

/// Lightweight, zero-heap lexical environment for AST pre-checks.
/// Eliminates HashMap allocations and cloning of voucher trees.
enum AstEnv<'a> {
    Root {
        voucher: &'a JsonValue,
    },
    Scope {
        parent: &'a AstEnv<'a>,
        var_name: &'a str,
        var_value: &'a JsonValue,
    },
}

impl<'a> AstEnv<'a> {
    fn get(&self, name: &str) -> Option<&'a JsonValue> {
        match self {
            AstEnv::Root { voucher } => match name {
                "Voucher" => Some(voucher),
                _ => None,
            },
            AstEnv::Scope {
                parent,
                var_name,
                var_value,
            } => {
                if *var_name == name {
                    Some(var_value)
                } else {
                    parent.get(name)
                }
            }
        }
    }
}

/// The policy engine evaluates CEL rules against a given state
pub struct DynamicPolicyEngine;

impl DynamicPolicyEngine {
    /// Checks static expression budgets, compiles `expression` via `cel::Program::compile`
    /// (with `catch_unwind` defense-in-depth on unwind targets), and statically validates the AST.
    fn compile_and_validate_ast(expression: &str) -> Result<Program, PolicyEngineError> {
        Self::check_expression_budget(expression)?;

        let program = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            Program::compile(expression)
                .map_err(|e| PolicyEngineError::CompilationError(format!("{:?}", e)))
        }))
        .map_err(|_| {
            PolicyEngineError::CompilationError(
                "CEL parser aborted on malformed syntax or invalid tokens".into(),
            )
        })??;

        // S03-F3: statically validate the entire AST (including short-circuited
        // branches) before execution so unsupported syntax/types cannot hide
        // behind dead branches.
        let mut node_count = 0usize;
        Self::validate_ast_static(program.expression(), 0, &mut node_count)?;
        Ok(program)
    }

    /// Evaluates a single CEL expression against the provided voucher JSON state.
    pub fn evaluate_rule(
        expression: &str,
        voucher_state: &JsonValue,
    ) -> Result<bool, PolicyEngineError> {
        let mut budget = EvalBudget::new();
        Self::evaluate_rule_with_budget(expression, voucher_state, &mut budget)
    }

    pub(crate) fn evaluate_rule_with_budget(
        expression: &str,
        voucher_state: &JsonValue,
        budget: &mut EvalBudget,
    ) -> Result<bool, PolicyEngineError> {
        let program = Self::compile_and_validate_ast(expression)?;

        let env = AstEnv::Root {
            voucher: voucher_state,
        };

        // Evaluate the validated AST under strict recursion, memory, regex, and
        // comprehension-iteration budgets with deterministic fail-closed semantics.
        let val = Self::eval_and_check_ast(program.expression(), &env, 0, budget)?;
        match val.as_ref() {
            JsonValue::Bool(b) => Ok(*b),
            _ => Err(PolicyEngineError::TypeMismatch(
                "Expression did not evaluate to a boolean".into(),
            )),
        }
    }

    /// Validates CEL syntax and enforces the static expression length, nesting,
    /// and AST recursion/construct budgets before invoking `cel_interpreter::Program::compile`.
    pub fn validate_cel_syntax(expression: &str) -> Result<(), PolicyEngineError> {
        Self::compile_and_validate_ast(expression).map(|_| ())
    }

    fn validate_cel_escape(bytes: &[u8], i: &mut usize) -> Result<(), PolicyEngineError> {
        *i += 1;
        if *i >= bytes.len() {
            return Err(PolicyEngineError::CompilationError(
                "Unterminated escape in string literal".into(),
            ));
        }
        match bytes[*i] {
            b'a' | b'b' | b'f' | b'n' | b'r' | b't' | b'v' | b'"' | b'\'' | b'\\' | b'?' | b'`' => {
                *i += 1;
                Ok(())
            }
            b'x' | b'X' => {
                if bytes
                    .get(*i + 1..*i + 3)
                    .is_some_and(|s| s.iter().all(u8::is_ascii_hexdigit))
                {
                    *i += 3;
                    Ok(())
                } else {
                    Err(PolicyEngineError::CompilationError(
                        "Invalid hex escape sequence in string literal".into(),
                    ))
                }
            }
            b'u' => {
                if bytes
                    .get(*i + 1..*i + 5)
                    .is_some_and(|s| s.iter().all(u8::is_ascii_hexdigit))
                {
                    *i += 5;
                    Ok(())
                } else {
                    Err(PolicyEngineError::CompilationError(
                        "Invalid \\u escape sequence in string literal".into(),
                    ))
                }
            }
            b'U' => {
                if bytes
                    .get(*i + 1..*i + 9)
                    .is_some_and(|s| s.iter().all(u8::is_ascii_hexdigit))
                {
                    *i += 9;
                    Ok(())
                } else {
                    Err(PolicyEngineError::CompilationError(
                        "Invalid \\U escape sequence in string literal".into(),
                    ))
                }
            }
            b'0'..=b'3' => {
                if bytes
                    .get(*i + 1..*i + 3)
                    .is_some_and(|s| s.iter().all(|b| matches!(b, b'0'..=b'7')))
                {
                    *i += 3;
                    Ok(())
                } else {
                    Err(PolicyEngineError::CompilationError(
                        "Invalid octal escape sequence in string literal".into(),
                    ))
                }
            }
            _ => Err(PolicyEngineError::CompilationError(
                "Invalid escape sequence in string literal".into(),
            )),
        }
    }

    fn scan_cel_string(
        _expression: &str,
        bytes: &[u8],
        idx: &mut usize,
        is_raw: bool,
    ) -> Result<(), PolicyEngineError> {
        let mut i = *idx;
        let q = bytes[i];
        let is_triple = bytes.get(i..i + 3) == Some(&[q, q, q]);

        if is_triple {
            i += 3;
            let mut closed = false;
            while i < bytes.len() {
                if !is_raw && bytes[i] == b'\\' {
                    Self::validate_cel_escape(bytes, &mut i)?;
                    continue;
                }
                if bytes.get(i..i + 3) == Some(&[q, q, q]) {
                    i += 3;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(PolicyEngineError::CompilationError(
                    "Unterminated triple-quoted string literal".into(),
                ));
            }
        } else {
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if !is_raw && bytes[i] == b'\\' {
                    Self::validate_cel_escape(bytes, &mut i)?;
                    continue;
                }
                if bytes[i] == b'\n' || bytes[i] == b'\r' {
                    return Err(PolicyEngineError::CompilationError(
                        "Unterminated single-line string literal".into(),
                    ));
                }
                if bytes[i] == q {
                    i += 1;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(PolicyEngineError::CompilationError(
                    "Unterminated string literal".into(),
                ));
            }
        }
        *idx = i;
        Ok(())
    }

    /// AUDIT-M03-005 / S03-F1 / S03-R1: cheap lexer-accurate static budget scan over the raw
    /// expression string, executed in a single pass BEFORE `Program::compile`.
    /// Bounds expression length, structural bracket nesting, ternary depth, and operator chain
    /// length while validating `//` comments, backtick-escaped identifiers (`` `...` ``),
    /// numeric tokens, raw strings (`r'...'`, `r"..."`, `br'...'`, `rb'...'`), triple-quoted
    /// strings (`'''...'''`, `"""..."""`), and standard escaped strings against `CEL.g4`.
    fn check_expression_budget(expression: &str) -> Result<(), PolicyEngineError> {
        if expression.chars().count() > MAX_RULE_EXPRESSION_CHARS {
            return Err(PolicyEngineError::CompilationError(format!(
                "Rule expression exceeds maximum length of {MAX_RULE_EXPRESSION_CHARS} characters"
            )));
        }

        let bytes = expression.as_bytes();
        let mut i = 0usize;
        let mut depth = 0usize;
        let mut ternary_count = 0usize;
        let mut op_count = 0usize;
        let mut sep_count = 0usize;
        let mut prev_token_was_ident = false;
        let mut has_token = false;

        while i < bytes.len() {
            // Skip ASCII whitespace without changing `prev_token_was_ident` (allows `func ()`).
            if bytes[i].is_ascii_whitespace() {
                i += 1;
                continue;
            }

            // Skip CEL line comments (`// ... \n`) without altering quote state.
            if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }

            has_token = true;

            // Validate backtick-escaped identifiers (`...`) strictly against `CEL.g4` (`ESC_IDENTIFIER`).
            if bytes[i] == b'`' {
                i += 1;
                let start = i;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'`' {
                        if i == start {
                            return Err(PolicyEngineError::CompilationError(
                                "Empty backtick identifier".into(),
                            ));
                        }
                        i += 1;
                        closed = true;
                        break;
                    }
                    if !(bytes[i].is_ascii_alphanumeric()
                        || matches!(bytes[i], b'_' | b'.' | b'-' | b'/' | b' '))
                    {
                        return Err(PolicyEngineError::CompilationError(
                            "Invalid character in backtick identifier".into(),
                        ));
                    }
                    i += 1;
                }
                if !closed {
                    return Err(PolicyEngineError::CompilationError(
                        "Unterminated backtick identifier".into(),
                    ));
                }
                prev_token_was_ident = true;
                continue;
            }

            // Consume numeric literals matching CEL.g4 (`'0x' HEXDIGIT+` lowercase only).
            if bytes[i].is_ascii_digit() {
                if bytes[i] == b'0'
                    && bytes.get(i + 1) == Some(&b'x')
                    && bytes.get(i + 2).is_some_and(u8::is_ascii_hexdigit)
                {
                    i += 2;
                    while bytes.get(i).is_some_and(|b| b.is_ascii_hexdigit()) {
                        i += 1;
                    }
                    if matches!(bytes.get(i), Some(b'u' | b'U')) {
                        i += 1;
                    }
                } else {
                    while bytes.get(i).is_some_and(|b| b.is_ascii_digit()) {
                        i += 1;
                    }
                    let mut is_float = false;
                    if bytes.get(i) == Some(&b'.')
                        && bytes.get(i + 1).is_some_and(|b| b.is_ascii_digit())
                    {
                        is_float = true;
                        i += 1;
                        while bytes.get(i).is_some_and(|b| b.is_ascii_digit()) {
                            i += 1;
                        }
                    }
                    if matches!(bytes.get(i), Some(b'e' | b'E')) {
                        let exp_digit_pos = if matches!(bytes.get(i + 1), Some(b'+' | b'-')) {
                            i + 2
                        } else {
                            i + 1
                        };
                        if bytes.get(exp_digit_pos).is_some_and(|b| b.is_ascii_digit()) {
                            is_float = true;
                            i = exp_digit_pos;
                            while bytes.get(i).is_some_and(|b| b.is_ascii_digit()) {
                                i += 1;
                            }
                        }
                    }
                    if !is_float && matches!(bytes.get(i), Some(b'u' | b'U')) {
                        i += 1;
                    }
                }
                prev_token_was_ident = false;
                continue;
            }

            // Consume ASCII identifiers and check whether an immediately following quote uses
            // standalone `(b|B)?(r|R)` / `(r|R)(b|B)` raw-string prefix semantics.
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let start = i;
                while bytes
                    .get(i)
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
                {
                    i += 1;
                }
                if &bytes[start..i] == b"in" {
                    op_count += 1;
                    if op_count > MAX_RULE_OPERATOR_TOKENS {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum operator count of {MAX_RULE_OPERATOR_TOKENS}"
                        )));
                    }
                    prev_token_was_ident = false;
                } else if matches!(bytes.get(i), Some(b'\'' | b'"')) {
                    match &bytes[start..i] {
                        [b'r' | b'R'] => {
                            Self::scan_cel_string(expression, bytes, &mut i, true)?;
                            prev_token_was_ident = false;
                        }
                        [b'b' | b'B'] | [b'b' | b'B', b'r' | b'R'] | [b'r' | b'R', b'b' | b'B'] => {
                            return Err(PolicyEngineError::EvaluationError(
                                "Bytes literals are not supported by the policy engine".into(),
                            ));
                        }
                        _ => {
                            return Err(PolicyEngineError::CompilationError(
                                "Invalid string literal prefix".into(),
                            ));
                        }
                    }
                } else {
                    prev_token_was_ident = true;
                }
                continue;
            }

            if bytes[i] == b'\'' || bytes[i] == b'"' {
                Self::scan_cel_string(expression, bytes, &mut i, false)?;
                prev_token_was_ident = false;
                continue;
            }

            if matches!(
                bytes.get(i..i + 2),
                Some(b"&&" | b"||" | b"==" | b"!=" | b"<=" | b">=")
            ) {
                op_count += 1;
                if op_count > MAX_RULE_OPERATOR_TOKENS {
                    return Err(PolicyEngineError::CompilationError(format!(
                        "Rule expression exceeds maximum operator count of {MAX_RULE_OPERATOR_TOKENS}"
                    )));
                }
                prev_token_was_ident = false;
                i += 2;
                continue;
            }

            match bytes[i] {
                b'(' | b'[' | b'{' => {
                    if bytes[i] == b'(' && !prev_token_was_ident {
                        let mut k = i + 1;
                        while k < bytes.len() {
                            if bytes[k].is_ascii_whitespace() {
                                k += 1;
                            } else if bytes[k] == b'/' && bytes.get(k + 1) == Some(&b'/') {
                                k += 2;
                                while k < bytes.len() && bytes[k] != b'\n' {
                                    k += 1;
                                }
                            } else {
                                break;
                            }
                        }
                        if bytes.get(k) == Some(&b')') {
                            return Err(PolicyEngineError::CompilationError(
                                "Empty parenthesized expression '()' is not allowed".into(),
                            ));
                        }
                    }
                    depth += 1;
                    if depth + ternary_count > MAX_RULE_NESTING_DEPTH {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum nesting depth of \
                             {MAX_RULE_NESTING_DEPTH}"
                        )));
                    }
                    op_count += 1;
                    if op_count > MAX_RULE_OPERATOR_TOKENS {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum operator count of \
                             {MAX_RULE_OPERATOR_TOKENS}"
                        )));
                    }
                }
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b'?' => {
                    ternary_count += 1;
                    op_count += 1;
                    if depth + ternary_count > MAX_RULE_NESTING_DEPTH {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum nesting depth of \
                             {MAX_RULE_NESTING_DEPTH}"
                        )));
                    }
                    if op_count > MAX_RULE_OPERATOR_TOKENS {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum operator count of \
                             {MAX_RULE_OPERATOR_TOKENS}"
                        )));
                    }
                }
                b',' | b':' => {
                    sep_count += 1;
                    if sep_count > MAX_RULE_SEPARATORS {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum separator count of {MAX_RULE_SEPARATORS}"
                        )));
                    }
                }
                b'.' | b'+' | b'-' | b'*' | b'/' | b'%' | b'<' | b'>' | b'!' => {
                    op_count += 1;
                    if op_count > MAX_RULE_OPERATOR_TOKENS {
                        return Err(PolicyEngineError::CompilationError(format!(
                            "Rule expression exceeds maximum operator count of \
                             {MAX_RULE_OPERATOR_TOKENS}"
                        )));
                    }
                }
                _ => {}
            }
            prev_token_was_ident = false;
            i += 1;
        }

        if !has_token {
            return Err(PolicyEngineError::CompilationError(
                "Empty CEL expression is not allowed".into(),
            ));
        }

        Ok(())
    }

    fn check_json_value_size(
        val: &JsonValue,
        max_bytes: usize,
    ) -> Result<usize, PolicyEngineError> {
        let mut total = 0usize;
        let mut stack = vec![val];
        while let Some(v) = stack.pop() {
            match v {
                JsonValue::String(s) => {
                    if s.len() > MAX_CEL_STRING_BYTES {
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "CEL string value exceeds maximum allowed size ({MAX_CEL_STRING_BYTES} bytes)"
                        )));
                    }
                    total = total.saturating_add(32).saturating_add(s.len());
                }
                JsonValue::Array(arr) => {
                    if arr.len() > MAX_CEL_ARRAY_LEN {
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "CEL array length exceeds maximum allowed limit ({MAX_CEL_ARRAY_LEN})"
                        )));
                    }
                    total = total.saturating_add(24);
                    for item in arr {
                        stack.push(item);
                    }
                }
                JsonValue::Object(map) => {
                    if map.len() > MAX_CEL_MAP_LEN {
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "CEL map length exceeds maximum allowed limit ({MAX_CEL_MAP_LEN})"
                        )));
                    }
                    total = total.saturating_add(48);
                    for (k, v) in map {
                        total = total.saturating_add(32).saturating_add(k.len());
                        stack.push(v);
                    }
                }
                _ => {
                    total = total.saturating_add(16);
                }
            }
            if total > max_bytes {
                return Err(PolicyEngineError::EvaluationError(format!(
                    "CEL intermediate value exceeds maximum allowed byte budget ({max_bytes} bytes)"
                )));
            }
        }
        Ok(total)
    }

    /// S03-F3: unconditional whole-AST static validation executed BEFORE
    /// `eval_and_check_ast`. Rejects unsupported AST nodes, literals, operators,
    /// and invalid arities even inside dead short-circuit branches.
    fn validate_ast_static(
        ided_expr: &cel::IdedExpr,
        depth: usize,
        node_count: &mut usize,
    ) -> Result<(), PolicyEngineError> {
        use cel::common::ast::{EntryExpr, Expr};
        use cel::common::value::CelVal;

        if depth > MAX_AST_RECURSION_DEPTH {
            return Err(PolicyEngineError::EvaluationError(format!(
                "AST recursion depth exceeds evaluation budget ({MAX_AST_RECURSION_DEPTH})"
            )));
        }
        *node_count += 1;
        if *node_count > MAX_AST_NODES {
            return Err(PolicyEngineError::CompilationError(format!(
                "CEL AST node count exceeds evaluation budget ({MAX_AST_NODES})"
            )));
        }

        match &ided_expr.expr {
            Expr::Unspecified => Err(PolicyEngineError::EvaluationError(
                "Unspecified expression is not supported".into(),
            )),
            Expr::Struct(_) => Err(PolicyEngineError::EvaluationError(
                "Message/struct literals are not supported by the policy engine".into(),
            )),
            Expr::Ident(_) => Ok(()),
            Expr::Literal(val) => match val {
                CelVal::Bytes(_) => Err(PolicyEngineError::EvaluationError(
                    "Bytes literals are not supported by the policy engine".into(),
                )),
                CelVal::Double(d) if !d.is_finite() => Err(PolicyEngineError::EvaluationError(
                    "Non-finite float literals are not supported".into(),
                )),
                CelVal::Boolean(_)
                | CelVal::Double(_)
                | CelVal::Int(_)
                | CelVal::Null
                | CelVal::String(_)
                | CelVal::UInt(_) => Ok(()),
                _ => Err(PolicyEngineError::EvaluationError(
                    "Unsupported CEL literal type".into(),
                )),
            },
            Expr::Select(select) => {
                Self::validate_ast_static(&select.operand, depth + 1, node_count)
            }
            Expr::List(list) => {
                if list.elements.len() > MAX_CEL_ARRAY_LEN {
                    return Err(PolicyEngineError::CompilationError(format!(
                        "CEL list literal exceeds maximum length ({MAX_CEL_ARRAY_LEN})"
                    )));
                }
                for elem in &list.elements {
                    Self::validate_ast_static(elem, depth + 1, node_count)?;
                }
                Ok(())
            }
            Expr::Map(map) => {
                if map.entries.len() > MAX_CEL_MAP_LEN {
                    return Err(PolicyEngineError::CompilationError(format!(
                        "CEL map literal exceeds maximum length ({MAX_CEL_MAP_LEN})"
                    )));
                }
                for entry in &map.entries {
                    match &entry.expr {
                        EntryExpr::MapEntry(me) => {
                            Self::validate_ast_static(&me.key, depth + 1, node_count)?;
                            Self::validate_ast_static(&me.value, depth + 1, node_count)?;
                        }
                        EntryExpr::StructField(_) => {
                            return Err(PolicyEngineError::EvaluationError(
                                "Struct field entries are not supported in map literals".into(),
                            ));
                        }
                    }
                }
                Ok(())
            }
            Expr::Comprehension(comp) => {
                Self::validate_ast_static(&comp.iter_range, depth + 1, node_count)?;
                Self::validate_ast_static(&comp.accu_init, depth + 1, node_count)?;
                Self::validate_ast_static(&comp.loop_cond, depth + 1, node_count)?;
                Self::validate_ast_static(&comp.loop_step, depth + 1, node_count)?;
                Self::validate_ast_static(&comp.result, depth + 1, node_count)
            }
            Expr::Call(call) => {
                let name = call.func_name.as_str();
                let valid_arity = match name {
                    "_[_]" | "_&&_" | "_||_" | "_==_" | "_!=_" | "_<_" | "_<=_" | "_>_"
                    | "_>=_" | "_+_" | "_-_" | "_*_" | "_/_" | "_%_" | "@in" | "check_decimals" => {
                        call.target.is_none() && call.args.len() == 2
                    }
                    "!_" | "@not_strictly_false" => call.target.is_none() && call.args.len() == 1,
                    "_?_:_" => call.target.is_none() && call.args.len() == 3,
                    "matches" | "contains" | "startsWith" | "endsWith" => {
                        (call.target.is_some() && call.args.len() == 1)
                            || (call.target.is_none() && call.args.len() == 2)
                    }
                    "size" => {
                        (call.target.is_some() && call.args.is_empty())
                            || (call.target.is_none() && call.args.len() == 1)
                    }
                    _ => {
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "unknown or unsupported CEL function: '{}'",
                            name
                        )));
                    }
                };
                if !valid_arity {
                    return Err(PolicyEngineError::CompilationError(format!(
                        "Invalid argument count or target for CEL function '{}'",
                        name
                    )));
                }
                if let Some(target) = &call.target {
                    Self::validate_ast_static(target, depth + 1, node_count)?;
                }
                for arg in &call.args {
                    Self::validate_ast_static(arg, depth + 1, node_count)?;
                }
                Ok(())
            }
        }
    }

    /// Evaluates the parsed AST strictly against JSON environment to enforce fail-closed semantics
    /// for missing keys, out-of-bounds indices, unsupported operations, and resource budgets.
    fn eval_and_check_ast<'a>(
        ided_expr: &cel::IdedExpr,
        env: &'a AstEnv<'a>,
        depth: usize,
        budget: &mut EvalBudget,
    ) -> Result<Cow<'a, JsonValue>, PolicyEngineError> {
        use cel::common::ast::{EntryExpr, Expr};
        use cel::common::value::CelVal;

        // AUDIT-M03-005 defense-in-depth: bound our own recursion regardless of
        // what the parser accepted.
        if depth > MAX_AST_RECURSION_DEPTH {
            return Err(PolicyEngineError::EvaluationError(format!(
                "AST recursion depth exceeds evaluation budget ({MAX_AST_RECURSION_DEPTH})"
            )));
        }

        match &ided_expr.expr {
            Expr::Unspecified => Err(PolicyEngineError::EvaluationError(
                "Unspecified expression is not supported".into(),
            )),
            Expr::Literal(val) => match val {
                CelVal::String(s) => {
                    budget.charge_alloc(32usize.saturating_add(s.len()))?;
                    Ok(Cow::Owned(JsonValue::String(s.clone())))
                }
                CelVal::Boolean(b) => Ok(Cow::Owned(JsonValue::Bool(*b))),
                CelVal::Int(i) => Ok(Cow::Owned(JsonValue::Number((*i).into()))),
                CelVal::UInt(u) => Ok(Cow::Owned(JsonValue::Number((*u).into()))),
                CelVal::Double(d) => {
                    if let Some(n) = serde_json::Number::from_f64(*d) {
                        Ok(Cow::Owned(JsonValue::Number(n)))
                    } else {
                        Err(PolicyEngineError::EvaluationError(
                            "Non-finite float literals are not supported".into(),
                        ))
                    }
                }
                CelVal::Bytes(_) => Err(PolicyEngineError::EvaluationError(
                    "Bytes literals are not supported by the policy engine".into(),
                )),
                CelVal::Null => Ok(Cow::Owned(JsonValue::Null)),
                _ => Err(PolicyEngineError::EvaluationError(
                    "Unsupported CEL literal type".into(),
                )),
            },
            Expr::Ident(name) => env.get(name).map(Cow::Borrowed).ok_or_else(|| {
                PolicyEngineError::EvaluationError(format!("NoSuchKey(\"{name}\")"))
            }),
            Expr::Select(select) => {
                let target = Self::eval_and_check_ast(&select.operand, env, depth + 1, budget)?;
                if select.test {
                    // has(target.field)
                    let present = matches!(
                        target.as_ref(),
                        JsonValue::Object(map) if map.contains_key(&select.field)
                    );
                    Ok(Cow::Owned(JsonValue::Bool(present)))
                } else {
                    match target {
                        Cow::Borrowed(JsonValue::Object(map)) => {
                            map.get(&select.field).map(Cow::Borrowed).ok_or_else(|| {
                                PolicyEngineError::EvaluationError(format!(
                                    "NoSuchKey(\"{}\")",
                                    select.field
                                ))
                            })
                        }
                        Cow::Owned(JsonValue::Object(mut map)) => {
                            map.remove(&select.field).map(Cow::Owned).ok_or_else(|| {
                                PolicyEngineError::EvaluationError(format!(
                                    "NoSuchKey(\"{}\")",
                                    select.field
                                ))
                            })
                        }
                        _ => Err(PolicyEngineError::EvaluationError(format!(
                            "NoSuchKey(\"{}\")",
                            select.field
                        ))),
                    }
                }
            }
            Expr::Call(call) => {
                let func_name = call.func_name.as_str();

                if func_name == "_[_]" {
                    if call.args.len() != 2 {
                        return Err(PolicyEngineError::CompilationError(
                            "Invalid index call args length".into(),
                        ));
                    }
                    let target = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let idx_val = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;

                    match target {
                        Cow::Borrowed(JsonValue::Object(map)) => match idx_val.as_ref() {
                            JsonValue::String(k) => {
                                map.get(k).map(Cow::Borrowed).ok_or_else(|| {
                                    PolicyEngineError::EvaluationError(format!(
                                        "NoSuchKey(\"{k}\")"
                                    ))
                                })
                            }
                            _ => Err(PolicyEngineError::CompilationError(
                                "Map bracket index must evaluate to a string".into(),
                            )),
                        },
                        Cow::Owned(JsonValue::Object(mut map)) => match idx_val.as_ref() {
                            JsonValue::String(k) => {
                                map.remove(k).map(Cow::Owned).ok_or_else(|| {
                                    PolicyEngineError::EvaluationError(format!(
                                        "NoSuchKey(\"{k}\")"
                                    ))
                                })
                            }
                            _ => Err(PolicyEngineError::CompilationError(
                                "Map bracket index must evaluate to a string".into(),
                            )),
                        },
                        Cow::Borrowed(JsonValue::Array(arr)) => {
                            let idx = Self::parse_container_index(idx_val.as_ref(), "Array")?;
                            arr.get(idx).map(Cow::Borrowed).ok_or_else(|| {
                                PolicyEngineError::EvaluationError(format!(
                                    "IndexOutOfBounds({idx})"
                                ))
                            })
                        }
                        Cow::Owned(JsonValue::Array(mut arr)) => {
                            let idx = Self::parse_container_index(idx_val.as_ref(), "Array")?;
                            if idx < arr.len() {
                                Ok(Cow::Owned(arr.swap_remove(idx)))
                            } else {
                                Err(PolicyEngineError::EvaluationError(format!(
                                    "IndexOutOfBounds({idx})"
                                )))
                            }
                        }
                        Cow::Borrowed(JsonValue::String(s)) => {
                            let idx = Self::parse_container_index(idx_val.as_ref(), "String")?;
                            if idx >= s.len()
                                || !s.is_char_boundary(idx)
                                || !s.as_bytes()[idx].is_ascii()
                            {
                                return Err(PolicyEngineError::EvaluationError(format!(
                                    "StringIndexUndefined({idx}): string indexing is only \
                                     defined for in-range single-byte character positions"
                                )));
                            }
                            budget.charge_alloc(33)?;
                            Ok(Cow::Owned(JsonValue::String(
                                (s.as_bytes()[idx] as char).to_string(),
                            )))
                        }
                        Cow::Owned(JsonValue::String(s)) => {
                            let idx = Self::parse_container_index(idx_val.as_ref(), "String")?;
                            if idx >= s.len()
                                || !s.is_char_boundary(idx)
                                || !s.as_bytes()[idx].is_ascii()
                            {
                                return Err(PolicyEngineError::EvaluationError(format!(
                                    "StringIndexUndefined({idx}): string indexing is only \
                                     defined for in-range single-byte character positions"
                                )));
                            }
                            budget.charge_alloc(33)?;
                            Ok(Cow::Owned(JsonValue::String(
                                (s.as_bytes()[idx] as char).to_string(),
                            )))
                        }
                        _ => Err(PolicyEngineError::EvaluationError(
                            "Cannot index into non-container type".into(),
                        )),
                    }
                } else if func_name == "_&&_" {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    match lhs.as_ref() {
                        JsonValue::Bool(false) => Ok(Cow::Owned(JsonValue::Bool(false))),
                        JsonValue::Bool(true) => {
                            let rhs =
                                Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                            match rhs.as_ref() {
                                JsonValue::Bool(b) => Ok(Cow::Owned(JsonValue::Bool(*b))),
                                _ => Err(PolicyEngineError::TypeMismatch(
                                    "Logical '&&' operands must evaluate to booleans".into(),
                                )),
                            }
                        }
                        _ => Err(PolicyEngineError::TypeMismatch(
                            "Logical '&&' operands must evaluate to booleans".into(),
                        )),
                    }
                } else if func_name == "_||_" {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    match lhs.as_ref() {
                        JsonValue::Bool(true) => Ok(Cow::Owned(JsonValue::Bool(true))),
                        JsonValue::Bool(false) => {
                            let rhs =
                                Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                            match rhs.as_ref() {
                                JsonValue::Bool(b) => Ok(Cow::Owned(JsonValue::Bool(*b))),
                                _ => Err(PolicyEngineError::TypeMismatch(
                                    "Logical '||' operands must evaluate to booleans".into(),
                                )),
                            }
                        }
                        _ => Err(PolicyEngineError::TypeMismatch(
                            "Logical '||' operands must evaluate to booleans".into(),
                        )),
                    }
                } else if func_name == "!_" {
                    let arg = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    match arg.as_ref() {
                        JsonValue::Bool(b) => Ok(Cow::Owned(JsonValue::Bool(!*b))),
                        _ => Err(PolicyEngineError::TypeMismatch(
                            "Logical '!' operand must evaluate to a boolean".into(),
                        )),
                    }
                } else if func_name == "_?_:_" {
                    let cond = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    match cond.as_ref() {
                        JsonValue::Bool(true) => {
                            Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)
                        }
                        JsonValue::Bool(false) => {
                            Self::eval_and_check_ast(&call.args[2], env, depth + 1, budget)
                        }
                        _ => Err(PolicyEngineError::TypeMismatch(
                            "Ternary '?:' condition must evaluate to a boolean".into(),
                        )),
                    }
                } else if func_name == "_==_" {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let rhs = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    Ok(Cow::Owned(JsonValue::Bool(Self::cel_values_equal(
                        lhs.as_ref(),
                        rhs.as_ref(),
                    ))))
                } else if func_name == "_!=_" {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let rhs = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    Ok(Cow::Owned(JsonValue::Bool(!Self::cel_values_equal(
                        lhs.as_ref(),
                        rhs.as_ref(),
                    ))))
                } else if matches!(func_name, "_<_" | "_<=_" | "_>_" | "_>=_") {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let rhs = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    match (lhs.as_ref(), rhs.as_ref()) {
                        (JsonValue::Number(n1), JsonValue::Number(n2)) => {
                            let c1 = Self::cel_num_from_json(n1).ok_or_else(|| {
                                PolicyEngineError::TypeMismatch("Unsupported number type".into())
                            })?;
                            let c2 = Self::cel_num_from_json(n2).ok_or_else(|| {
                                PolicyEngineError::TypeMismatch("Unsupported number type".into())
                            })?;
                            let ord = Self::cel_numbers_cmp(c1, c2).ok_or_else(|| {
                                PolicyEngineError::EvaluationError(
                                    "Numeric values are not comparable".into(),
                                )
                            })?;
                            let res = match func_name {
                                "_<_" => ord == std::cmp::Ordering::Less,
                                "_<=_" => ord != std::cmp::Ordering::Greater,
                                "_>_" => ord == std::cmp::Ordering::Greater,
                                "_>=_" => ord != std::cmp::Ordering::Less,
                                _ => false,
                            };
                            Ok(Cow::Owned(JsonValue::Bool(res)))
                        }
                        _ => Err(PolicyEngineError::EvaluationError(format!(
                            "Ordering comparison '{func_name}' requires numeric operands \
                             (lexicographic string ordering is not permitted), got: {} vs {}",
                            json_type_name(lhs.as_ref()),
                            json_type_name(rhs.as_ref()),
                        ))),
                    }
                } else if matches!(func_name, "_+_" | "_-_" | "_*_" | "_/_" | "_%_") {
                    let lhs = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let rhs = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    match (lhs.as_ref(), rhs.as_ref()) {
                        (JsonValue::Number(n1), JsonValue::Number(n2)) => {
                            let c1 = Self::cel_num_from_json(n1).ok_or_else(|| {
                                PolicyEngineError::TypeMismatch("Unsupported number type".into())
                            })?;
                            let c2 = Self::cel_num_from_json(n2).ok_or_else(|| {
                                PolicyEngineError::TypeMismatch("Unsupported number type".into())
                            })?;
                            match (c1, c2) {
                                (CelNum::Int(i1), CelNum::Int(i2)) => {
                                    let res = match func_name {
                                        "_+_" => i1.checked_add(i2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Integer addition overflow".into(),
                                            )
                                        })?,
                                        "_-_" => i1.checked_sub(i2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Integer subtraction underflow".into(),
                                            )
                                        })?,
                                        "_*_" => i1.checked_mul(i2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Integer multiplication overflow".into(),
                                            )
                                        })?,
                                        "_/_" => {
                                            if i2 == 0 {
                                                return Err(PolicyEngineError::EvaluationError(
                                                    "Division by zero".into(),
                                                ));
                                            }
                                            i1.checked_div(i2).ok_or_else(|| {
                                                PolicyEngineError::EvaluationError(
                                                    "Integer division overflow".into(),
                                                )
                                            })?
                                        }
                                        "_%_" => {
                                            if i2 == 0 {
                                                return Err(PolicyEngineError::EvaluationError(
                                                    "Modulo by zero".into(),
                                                ));
                                            }
                                            i1.checked_rem(i2).ok_or_else(|| {
                                                PolicyEngineError::EvaluationError(
                                                    "Integer modulo overflow".into(),
                                                )
                                            })?
                                        }
                                        _ => unreachable!(),
                                    };
                                    Ok(Cow::Owned(JsonValue::Number(res.into())))
                                }
                                (CelNum::UInt(u1), CelNum::UInt(u2)) => {
                                    let res = match func_name {
                                        "_+_" => u1.checked_add(u2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Unsigned integer addition overflow".into(),
                                            )
                                        })?,
                                        "_-_" => u1.checked_sub(u2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Unsigned integer subtraction underflow".into(),
                                            )
                                        })?,
                                        "_*_" => u1.checked_mul(u2).ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Unsigned integer multiplication overflow".into(),
                                            )
                                        })?,
                                        "_/_" => {
                                            if u2 == 0 {
                                                return Err(PolicyEngineError::EvaluationError(
                                                    "Division by zero".into(),
                                                ));
                                            }
                                            u1 / u2
                                        }
                                        "_%_" => {
                                            if u2 == 0 {
                                                return Err(PolicyEngineError::EvaluationError(
                                                    "Modulo by zero".into(),
                                                ));
                                            }
                                            u1 % u2
                                        }
                                        _ => unreachable!(),
                                    };
                                    Ok(Cow::Owned(JsonValue::Number(res.into())))
                                }
                                (CelNum::Float(f1), CelNum::Float(f2)) => {
                                    let res = match func_name {
                                        "_+_" => f1 + f2,
                                        "_-_" => f1 - f2,
                                        "_*_" => f1 * f2,
                                        "_/_" => {
                                            if f2 == 0.0 {
                                                return Err(PolicyEngineError::EvaluationError(
                                                    "Division by zero".into(),
                                                ));
                                            }
                                            f1 / f2
                                        }
                                        "_%_" => {
                                            return Err(PolicyEngineError::EvaluationError(
                                                "Modulo operator '%' is not supported for floats"
                                                    .into(),
                                            ));
                                        }
                                        _ => unreachable!(),
                                    };
                                    serde_json::Number::from_f64(res)
                                        .map(|n| Cow::Owned(JsonValue::Number(n)))
                                        .ok_or_else(|| {
                                            PolicyEngineError::EvaluationError(
                                                "Float calculation resulted in NaN/Infinite".into(),
                                            )
                                        })
                                }
                                _ => Err(PolicyEngineError::EvaluationError(format!(
                                    "Arithmetic operator '{func_name}' unsupported numeric types: {} vs {}",
                                    json_type_name(lhs.as_ref()),
                                    json_type_name(rhs.as_ref()),
                                ))),
                            }
                        }
                        (JsonValue::String(s1), JsonValue::String(s2)) if func_name == "_+_" => {
                            let total_len = s1.len().saturating_add(s2.len());
                            if total_len > MAX_CEL_STRING_BYTES {
                                return Err(PolicyEngineError::EvaluationError(format!(
                                    "CEL concatenated string exceeds maximum size ({MAX_CEL_STRING_BYTES} bytes)"
                                )));
                            }
                            budget.charge_alloc(32usize.saturating_add(total_len))?;
                            Ok(Cow::Owned(JsonValue::String(format!("{s1}{s2}"))))
                        }
                        (JsonValue::Array(a1), JsonValue::Array(a2)) if func_name == "_+_" => {
                            if a1.len().saturating_add(a2.len()) > MAX_CEL_ARRAY_LEN {
                                return Err(PolicyEngineError::EvaluationError(format!(
                                    "CEL concatenated array exceeds maximum length ({MAX_CEL_ARRAY_LEN})"
                                )));
                            }
                            let sz1 =
                                Self::check_json_value_size(lhs.as_ref(), MAX_CEL_VALUE_BYTES)?;
                            let sz2 = Self::check_json_value_size(
                                rhs.as_ref(),
                                MAX_CEL_VALUE_BYTES.saturating_sub(sz1),
                            )?;
                            if sz1.saturating_add(sz2) > MAX_CEL_VALUE_BYTES {
                                return Err(PolicyEngineError::EvaluationError(format!(
                                    "CEL concatenated array exceeds byte budget ({MAX_CEL_VALUE_BYTES} bytes)"
                                )));
                            }
                            let charge_lhs = if matches!(&lhs, Cow::Borrowed(_)) {
                                sz1
                            } else {
                                0
                            };
                            let charge_rhs = if matches!(&rhs, Cow::Borrowed(_)) {
                                sz2
                            } else {
                                0
                            };
                            budget.charge_alloc(charge_lhs.saturating_add(charge_rhs))?;
                            let mut combined = match lhs.into_owned() {
                                JsonValue::Array(v) => v,
                                _ => unreachable!(),
                            };
                            match rhs {
                                Cow::Owned(JsonValue::Array(v)) => combined.extend(v),
                                Cow::Borrowed(JsonValue::Array(v)) => {
                                    combined.extend(v.iter().cloned())
                                }
                                _ => unreachable!(),
                            }
                            Ok(Cow::Owned(JsonValue::Array(combined)))
                        }
                        _ => Err(PolicyEngineError::EvaluationError(format!(
                            "Arithmetic operator '{func_name}' requires numeric operands, got: {} vs {}",
                            json_type_name(lhs.as_ref()),
                            json_type_name(rhs.as_ref()),
                        ))),
                    }
                } else if func_name == "matches" {
                    let (target, pattern) = if let Some(t) = &call.target {
                        let t_val = Self::eval_and_check_ast(t, env, depth + 1, budget)?;
                        let p_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        (t_val, p_val)
                    } else {
                        let t_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        let p_val =
                            Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                        (t_val, p_val)
                    };
                    if let (JsonValue::String(s), JsonValue::String(pat)) =
                        (target.as_ref(), pattern.as_ref())
                    {
                        if s.len() > MAX_CEL_STRING_BYTES {
                            return Err(PolicyEngineError::EvaluationError(format!(
                                "CEL string value exceeds maximum allowed size ({MAX_CEL_STRING_BYTES} bytes)"
                            )));
                        }
                        if pat.len() > MAX_REGEX_PATTERN_CHARS {
                            return Err(PolicyEngineError::EvaluationError(format!(
                                "Regex pattern length ({}) exceeds maximum allowed limit ({})",
                                pat.len(),
                                MAX_REGEX_PATTERN_CHARS
                            )));
                        }
                        let re = RegexBuilder::new(pat)
                            .size_limit(MAX_REGEX_COMPILED_SIZE_BYTES)
                            .dfa_size_limit(MAX_REGEX_COMPILED_SIZE_BYTES)
                            .build()
                            .map_err(|e| {
                                PolicyEngineError::EvaluationError(format!(
                                    "Invalid regex in matches: {}",
                                    e
                                ))
                            })?;
                        Ok(Cow::Owned(JsonValue::Bool(re.is_match(s))))
                    } else {
                        Err(PolicyEngineError::TypeMismatch(
                            "matches requires string arguments".into(),
                        ))
                    }
                } else if func_name == "contains" {
                    let (target, search) = if let Some(t) = &call.target {
                        let t_val = Self::eval_and_check_ast(t, env, depth + 1, budget)?;
                        let s_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        (t_val, s_val)
                    } else {
                        let t_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        let s_val =
                            Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                        (t_val, s_val)
                    };
                    match (target.as_ref(), search.as_ref()) {
                        (JsonValue::String(s), JsonValue::String(sub)) => {
                            Ok(Cow::Owned(JsonValue::Bool(s.contains(sub.as_str()))))
                        }
                        (JsonValue::String(_), _) => Ok(Cow::Owned(JsonValue::Bool(false))),
                        (JsonValue::Array(arr), elem) => Ok(Cow::Owned(JsonValue::Bool(
                            arr.iter().any(|x| Self::cel_values_equal(x, elem)),
                        ))),
                        (JsonValue::Object(map), key) => match key {
                            JsonValue::String(k) => {
                                Ok(Cow::Owned(JsonValue::Bool(map.contains_key(k))))
                            }
                            JsonValue::Bool(_) => Ok(Cow::Owned(JsonValue::Bool(false))),
                            JsonValue::Number(n) if n.is_i64() || n.is_u64() => {
                                Ok(Cow::Owned(JsonValue::Bool(false)))
                            }
                            _ => Err(PolicyEngineError::EvaluationError(
                                "Unsupported map key type in contains".into(),
                            )),
                        },
                        _ => Err(PolicyEngineError::TypeMismatch(
                            "contains target must be a string, array, or map".into(),
                        )),
                    }
                } else if func_name == "startsWith" {
                    let (target, prefix) = if let Some(t) = &call.target {
                        let t_val = Self::eval_and_check_ast(t, env, depth + 1, budget)?;
                        let p_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        (t_val, p_val)
                    } else {
                        let t_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        let p_val =
                            Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                        (t_val, p_val)
                    };
                    if let (JsonValue::String(s), JsonValue::String(pre)) =
                        (target.as_ref(), prefix.as_ref())
                    {
                        Ok(Cow::Owned(JsonValue::Bool(s.starts_with(pre.as_str()))))
                    } else {
                        Err(PolicyEngineError::TypeMismatch(
                            "startsWith requires string arguments".into(),
                        ))
                    }
                } else if func_name == "endsWith" {
                    let (target, suffix) = if let Some(t) = &call.target {
                        let t_val = Self::eval_and_check_ast(t, env, depth + 1, budget)?;
                        let s_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        (t_val, s_val)
                    } else {
                        let t_val =
                            Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                        let p_val =
                            Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                        (t_val, p_val)
                    };
                    if let (JsonValue::String(s), JsonValue::String(suf)) =
                        (target.as_ref(), suffix.as_ref())
                    {
                        Ok(Cow::Owned(JsonValue::Bool(s.ends_with(suf.as_str()))))
                    } else {
                        Err(PolicyEngineError::TypeMismatch(
                            "endsWith requires string arguments".into(),
                        ))
                    }
                } else if func_name == "@in" {
                    let item = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let container =
                        Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    match (item.as_ref(), container.as_ref()) {
                        (item, JsonValue::Array(arr)) => Ok(Cow::Owned(JsonValue::Bool(
                            arr.iter().any(|x| Self::cel_values_equal(x, item)),
                        ))),
                        (JsonValue::String(needle), JsonValue::String(haystack)) => Ok(Cow::Owned(
                            JsonValue::Bool(haystack.contains(needle.as_str())),
                        )),
                        (item, JsonValue::Object(map)) => {
                            if let JsonValue::String(k) = item {
                                Ok(Cow::Owned(JsonValue::Bool(map.contains_key(k))))
                            } else {
                                Ok(Cow::Owned(JsonValue::Bool(false)))
                            }
                        }
                        _ => Err(PolicyEngineError::EvaluationError(
                            "Operator 'in' requires an array, map, or string container".into(),
                        )),
                    }
                } else if func_name == "size" {
                    let target = if let Some(t) = &call.target {
                        Self::eval_and_check_ast(t, env, depth + 1, budget)?
                    } else {
                        Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?
                    };
                    let len = match target.as_ref() {
                        JsonValue::Array(arr) => arr.len(),
                        JsonValue::String(s) => s.len(),
                        JsonValue::Object(map) => map.len(),
                        _ => {
                            return Err(PolicyEngineError::TypeMismatch(
                                "size requires an array, string, or map".into(),
                            ));
                        }
                    };
                    let len_i64 = i64::try_from(len).map_err(|_| {
                        PolicyEngineError::EvaluationError("Container size exceeds i64".into())
                    })?;
                    Ok(Cow::Owned(JsonValue::Number(len_i64.into())))
                } else if func_name == "check_decimals" {
                    let amt = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let places = Self::eval_and_check_ast(&call.args[1], env, depth + 1, budget)?;
                    if let (JsonValue::String(s), JsonValue::Number(n)) =
                        (amt.as_ref(), places.as_ref())
                        && let Some(p) = n.as_i64()
                    {
                        if (0..=18).contains(&p)
                            && let Ok(dec) =
                                crate::services::voucher_validation::parse_canonical_decimal_amount(
                                    s,
                                )
                        {
                            return Ok(Cow::Owned(JsonValue::Bool(dec.scale() <= p as u32)));
                        }
                        Ok(Cow::Owned(JsonValue::Bool(false)))
                    } else {
                        Err(PolicyEngineError::TypeMismatch(
                            "check_decimals requires (string, int) arguments".into(),
                        ))
                    }
                } else if func_name == "@not_strictly_false" {
                    let val = Self::eval_and_check_ast(&call.args[0], env, depth + 1, budget)?;
                    let b = match val.as_ref() {
                        JsonValue::Bool(b) => *b,
                        _ => true,
                    };
                    Ok(Cow::Owned(JsonValue::Bool(b)))
                } else {
                    Err(PolicyEngineError::EvaluationError(format!(
                        "unknown or unsupported CEL function: '{}'",
                        func_name
                    )))
                }
            }
            Expr::List(list) => {
                if list.elements.len() > MAX_CEL_ARRAY_LEN {
                    return Err(PolicyEngineError::EvaluationError(format!(
                        "CEL list literal exceeds maximum length ({MAX_CEL_ARRAY_LEN})"
                    )));
                }
                let mut elements = Vec::with_capacity(list.elements.len().min(64));
                let mut list_bytes = 24usize;
                for elem in &list.elements {
                    let val = Self::eval_and_check_ast(elem, env, depth + 1, budget)?;
                    let remaining = MAX_CEL_VALUE_BYTES.saturating_sub(list_bytes);
                    let elem_bytes = Self::check_json_value_size(val.as_ref(), remaining)?;
                    list_bytes = list_bytes.saturating_add(elem_bytes);
                    if matches!(&val, Cow::Borrowed(_)) {
                        budget.charge_alloc(elem_bytes)?;
                    }
                    elements.push(val.into_owned());
                }
                Ok(Cow::Owned(JsonValue::Array(elements)))
            }
            Expr::Map(map) => {
                if map.entries.len() > MAX_CEL_MAP_LEN {
                    return Err(PolicyEngineError::EvaluationError(format!(
                        "CEL map literal exceeds maximum length ({MAX_CEL_MAP_LEN})"
                    )));
                }
                let mut obj = serde_json::Map::with_capacity(map.entries.len().min(32));
                let mut map_bytes = 48usize;
                for entry in &map.entries {
                    match &entry.expr {
                        EntryExpr::MapEntry(me) => {
                            let key_val =
                                Self::eval_and_check_ast(&me.key, env, depth + 1, budget)?;
                            let k = match key_val {
                                Cow::Owned(JsonValue::String(s)) => {
                                    let k_bytes = 32usize.saturating_add(s.len());
                                    if k_bytes > MAX_CEL_VALUE_BYTES.saturating_sub(map_bytes) {
                                        return Err(PolicyEngineError::EvaluationError(format!(
                                            "CEL intermediate value exceeds maximum allowed byte budget ({MAX_CEL_VALUE_BYTES} bytes)"
                                        )));
                                    }
                                    map_bytes = map_bytes.saturating_add(k_bytes);
                                    s
                                }
                                Cow::Borrowed(JsonValue::String(s)) => {
                                    let k_bytes = 32usize.saturating_add(s.len());
                                    if k_bytes > MAX_CEL_VALUE_BYTES.saturating_sub(map_bytes) {
                                        return Err(PolicyEngineError::EvaluationError(format!(
                                            "CEL intermediate value exceeds maximum allowed byte budget ({MAX_CEL_VALUE_BYTES} bytes)"
                                        )));
                                    }
                                    budget.charge_alloc(k_bytes)?;
                                    map_bytes = map_bytes.saturating_add(k_bytes);
                                    s.clone()
                                }
                                _ => {
                                    return Err(PolicyEngineError::EvaluationError(
                                        "Map literals require string keys".into(),
                                    ));
                                }
                            };
                            let val = Self::eval_and_check_ast(&me.value, env, depth + 1, budget)?;
                            let val_bytes = Self::check_json_value_size(
                                val.as_ref(),
                                MAX_CEL_VALUE_BYTES.saturating_sub(map_bytes),
                            )?;
                            map_bytes = map_bytes.saturating_add(val_bytes);
                            if matches!(&val, Cow::Borrowed(_)) {
                                budget.charge_alloc(val_bytes)?;
                            }
                            obj.insert(k, val.into_owned());
                        }
                        EntryExpr::StructField(_) => {
                            return Err(PolicyEngineError::EvaluationError(
                                "Struct field entries are not supported in map literals".into(),
                            ));
                        }
                    }
                }
                Ok(Cow::Owned(JsonValue::Object(obj)))
            }
            Expr::Comprehension(comp) => {
                let range_val = Self::eval_and_check_ast(&comp.iter_range, env, depth + 1, budget)?;
                let arr = match range_val.as_ref() {
                    JsonValue::Array(arr) => arr,
                    JsonValue::Object(_) => {
                        return Err(PolicyEngineError::EvaluationError(
                            "cannot iterate non-array comprehension range (map ranges are \
                             unsupported because key iteration order is non-deterministic)"
                                .into(),
                        ));
                    }
                    other => {
                        let type_name = json_type_name(other);
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "cannot iterate non-array comprehension range (got {type_name})"
                        )));
                    }
                };

                let accu_init = Self::eval_and_check_ast(&comp.accu_init, env, depth + 1, budget)?;
                let init_sz = Self::check_json_value_size(accu_init.as_ref(), MAX_CEL_VALUE_BYTES)?;
                if matches!(&accu_init, Cow::Borrowed(_)) {
                    budget.charge_alloc(init_sz)?;
                }
                let mut accu = accu_init.into_owned();

                for item in arr {
                    if budget.iter_remaining == 0 {
                        return Err(PolicyEngineError::EvaluationError(
                            "CEL comprehension iteration budget exceeded".into(),
                        ));
                    }
                    budget.iter_remaining -= 1;

                    let env_iter = AstEnv::Scope {
                        parent: env,
                        var_name: &comp.iter_var,
                        var_value: item,
                    };
                    let loop_env = AstEnv::Scope {
                        parent: &env_iter,
                        var_name: &comp.accu_var,
                        var_value: &accu,
                    };

                    let cond =
                        Self::eval_and_check_ast(&comp.loop_cond, &loop_env, depth + 1, budget)?;
                    match cond.as_ref() {
                        JsonValue::Bool(false) => break,
                        JsonValue::Bool(true) => {}
                        _ => {
                            return Err(PolicyEngineError::TypeMismatch(
                                "CEL comprehension loop condition must evaluate to a boolean"
                                    .into(),
                            ));
                        }
                    }

                    let next_val =
                        Self::eval_and_check_ast(&comp.loop_step, &loop_env, depth + 1, budget)?;
                    let keep_same =
                        matches!(&next_val, Cow::Borrowed(r) if std::ptr::eq(*r, &accu));
                    if !keep_same {
                        let step_sz =
                            Self::check_json_value_size(next_val.as_ref(), MAX_CEL_VALUE_BYTES)?;
                        if matches!(&next_val, Cow::Borrowed(_)) {
                            budget.charge_alloc(step_sz)?;
                        }
                        accu = next_val.into_owned();
                    }
                }

                let final_env = AstEnv::Scope {
                    parent: env,
                    var_name: &comp.accu_var,
                    var_value: &accu,
                };
                let res = Self::eval_and_check_ast(&comp.result, &final_env, depth + 1, budget)?;
                match res {
                    Cow::Borrowed(r) if std::ptr::eq(r, &accu) => Ok(Cow::Owned(accu)),
                    Cow::Borrowed(r) => {
                        let res_sz = Self::check_json_value_size(r, MAX_CEL_VALUE_BYTES)?;
                        budget.charge_alloc(res_sz)?;
                        Ok(Cow::Owned(r.clone()))
                    }
                    Cow::Owned(v) => Ok(Cow::Owned(v)),
                }
            }
            // SECURITY (AUDIT-W4-CEL-101): message/struct literals (`T{...}`)
            // fail closed cleanly.
            Expr::Struct(_) => Err(PolicyEngineError::EvaluationError(
                "Message/struct literals are not supported by the policy engine".into(),
            )),
        }
    }

    /// Helper to parse integer index from a JsonValue for array/string indexing.
    fn parse_container_index(
        val: &JsonValue,
        container_type: &str,
    ) -> Result<usize, PolicyEngineError> {
        match val {
            JsonValue::Number(n) => {
                if let Some(i) = n.as_i64() {
                    if i < 0 {
                        return Err(PolicyEngineError::EvaluationError(format!(
                            "IndexOutOfBounds({i})"
                        )));
                    }
                    usize::try_from(i).map_err(|_| {
                        PolicyEngineError::EvaluationError(format!("IndexOutOfBounds({i})"))
                    })
                } else if let Some(u) = n.as_u64() {
                    // Reject huge/uint indices fail-closed without 32-bit `as usize` truncation;
                    // cel-interpreter only permits signed `Int` indices for lists/strings anyway.
                    Err(PolicyEngineError::EvaluationError(format!(
                        "IndexOutOfBounds({u})"
                    )))
                } else {
                    Err(PolicyEngineError::CompilationError(format!(
                        "{container_type} index must be an integer"
                    )))
                }
            }
            _ => Err(PolicyEngineError::CompilationError(format!(
                "{container_type} index must be an integer"
            ))),
        }
    }

    fn cel_num_from_json(n: &serde_json::Number) -> Option<CelNum> {
        if let Some(i) = n.as_i64() {
            Some(CelNum::Int(i))
        } else if let Some(u) = n.as_u64() {
            Some(CelNum::UInt(u))
        } else {
            n.as_f64().map(CelNum::Float)
        }
    }

    fn cel_numbers_cmp(lhs: CelNum, rhs: CelNum) -> Option<std::cmp::Ordering> {
        use std::cmp::Ordering;
        match (lhs, rhs) {
            (CelNum::Int(a), CelNum::Int(b)) => Some(a.cmp(&b)),
            (CelNum::UInt(a), CelNum::UInt(b)) => Some(a.cmp(&b)),
            (CelNum::Float(a), CelNum::Float(b)) => a.partial_cmp(&b),
            (CelNum::Int(a), CelNum::UInt(b)) => Some(
                u64::try_from(a)
                    .map(|x| x.cmp(&b))
                    .unwrap_or(Ordering::Less),
            ),
            (CelNum::UInt(a), CelNum::Int(b)) => Some(
                i64::try_from(a)
                    .map(|x| x.cmp(&b))
                    .unwrap_or(Ordering::Greater),
            ),
            (CelNum::Int(a), CelNum::Float(b)) => (a as f64).partial_cmp(&b),
            (CelNum::UInt(a), CelNum::Float(b)) => (a as f64).partial_cmp(&b),
            (CelNum::Float(a), CelNum::Int(b)) => a.partial_cmp(&(b as f64)),
            (CelNum::Float(a), CelNum::UInt(b)) => a.partial_cmp(&(b as f64)),
        }
    }

    fn cel_values_equal(lhs: &JsonValue, rhs: &JsonValue) -> bool {
        let mut eq_budget = MAX_CEL_EQUALITY_NODES;
        Self::cel_values_equal_bounded(lhs, rhs, &mut eq_budget)
    }

    fn cel_values_equal_bounded(lhs: &JsonValue, rhs: &JsonValue, budget: &mut usize) -> bool {
        if std::ptr::eq(lhs, rhs) {
            return true;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match (lhs, rhs) {
            (JsonValue::Null, JsonValue::Null) => true,
            (JsonValue::Bool(a), JsonValue::Bool(b)) => a == b,
            (JsonValue::String(a), JsonValue::String(b)) => a == b,
            (JsonValue::Number(n1), JsonValue::Number(n2)) => {
                match (Self::cel_num_from_json(n1), Self::cel_num_from_json(n2)) {
                    (Some(CelNum::Int(a)), Some(CelNum::Int(b))) => a == b,
                    (Some(CelNum::UInt(a)), Some(CelNum::UInt(b))) => a == b,
                    (Some(CelNum::Float(a)), Some(CelNum::Float(b))) => a == b,
                    (Some(CelNum::Int(a)), Some(CelNum::UInt(b))) => {
                        u64::try_from(a).is_ok_and(|x| x == b)
                    }
                    (Some(CelNum::UInt(a)), Some(CelNum::Int(b))) => {
                        i64::try_from(a).is_ok_and(|x| x == b)
                    }
                    (Some(CelNum::Int(a)), Some(CelNum::Float(b))) => (a as f64) == b,
                    (Some(CelNum::UInt(a)), Some(CelNum::Float(b))) => (a as f64) == b,
                    (Some(CelNum::Float(a)), Some(CelNum::Int(b))) => a == (b as f64),
                    (Some(CelNum::Float(a)), Some(CelNum::UInt(b))) => a == (b as f64),
                    _ => false,
                }
            }
            (JsonValue::Array(a), JsonValue::Array(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|(x, y)| Self::cel_values_equal_bounded(x, y, budget))
            }
            (JsonValue::Object(a), JsonValue::Object(b)) => {
                a.len() == b.len()
                    && a.iter().all(|(k, vx)| {
                        b.get(k)
                            .is_some_and(|vy| Self::cel_values_equal_bounded(vx, vy, budget))
                    })
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn test_evaluate_dynamic_rules_cel_engine_core() {
        let voucher_json = json!({
            "nominal_value": {
                "amount": "50.000",
                "unit": "Minuto"
            },
            "signatures": [
                { "role": "creator" },
                { "role": "guarantor", "details": { "gender": "1" } },
                { "role": "guarantor", "details": { "gender": "2" } }
            ]
        });

        // Basic object access
        assert_eq!(
            DynamicPolicyEngine::evaluate_rule(
                "Voucher.nominal_value.unit == 'Minuto'",
                &voucher_json
            ),
            Ok(true)
        );

        // Test the injected custom function check_decimals
        // 50.000 has 3 decimal places
        assert_eq!(
            DynamicPolicyEngine::evaluate_rule(
                "check_decimals(Voucher.nominal_value.amount, 3)",
                &voucher_json
            ),
            Ok(true)
        );
        assert_eq!(
            DynamicPolicyEngine::evaluate_rule(
                "check_decimals(Voucher.nominal_value.amount, 2)",
                &voucher_json
            ),
            Ok(false) // Fails correctly because 3 > 2
        );

        assert!(matches!(
            DynamicPolicyEngine::evaluate_rule("Voucher.nominal_value. == 'Minuto'", &voucher_json),
            Err(PolicyEngineError::CompilationError(_))
        ));

        assert!(matches!(
            DynamicPolicyEngine::evaluate_rule("Voucher.nominal_value.amount", &voucher_json),
            Err(PolicyEngineError::TypeMismatch(_))
        ));

        assert!(matches!(
            DynamicPolicyEngine::evaluate_rule(
                "Voucher.nonexistent_field == 'Minuto'",
                &voucher_json
            ),
            Err(PolicyEngineError::EvaluationError(_))
        ));
    }

    #[test]
    fn test_21c_cel_in_operator_enforces_operator_budget() {
        let voucher_json = json!({ "ok": true });
        // 65 `in` operators (> MAX_RULE_OPERATOR_TOKENS = 64)
        let chained_in = format!("{}true", "1 in ".repeat(65));
        assert!(
            matches!(
                DynamicPolicyEngine::evaluate_rule(&chained_in, &voucher_json),
                Err(PolicyEngineError::CompilationError(ref m)) if m.contains("maximum operator count")
            ),
            "Chained `in` operators above budget must fail pre-scan CompilationError"
        );
        // Tight `in\"...\"` without whitespace before string literal must also count toward budget
        let compact_in = format!("{}\"a\" in [\"a\"]", "\"a\" in".repeat(65));
        assert!(
            matches!(
                DynamicPolicyEngine::evaluate_rule(&compact_in, &voucher_json),
                Err(PolicyEngineError::CompilationError(ref m)) if m.contains("maximum operator count")
            ),
            "Adjacent `in\"...\"` without separating space must still count `in` operator tokens"
        );
    }

    #[test]
    fn w6_06_cel_repeated_ident_list_oom_fails_closed() {
        let large_text = "x".repeat(4_000);
        let voucher_json = json!({ "blob": large_text, "ok": true });
        assert_eq!(
            DynamicPolicyEngine::evaluate_rule("size([Voucher]) == 1 && Voucher.ok", &voucher_json),
            Ok(true)
        );
        // 80 copies of `Voucher` (~320 KiB > MAX_CEL_VALUE_BYTES = 262_144) fits expression text & separator limits.
        let copies = vec!["Voucher"; 80].join(",");
        let expr = format!("size([{copies}]) > 0");
        assert!(
            matches!(
                DynamicPolicyEngine::evaluate_rule(&expr, &voucher_json),
                Err(PolicyEngineError::EvaluationError(ref m)) if m.contains("byte budget")
            ),
            "Repeated borrowed ident list exceeding MAX_CEL_VALUE_BYTES must fail EvaluationError"
        );
    }

    #[test]
    fn w6_14c_cel_map_key_and_nested_comprehension_budgets_fail_closed() {
        let voucher_json = json!({
            "items": (0..60).collect::<Vec<i64>>(),
            "big_key": "k".repeat(40_000)
        });
        assert_eq!(
            DynamicPolicyEngine::evaluate_rule(
                "Voucher.items.all(x, x >= 0) && {'a': 1}['a'] == 1",
                &voucher_json
            ),
            Ok(true)
        );
        // 7 * 40 KiB borrowed string keys (> MAX_CEL_VALUE_BYTES = 262_144) fail map_bytes check.
        let entries = (0..7)
            .map(|i| format!("Voucher.big_key: {i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let map_expr = format!("size({{{entries}}}) > 0");
        assert!(
            matches!(
                DynamicPolicyEngine::evaluate_rule(&map_expr, &voucher_json),
                Err(PolicyEngineError::EvaluationError(ref m)) if m.contains("byte budget")
            ),
            "Oversized map literal keys must charge map_bytes and fail byte budget"
        );
        // 60 * 60 = 3600 iterations > MAX_COMPREHENSION_ITERATIONS (1024).
        let nested_comp = "Voucher.items.all(a, Voucher.items.all(b, a + b >= 0))";
        assert!(
            matches!(
                DynamicPolicyEngine::evaluate_rule(nested_comp, &voucher_json),
                Err(PolicyEngineError::EvaluationError(ref m)) if m.contains("comprehension iteration budget exceeded")
            ),
            "Nested comprehension exceeding 1024 steps must fail iteration budget"
        );
    }
}
