"""Require the Lean kernel to reject changes to every emitted Zig syntax tree."""


def alter(body, mutant):
    checks = {}

    def change(name, old, new, *, occurrence=None, ty="Tokens"):
        nonlocal mutant
        start = f"def ast_{name} : {ty} := "
        end = f"theorem checked_{name} : "
        if body.count(start) != 1 or body.count(end) != 1:
            raise SystemExit(f"Missing Zig source proof for {name}")
        chunk = body[body.index(start):body.index(end)]
        original = f'"{old}"'
        matches = chunk.count(original)
        if mutant.count(chunk) != 1 or (matches != 1 if occurrence is None else matches < occurrence):
            raise SystemExit(f"Zig syntax trace for {name} changed")
        line = body.count("\n", 0, body.index(end)) + 2
        checks[line] = r".*rfl"
        pieces = chunk.split(original, occurrence or 1)
        before, after = original.join(pieces[:-1]), pieces[-1]
        mutant = mutant.replace(chunk, before + f'"{new}"' + after)

    # Test both the parser's node tags and individual lexemes.
    change("size", "mul", "add")
    change("encode", "InvalidShape", "InvalidIndex")
    change("decode", "#assign_sub", "#assign_add")
    change("contains", "null", "false")
    change("checkSet", "DuplicateIndex", "InvalidIndex")
    change("permutation", "checkSet", "contains")
    change("mask", "false", "true")
    change("groupedShape", "mul", "add")
    change("splitSign", "#bit_and", "#bit_or")
    change("gcd", "#mod", "#div")
    change("binomial", "@divExact", "@divFloor")
    change("multinomial", "binomial", "multinomial")
    change("subset", "#while_cont", "#while_simple")
    change("subsetIndex", "#bool_or", "#bool_and")
    change("nextSubset", "#grouped_expression", "#identifier")
    change("Rational_int", "1", "0")
    change("Rational_init", "normalized", "int")
    change("Rational_normalized", "gcd", "pow")
    change("Rational_add", "#add", "#sub")
    change("Rational_sub", "#sub", "#add")
    change("Rational_mul", "num", "den", occurrence=2)
    change("Rational_div", "den", "num", occurrence=1)
    change("Rational_neg", "negate", "abs")
    change("Rational_eql", "#bool_and", "#bool_or")
    change("Rational_order", "num", "den", occurrence=1)
    change("Rational_toDyadic", "#bit_and", "#bit_or")
    change("Rational_roundBinary", "@divFloor", "@divTrunc")
    change("Rational_multiple", "gcd", "min")
    change("Dyadic_init", "normalize", "init")
    change("Dyadic_pow2", "1", "0")
    change("Dyadic_normalize", "@ctz", "@clz")
    change("Dyadic_add", "false", "true")
    change("Dyadic_sub", "true", "false")
    change("Dyadic_combine", "128", "129")
    change("Dyadic_neg", "negate", "abs")
    change("Dyadic_mul", "#add", "#sub")
    change("Dyadic_div", "NonExactDivision", "DivisionByZero")
    change("Dyadic_eql", "#bool_and", "#bool_or")
    change("Dyadic_multiple", "#greater_or_equal", "#greater_than")
    change("Dyadic_denominatorBits", "@abs", "@ctz")
    change("Dyadic_logAbsCeil", "@clz", "@ctz")
    change("Dyadic_height", "@max", "@min")
    change("Dyadic_toRational", "126", "127")
    change("Ops_factory", "@typeInfo", "@typeName", ty="Family.Factory")
    change("Ops_fromInt", "cast", "floor")
    change("Ops_eql", "#bool_or", "#bool_and")
    change("Ops_check", "#bool_or", "#bool_and")
    change("Ops_add", "add", "sub", occurrence=2)
    change("Ops_sub", "sub", "add", occurrence=2)
    change("Ops_neg", "negate", "abs")
    change("Ops_mul", "mul", "add", occurrence=2)
    change("Ops_div", "@divTrunc", "@divFloor")
    change("Ops_pow", "#assign_shr", "#assign_shl")
    change("Ops_conj", "@hasDecl", "@hasField")
    change("PrimeField_factory", "300_000", "3_000", ty="Family.Factory")
    change("PrimeField_int", "@mod", "@rem")
    change("PrimeField_eql", "#equal_equal", "#bang_equal")
    change("PrimeField_add", "#add", "#sub")
    change("PrimeField_sub", "#sub", "#add")
    change("PrimeField_neg", "i128", "i32")
    change("PrimeField_mul", "#mul", "#add")
    change("PrimeField_div", "2", "1")
    change("Trial_isPrime", "#less_or_equal", "#less_than")
    change("Matrix_factory", "Elimination", "Pivot", ty="Family.Factory")
    change("Matrix_init", "@memset", "@memcpy")
    change("Matrix_fromSlice", "InvalidShape", "InvalidIndex")
    change("Matrix_clone", "fromSlice", "init")
    change("Matrix_deinit", "free", "destroy")
    change("Matrix_row", "#less_than", "#less_or_equal")
    change("Matrix_get", "j", "i", occurrence=2)
    change("Matrix_set", "j", "i", occurrence=2)
    change("Matrix_eql", "#bool_or", "#bool_and")
    change("Matrix_identity", "one", "zero")
    change("Matrix_transpose", "j", "i", occurrence=2)
    change("Matrix_submatrix", "rows", "cols", occurrence=2)
    change("Matrix_swapRows", "swap", "copy")
    change("Matrix_add", "add", "sub", occurrence=2)
    change("Matrix_mul", "continue", "break")
    change("Matrix_kronecker", "cols", "rows", occurrence=2)
    return mutant, checks
