"""Require the Lean kernel to reject changes to every emitted Zig syntax tree."""


def alter(body, mutant):
    checks = {}

    def change(name, old, new, *, occurrence=None):
        nonlocal mutant
        start = f"def ast_{name} : Tokens := "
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
    return mutant, checks
