"""Require the Lean kernel to reject changes to every emitted Zig syntax tree."""


def alter(body, mutant):
    checks = {}

    def change(name, old, new):
        nonlocal mutant
        start = f"def ast_{name} : Tokens := "
        end = f"theorem checked_{name} : "
        if body.count(start) != 1 or body.count(end) != 1:
            raise SystemExit(f"Missing Zig source proof for {name}")
        chunk = body[body.index(start):body.index(end)]
        original = f'"{old}"'
        if mutant.count(chunk) != 1 or chunk.count(original) != 1:
            raise SystemExit(f"Zig syntax trace for {name} changed")
        line = body.count("\n", 0, body.index(end)) + 2
        checks[line] = r".*rfl"
        mutant = mutant.replace(chunk, chunk.replace(original, f'"{new}"'))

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
    return mutant, checks
