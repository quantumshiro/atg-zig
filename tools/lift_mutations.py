"""Check that wrong edge orientations, signs and counts are rejected."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem oriented :", " = true", " = false"),
        ("theorem weights :", "then -1", "then 1"),
        ("theorem signed : (List.ofFn observed)", "(0:ℤ)", "(1:ℤ)"),
        ("theorem paths : (List.ofFn (fun i => |observed i|))", "(2:ℤ)", "(0:ℤ)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
