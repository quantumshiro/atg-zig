"""Reject the wrong branch count, sign or inactive row."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem truth_size :", "length = 20", "length = 19"),
        ("theorem truth_signed :", " = -1", " = 1"),
        ("theorem truth_zero :", " = 0", " = -1"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
