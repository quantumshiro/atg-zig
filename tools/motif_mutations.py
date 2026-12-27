"""Reject wrong ordinary multipliers, full images, correction signs and profiles."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem motif_ordinary_2 :", "(3/8)", "(5/8)"),
        ("theorem motif_identity_0 :", "full 0", "full 1"),
        ("theorem motif_sums_2 :", "full 2 -", "full 2 +"),
        ("theorem motif_counted :", "(3,4,64,4)", "(3,3,64,4)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
