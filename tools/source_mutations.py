"""Reject a changed leaf, cyclic copy, wrong degree, and lost multiplicity."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem source_header :", " = encoded", " = true::encoded"),
        ("theorem source_copy :", "pad parent depth", "pad (fun j => j) depth"),
        ("theorem source_word :", " = -1", " = 1"),
        ("theorem source_total :", "(-8:ℤ)", "(8:ℤ)"),
        ("theorem source_paths :", "(8:ℤ)", "(4:ℤ)"),
        ("theorem source_rotation :", " = 4", " = 3"),
        ("theorem source_degree :", " = (4,8)", " = (2,2)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
