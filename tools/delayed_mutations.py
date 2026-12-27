"""Detect broken delayed RAM claims at the circuit boundary."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem delayed_memory :", " = true", " = false"),
        ("theorem delayed_length :", " = 14", " = 13"),
        ("theorem delayed_order :", "(6,3,3)", "(6,1,1)"),
        ("theorem delayed_calls :", "2*64+6", "2*64+5"),
        ("theorem delayed_sign :", " = -1 :=", " = 1 :="),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
