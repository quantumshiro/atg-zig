"""The order of equal keys and the physical cost of the tagged machine matter."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem tag_steps :", "2647", "2648"),
        ("theorem tag_calls :", "(5,8,56)", "(5,8,55)"),
        ("theorem tag_gates :", "44132", "44131"),
        ("theorem tag_ports :", "12544", "12543"),
        ("theorem tag_sign :", "∧ (-1:ℤ)", "∧ (1:ℤ)"),
        ("    [(0,5),(1,0),(6,1),(2,3)", "(6,1)", "(6,0)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing RAM assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected RAM assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    before = "def addresses : Fin 16 → Fin 16 := ![1,4,3,5,0,2,"
    check = "theorem tag_tie :"
    if mutant.count(before) != 1 or body.count(check) != 1:
        raise ValueError("Missing stable sort")
    mutant = mutant.replace(before, before.replace("[1,4,", "[4,1,"))
    tests[1 + body.count("\n", 0, body.index(check))] = r".*decide"
    return mutant, tests
