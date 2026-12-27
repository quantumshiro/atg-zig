"""Reject wrong fixed selectors, accounting, signs, multiplicities and carries."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem fusion_constants :", "true = 4", "true = 3"),
        ("theorem fusion_card :", "(2,16,8,9,2,2)", "(2,16,8,8,2,2)"),
        ("theorem fusion_sum0 :", "(-9:ℤ)", "(-8:ℤ)"),
        ("theorem fusion_sum1 :", "(-2:ℚ)", "(2:ℚ)"),
        ("theorem fusion_paths1 :", " = 4", " = 2"),
        ("theorem fusion_ram0 :", " = (rows0.map", " = -(rows0.map"),
        ("theorem fusion_support1 :", " = 4", " = 3"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    wire = "def back : Fin 13 → Fin 21 := ![12,13,"
    check = "theorem fusion_checked :"
    if mutant.count(wire) != 1 or body.count(check) != 1:
        raise ValueError("Missing verified address permutation")
    tests[1 + body.count("\n", 0, body.index(check))] = r".*decide"
    return mutant.replace(wire, wire.replace("12,13", "12,12")), tests
