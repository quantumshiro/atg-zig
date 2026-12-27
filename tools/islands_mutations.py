"""Check the two stopping conditions, cyclic placement and unaligned input charges."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem island_scale :", "63,3024", "62,3024"),
        ("theorem island_one :", "1,692", "2,692"),
        ("theorem island_late :", "3,192", "3,193"),
        ("theorem island_final :", "378*", "379*"),
        ("theorem island_cells :", "4,2,16", "4,2,15"),
        ("theorem island_moves :", "24,52,1536", "24,51,1536"),
        ("theorem island_cap :", "1588", "1587"),
        ("theorem island_space :", "14155792", "14155793"),
        ("theorem island_factor :", "74825011", "74825012"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    # Exchange two positions of equal weight. Only stability changes.
    pair = "def dealt : Fin 8 → Fin 8 := ![1,4,"
    check = "theorem island_stable :"
    if mutant.count(pair) != 1 or body.count(check) != 1:
        raise ValueError("Missing cyclic schedule")
    tests[1 + body.count("\n", 0, body.index(check))] = r".*decide"
    return mutant.replace(pair, pair.replace("[1,4,", "[4,1,")), tests
