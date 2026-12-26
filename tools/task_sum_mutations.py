"""Change the signed sum, absolute count, width and error witnesses separately."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem panel_before :", "(-16384,false)", "(-16385,false)"),
        ("theorem panel_after :", "[(0,false)]", "[(0,true)]"),
        ("theorem panel_paths :", "[(0,false),(1,false)]", "[(0,false)]"),
        ("theorem panel_width :", "(2:ℕ)", "(1:ℕ)"),
        ("theorem panel_split :", "[] [(4096,false)]", "[] [(4095,false)]"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing task sum assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected task sum assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
