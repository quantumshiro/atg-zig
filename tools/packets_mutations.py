"""Corrupt a task trace, its packing and its reported work."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem packet_rows0 :", "401", "400"),
        ("theorem packet_shape0 :", "23,64,8", "23,32,8"),
        ("theorem packet_key1 :", "6060", "6059"),
        ("theorem packet_sort1 :", "45,768", "44,768"),
        ("theorem packet_visits :", "1536", "1535"),
        ("theorem packet_windows :", "= 6", "= 5"),
        ("theorem packet_product :", "= -1", "= 1"),
        ("theorem packet_replies :", "1,1,-1]", "1,1,1]"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
