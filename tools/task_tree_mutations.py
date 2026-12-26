"""A damaged header, unsigned local value or incorrect zero invalidates the trace."""


def alter(body, mutant):
    tests = {}
    for old, new in (
        ("(key.put (keyFor true)).length = 82", "(key.put (keyFor true)).length = 81"),
        ("answer (keyFor false) = -1", "answer (keyFor false) = 1"),
        ("answer (keyFor true) = 0", "answer (keyFor true) = -1"),
    ):
        if body.count(old) != 1 or mutant.count(old) != 1:
            raise ValueError(f"Missing task tree witness {old}")
        tests[1 + body.count("\n", 0, body.index(old))] = r".*decide"
        mutant = mutant.replace(old, new)
    mark = "def received : Bits := [false,false,true,false"
    expected = "theorem framing : key.put (keyFor false) = received"
    if body.count(mark) != 1 or body.count(expected) != 1:
        raise ValueError("Missing dictionary key")
    tests[1 + body.count("\n", 0, body.index(expected))] = r".*decide"
    return mutant.replace(mark, mark.replace("true", "false")), tests
