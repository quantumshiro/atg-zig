"""Exercise the message accounting, XOR split, local trace and path sums."""


def alter(body, mutant):
    tests = {}
    for old, new in (
        ("theorem accounting : 4 + 2*(4:ℕ) = 12", "theorem accounting : 4 + 2*(4:ℕ) = 8"),
        ("((i/2) ^^^ 1) + ((i%2) ^^^ 1)", "((i/2) ^^^ 1) + ((i%2) ^^^ 0)"),
        ("theorem signs : ([1,1,1,-1]", "theorem signs : ([1,1,-1,1]"),
        ("(∑ b ∈ range 16, direct b) = -1", "(∑ b ∈ range 16, direct b) = 1"),
        ("(∑ b ∈ range 16, |direct b|) = 1", "(∑ b ∈ range 16, |direct b|) = 2"),
    ):
        if body.count(old) != 1 or mutant.count(old) != 1:
            raise ValueError(f"Missing task witness {old}")
        tests[1 + body.count("\n", 0, body.index(old))] = r".*decide"
        mutant = mutant.replace(old, new)
    return mutant, tests
