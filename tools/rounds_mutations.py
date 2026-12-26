"""The cut example attains equality, so even one extra bit must fail."""


def alter(body, mutant):
    tests = {}
    for old, new in (
        ("minimum 300 2 37 11 = 836000", "minimum 300 2 37 11 = 835999"),
        ("ceilingLog 836000 252 = 210672", "ceilingLog 836000 252 = 210671"),
        ("theorem cuts : 48^100", "theorem cuts : 49^100"),
        ("with_active 100 147 193 1 384", "with_active 100 289 193 1 384"),
    ):
        if body.count(old) != 1 or mutant.count(old) != 1:
            raise ValueError(f"Missing size comparison {old}")
        tests[1 + body.count("\n", 0, body.index(old))] = r".*decide"
        mutant = mutant.replace(old, new)
    mutant = mutant.replace("theorem exact_cuts : (48:ℝ)", "theorem exact_cuts : (49:ℝ)")
    mutant = mutant.replace("shrink_iff (x:=48) (y:=384)", "shrink_iff (x:=49) (y:=384)")
    mutant = mutant.replace("theorem total : (147:ℝ) ≤ (193:ℝ)", "theorem total : (289:ℝ) ≤ (193:ℝ)")
    return mutant, tests
