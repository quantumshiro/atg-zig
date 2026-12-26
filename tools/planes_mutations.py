"""Check the interval bounds, its exact weight, whole-table choice and one output."""


def alter(body, mutant):
    tests = {}
    for old, new in (
        ("theorem breakpoints : (1 : ℤ) = 1 ∧ (1000000000000 : ℤ)",
         "theorem breakpoints : (1 : ℤ) = 1 ∧ (999999999999 : ℤ)"),
        ("theorem gap_mass : AtgCheck.Binary.eq [(1,true),(1000000000000,false)] [(1,true)",
         "theorem gap_mass : AtgCheck.Binary.eq [(1,true),(1000000000000,false)] [(1,false)"),
        ("[signed (-2) 1, signed 7 1] = [-1,1]", "[signed (-2) 1, signed 7 1] = [0,1]"),
        ("(integer (3*(-2) + (-5)*7)) [(0,true)", "(integer (3*(-2) + (-5)*7)) [(0,false)"),
    ):
        if body.count(old) != 1 or mutant.count(old) != 1:
            raise ValueError(f"Missing plane witness {old}")
        tests[1 + body.count("\n", 0, body.index(old))] = r".*decide"
        mutant = mutant.replace(old, new)
    return mutant, tests
