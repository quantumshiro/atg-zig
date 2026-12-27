"""Independently perturb the active and discarded RAM sums at both signs."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem frozen_cost :", " = 128", " = 127"),
        ("theorem frozen_pin0 :", "entry false", "entry true"),
        ("theorem frozen_pin1 :", "entry true", "entry false"),
        ("theorem chain_winner :", " = winner", " = start"),
        ("theorem chain_saving :", " + 40", " + 39"),
        ("theorem chain_work :", "work corrected.2", "0"),
        ("theorem chain_kept :", "17/64", "16/64"),
        ("theorem chain_cut :", "-1/64", "1/64"),
        ("theorem chain_positive :", "(-2:ℤ)", "(-3:ℤ)"),
        ("theorem chain_negative :", "-(2:ℚ)", "(2:ℚ)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
