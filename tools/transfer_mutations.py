"""Mutations of the positive cases emitted by transfer_cases.zig."""


def alter(body, mutant):
    """Return mutated source and the expected diagnostic at each failed check."""
    expected = {}
    # Each replacement affects a separate proof. Check the exact failing line
    # even when Lean rejects an earlier mutation in this same file.
    tests = [
        ("theorem samples : (25:ℕ)", "theorem samples : (24:ℕ)", "theorem samples : (25:ℕ)", r".*decide"),
        ("def realCoord : ℤ := 21", "def realCoord : ℤ := 20", "theorem residue : (realCoord-1)%5", r".*decide"),
        ("theorem exact_cover : (400:ℚ)", "theorem exact_cover : (399:ℚ)", "theorem exact_cover : (400:ℚ)", r"unsolved goals"),
        ("(-1/6:ℚ) * chart", "(1/6:ℚ) * chart", "(4/1) = d := by", r"unsolved goals"),
        ("(377/45920:ℚ) * W", "(378/45920:ℚ) * W", "(4/1) = kept := by", r"unsolved goals"),
        ("    + y 0 * x 1 * v 2", "    - y 0 * x 1 * v 2", "(e 1*c 2+c 1*e 2)*v 0 := by", r"unsolved goals"),
        ("xi z + xi (-z) = (-32:ℝ)", "xi z + xi (-z) = (-31:ℝ)", "theorem trace_conjugates (z", r"unsolved goals"),
        ("≤ (14666272737649:ℝ)", "≤ (0:ℝ)", "  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]", r".*linarith"),
        ("def primePower : ℕ := 4", "def primePower : ℕ := 5", "theorem round_five : 5^", r".*decide"),
        ("    + 27 * a^1 * b^0", "    + 26 * a^1 * b^0", "  linear_combination 25*h", r".*ring"),
        ("((25:ℤ)*(1) - 1)", "((25:ℤ)*(0) - 1)", "((25:ℤ)*(0) - 8) % 4 = 0 := by", r".*decide"),
        ("(-3/1:ℚ)*chartPower", "(3/1:ℚ)*chartPower", "(-2)*D + (0)*E := by", r"unsolved goals"),
        ("def traceG : ℤ := 28", "def traceG : ℤ := 24", "theorem corrected_trace : traceG", r".*decide"),
    ]
    for before, after, check, error in tests:
        if mutant.count(before) != 1 or body.count(check) != 1:
            raise ValueError(f"Section 16 case changed at {before!r}")
        mutant = mutant.replace(before, after)
        expected[body.count("\n", 0, body.index(check)) + 1] = error
    return mutant, expected
