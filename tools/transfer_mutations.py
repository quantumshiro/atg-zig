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
    ]
    for before, after, check, error in tests:
        if mutant.count(before) != 1 or body.count(check) != 1:
            raise ValueError(f"Section 16 case changed at {before!r}")
        mutant = mutant.replace(before, after)
        expected[body.count("\n", 0, body.index(check)) + 1] = error
    return mutant, expected
