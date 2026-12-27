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
        ("fixture.g = [4096, 1023, 254", "fixture.g = [4096, 1023, 253", "theorem descent_rows :", r".*decide"),
        ("theorem exact_width : (90-1", "theorem exact_width : (91-1", "theorem exact_width :", r".*decide"),
        ("fixture.g 1 = 1023", "fixture.g 1 = 1022", "theorem first_delay :", r".*decide"),
        ("descent_budget : (17-1", "descent_budget : (18-1", "theorem descent_budget :", r".*decide"),
        ("window.low = (-6274:ℤ)", "window.low = (-6275:ℤ)", "theorem window_lower :", r".*decide"),
        ("window.budget 102 = 6376", "window.budget 102 = 6375", "theorem window_grid :", r".*decide"),
        ("axial_total : (592:ℕ)", "axial_total : (593:ℕ)", "theorem axial_total :", r".*decide"),
        ("rail_rebate : (2-(1:ℚ)/16)", "rail_rebate : (2-(1:ℚ)/15)", "theorem rail_rebate :", r"unsolved goals"),
        ("(x:=19) (by decide) (by decide) = some (4, 4)", "(x:=19) (by decide) (by decide) = some (4, 3)", "theorem balance_bucket :", r".*decide"),
        ("def requested : Fin 8 → ℕ := ![1, 0", "def requested : Fin 8 → ℕ := ![0, 1", "theorem interval_destination :", r".*decide"),
        ("def delivered : Fin 8 → Fin 8 := ![1, 4, 6", "def delivered : Fin 8 → Fin 8 := ![1, 4, 4", "theorem interval_unique :", r".*decide"),
        ("(layout.encode active) = [true, false", "(layout.encode active) = [true, true", "theorem duplicated_tape :", r".*decide"),
        ("rounded_depth : 512*2^(11-1)", "rounded_depth : 512*2^(12-1)", "theorem rounded_depth :", r".*decide"),
        ("(b:=2) 2 (0, 3)).1.val = 1", "(b:=2) 2 (0, 3)).1.val = 0", "theorem tile_xor :", r".*decide"),
        ("def before : Fin 8 → ℕ := ![0, 0", "def before : Fin 8 → ℕ := ![0, 1", "theorem tiled_reads :", r".*decide"),
        ("def original : List ℤ := [1, 0", "def original : List ℤ := [1, 1", "theorem observed_slices :", r".*decide"),
        ("def observed : Fin 4 → ℤ := ![2, 0", "def observed : Fin 4 → ℤ := ![1, 0", "theorem identity_plus :", r".*decide"),
        ("(132:ℕ) = 4+2*16*4", "(131:ℕ) = 4+2*16*4", "theorem public_witnesses :", r".*decide"),
    ]
    for before, after, check, error in tests:
        if mutant.count(before) != 1 or body.count(check) != 1:
            raise ValueError(f"Sections 14–16 case changed at {before!r}")
        mutant = mutant.replace(before, after)
        expected[body.count("\n", 0, body.index(check)) + 1] = error
    return mutant, expected
