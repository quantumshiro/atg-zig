"""The path padding and the sparse-power edge must agree exactly."""


def alter(body, mutant):
    expected = {}
    for before, after, marker in [
        ("  levelLog := 115\n", "  levelLog := 114\n", "  levelLog_ok := by"),
        ("theorem actual_swap : H.edge (1,.inr true,", "theorem actual_swap : H.edge (1,.inr false,",
         "  fin_cases i <;> fin_cases j <;> simp [H,power,exch,"),
    ]:
        if mutant.count(before) != 1 or body.count(marker) != 1:
            raise ValueError(f"Expected one generated port check at {marker!r}")
        mutant = mutant.replace(before, after)
        expected[1 + body.count("\n", 0, body.index(marker))] = r".*decide"
    return mutant, expected
