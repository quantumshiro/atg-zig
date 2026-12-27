"""Reject wrong pin reads, selectors, pointers and totals from island_ram_cases.zig."""


def alter(body, mutant):
    expected = {}
    tests = [
        ("image_bounds", "rom.length = 40", "rom.length = 39"),
        ("branch_0_0", "scores0.getD 0", "scores0.getD 1"),
        ("branch_0_1", "scores0.getD 1", "scores0.getD 2"),
        ("branch_0_2", "scores0.getD 2", "scores0.getD 1"),
        ("branch_1_0", "scores1.getD 0", "scores1.getD 1"),
        ("branch_1_1", "scores1.getD 1", "scores1.getD 0"),
        ("branch_1_2", "scores1.getD 2", "scores1.getD 0"),
        ("cpu_bad_setting", ".getD 0", ".getD 4"),
        ("cpu_bad_pad", ".getD 1", ".getD 4"),
        ("cpu_bad_other", ".getD 2", ".getD 4"),
        ("cpu_bad_late", ".getD 3", ".getD 4"),
        ("cpu_indirect", "lastPointer = 10", "lastPointer = 9"),
        ("totals_0", ".sum = 2", ".sum = 3"),
        ("totals_1", "(-1:ℤ)", "(0:ℤ)"),
    ]
    section = body.index("namespace IslandRamCheck")
    end = body.index("end IslandRamCheck", section)
    for theorem, before, after in tests:
        start = body.index(f"theorem {theorem} :", section, end)
        line = body[start:body.index("\n", start)]
        if line.count(before) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Section 11 RAM case changed at {theorem}")
        mutant = mutant.replace(line, line.replace(before, after))
        expected[body.count("\n", 0, start) + 1] = r".*decide"
    return mutant, expected
