"""Negative kernel replays for color subdivision and probe activation."""


def alter(body, mutant):
    edits = (
        ("1 71 9 = ⟨27,62,89⟩", "1 71 9 = ⟨27,61,89⟩", "theorem center_shape : Subdivision.profile 1 71"),
        ("⟨1000000,112,7,165,1,1⟩", "⟨1000000,112,7,120,1,1⟩", "theorem large_budget : largeSpec.Valid"),
        ("(18,19),(21,21),(23,23)", "(18,18),(21,21),(23,23)", "(idSlot (straight.src (i,j))"),
        ("sample.potential old = ⟨435746", "sample.potential old = ⟨435747", "theorem grid_value : sample.potential"),
        ("sample.loss new old = ⟨776929", "sample.loss new old = ⟨776928", "theorem grid_loss : sample.loss"),
        ("sample.margin 3 old new", "sample.margin 2 old new", "theorem three_probes : sample.margin"),
        ("⟨89680,53067⟩", "⟨89681,53067⟩", "theorem signed_gradient : sample.derivative"),
        ("List (Option Bool) := [none,some true", "List (Option Bool) := [none,some false",
         "(List.finRange 19).map (fun j => (sample.mark old"),
    )
    tests = {}
    for old, new, anchor in edits:
        if body.count(old) != 1 or mutant.count(old) != 1 or body.count(anchor) != 1:
            raise ValueError(f"Missing probe obligation for {anchor}")
        tests[1 + body.count("\n", 0, body.index(anchor))] = r".*decide"
        mutant = mutant.replace(old, new)
    return mutant, tests
