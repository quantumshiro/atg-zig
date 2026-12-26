"""A forced padding bit cannot serve as an original source."""


def alter(body, mutant):
    marker = "def decoder : Source → Wires := ![6,7,8,9,10,11,0,1]"
    proof = "  first := decoder\n  cover := by decide +kernel"
    if body.count(marker) != 1 or body.count(proof) != 1:
        raise ValueError("Missing repacking certificate")
    mutant = mutant.replace(marker, marker.replace("[6,7", "[12,7"))
    tests = {2 + body.count("\n", 0, body.index(proof)): r".*decide"}
    move = "def parentMap : Wires → Wires := ![0,1,4,5"
    progress = "theorem falls : ∀ j,"
    bits = "theorem shared_bits : 2*150 = 300"
    for old, new, line in (
        (move, move.replace("[0,1,4,5", "[0,1,2,5"), progress),
        (bits, bits.replace("300", "150"), bits),
    ):
        if body.count(old) != 1 or body.count(line) != 1 or mutant.count(old) != 1:
            raise ValueError(f"Missing relay assertion {old}")
        tests[1 + body.count("\n", 0, body.index(line))] = r".*decide"
        mutant = mutant.replace(old, new)
    return mutant, tests
