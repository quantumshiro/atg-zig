"""A forced padding bit cannot serve as an original source."""


def alter(body, mutant):
    marker = "def decoder : Source → Wires := ![6,7,8,9,10,11,0,1]"
    proof = "  first := decoder\n  cover := by decide +kernel"
    if body.count(marker) != 1 or body.count(proof) != 1:
        raise ValueError("Missing repacking certificate")
    return (mutant.replace(marker, marker.replace("[6,7", "[12,7")),
            {2 + body.count("\n", 0, body.index(proof)): r".*decide"})
