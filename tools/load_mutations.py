"""Reject a changed raw score, an equality flagged as a cut and a later pass."""


def alter(body, mutant):
    diagnostics = {}
    for assertion, old, new in (
        ("theorem raw0 : Score.summarize rows0 ![8,8] 32 64 = ", "⟨0,1572864⟩", "⟨0,1572863⟩"),
        ("theorem raw32 : Score.summarize rows32 ![8,8] 32 64 = ", "⟨0,524288⟩", "⟨1,524288⟩"),
        ("theorem selected : Score.first 32 1024 1048576 tested = ", "some (33,", "some (34,"),
    ):
        marker = assertion + old
        if body.count(marker) != 1 or mutant.count(marker) != 1:
            raise ValueError(f"Missing load comparison {marker}")
        diagnostics[1 + body.count("\n", 0, body.index(marker))] = r".*decide"
        mutant = mutant.replace(marker, assertion + new)
    return mutant, diagnostics
