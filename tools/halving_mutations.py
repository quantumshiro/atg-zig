"""Reject altered widths, correction budgets, load totals and schedule constants."""


def alter(body, mutant):
    edits = (
        ("([8,8],[[(1,1)]]),([4,4],[[(1,1)]])",
         "([1,1],[[(1,1)]]),([4,4],[[(1,1)]])", "theorem decay : run.record.valid"),
        ("⟨1,4,1,12,2,64,1,5,1,[4,4,4,4,", "⟨1,4,1,12,2,64,1,7,1,[4,4,4,4,",
         "theorem charges : run.limits"),
        ("run.record.total = 18", "run.record.total = 19", "theorem cost : run.record.total"),
        ("Binary.precision 58 16 13 = 205", "Binary.precision 58 16 13 = 204",
         "Binary.lanes 58 16 = 341"),
    )
    failures = {}
    for src, dst, proof in edits:
        if mutant.count(src) != 1 or body.count(proof) != 1:
            raise ValueError(f"Missing halving certificate for {proof}")
        mutant = mutant.replace(src, dst)
        failures[1 + body.count("\n", 0, body.index(proof))] = r".*decide"
    return mutant, failures
