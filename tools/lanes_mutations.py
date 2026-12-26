"""Reject a strict underestimate of the maximum Walsh imbalance."""


def alter(body, mutant):
    test = "theorem peak : passes 8 rows 10 = true"
    if body.count(test) != 1 or mutant.count(test) != 1:
        raise ValueError("Missing packed shear-list certificate")
    return (mutant.replace(test, test.replace("rows 10", "rows 9")),
            {1 + body.count("\n", 0, body.index(test)): r".*decide"})
