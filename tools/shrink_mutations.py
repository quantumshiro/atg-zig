"""The two corrections are charged separately but squared together."""


def alter(body, mutant):
    diagnostics = {}
    for header, old, new in (
        ("theorem stored : ∀ i, counts seq", "![2,1,1,1,1]", "![1,2,1,1,1]"),
        ("theorem encoded : fits.code.pack", "[true,false,false,true", "[true,false,false,false"),
        ("theorem cutoffs : (recd.high,", "(8,4,144)", "(8,4,80)"),
        ("theorem power : (recd.shift,", "(37,18)", "(37,12)"),
        ("theorem full_width : ∀ i, recd.supply", "![20,22,18,", "![20,22,0,"),
        ("theorem energy : (recd.first,", "(15435,17624)", "(17624,15435)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing histogram assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected histogram equation {line}")
        diagnostics[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, diagnostics
