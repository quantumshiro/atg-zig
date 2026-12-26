"""Check that Lean rejects changed answers in generated appendix examples."""


def alter(body, mutant):
    checks = {}

    def change(original, replacement, marker, offset=0):
        nonlocal mutant
        if body.count(original) != 1 or body.count(marker) != 1 or mutant.count(original) != 1:
            raise SystemExit(f"Missing appendix certificate for {marker}")
        line = body.count("\n", 0, body.index(marker)) + 1 + offset
        checks[line] = r".*decide"
        mutant = mutant.replace(original, replacement)

    change("def placeValues : Fin 2 → ℕ := ![2,2]",
           "def placeValues : Fin 2 → ℕ := ![2,3]", "theorem radixTable :")
    change("def decodeRow : Fin 4 → Fin 4 := ![0,2,3,1]",
           "def decodeRow : Fin 4 → Fin 4 := ![2,0,3,1]", "theorem decodeTable :")
    change("(flattening component offset K rowCut).rank = 2",
           "(flattening component offset K rowCut).rank = 3", "theorem rankEveryField ", 2)
    change("def blockWitness : Fin 2 → Fin 4 := ![0,1]",
           "def blockWitness : Fin 2 → Fin 4 := ![0,2]", "theorem blockMinor :")
    return mutant, checks
