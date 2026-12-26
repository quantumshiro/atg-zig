"""Check that Lean rejects changed answers in generated appendix examples."""


def alter(body, mutant):
    checks = {}

    def change(original, replacement, marker, offset=0, diagnostic=r".*decide"):
        nonlocal mutant
        if body.count(original) != 1 or body.count(marker) != 1 or mutant.count(original) != 1:
            raise SystemExit(f"Missing appendix certificate for {marker}")
        line = body.count("\n", 0, body.index(marker)) + 1 + offset
        checks[line] = diagnostic
        mutant = mutant.replace(original, replacement)

    change("def placeValues : Fin 2 → ℕ := ![2,2]",
           "def placeValues : Fin 2 → ℕ := ![2,3]", "theorem radixTable :")
    change("def decodeRow : Fin 4 → Fin 4 := ![0,2,3,1]",
           "def decodeRow : Fin 4 → Fin 4 := ![2,0,3,1]", "theorem decodeTable :")
    change("(flattening component offset K rowCut).rank = 2",
           "(flattening component offset K rowCut).rank = 3", "theorem rankEveryField ", 2)
    change("def blockWitness : Fin 2 → Fin 4 := ![0,1]",
           "def blockWitness : Fin 2 → Fin 4 := ![0,2]", "theorem blockMinor :")
    change("(if crossings leftBlock rightBlock = 0 then (1:ℤ) else -1) = -1",
           "(if crossings leftBlock rightBlock = 0 then (1:ℤ) else -1) = 1",
           "theorem crossingPhase :")
    change("def compiledSector : Fin 3 → Fin 3 → ℤ := ![![1,0,0],![0,-1,0],![0,0,1]]",
           "def compiledSector : Fin 3 → Fin 3 → ℤ := ![![1,0,0],![0,1,0],![0,0,1]]",
           "theorem signedTable :", 1)
    change("Fintype.card (Slice (1 : Level 3)) = 3",
           "Fintype.card (Slice (1 : Level 3)) = 2", "theorem sectorRank :")
    change("(augment_span _) shearWeights = 9",
           "(augment_span _) shearWeights = 8", "theorem optimumValue ", 1, "unsolved goals")
    change("⟨_,li 1, by simp [candidate,places,middle]⟩",
           "⟨_,li 2, by simp [candidate,places,middle]⟩",
           "⟨_,li 1, by simp [candidate,places,middle]⟩", 0, "unsolved goals")
    return mutant, checks
