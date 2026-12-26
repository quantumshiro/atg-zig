"""Negative replays for the complete polynomial and the symbolic scale."""

def alter(body, mutant):
    # Keep one independent failure per theorem, with the same line count.
    edits = (
        ("some 1267650600228229401496703115376⟩",
         "some 1267650600228229401496703115377⟩", "theorem dual_valid : dual.Two"),
        ("theorem solo_loss : solo.level.twice = 578368",
         "theorem solo_loss : solo.level.twice = 578367", "theorem solo_loss : solo.level.twice"),
        ("90330,158456325028528674637331951289⟩",
         "90329,158456325028528674637331951289⟩", "theorem dual_split : Digits.split dual.C"),
        ("[(word,[x,16+y,20+x,b,4+z])]", "[(word,[x,16+y,20+y,b,4+z])]",
         "theorem expansion : monomials ="),
        ("map entry = [-16,4,-9,-6]", "map entry = [-16,4,-10,-6]",
         "theorem all_entries : (List.range 4).map entry"),
        ("def program : List Edge := [(0,0,0,5,0,0)",
         "def program : List Edge := [(0,0,0,1,0,0)", "theorem routed_columns : program ="),
    )
    tests = {}
    for original, changed, anchor in edits:
        if body.count(original) != 1 or mutant.count(original) != 1 or body.count(anchor) != 1:
            raise ValueError(f"Missing circuit obligation for {anchor}")
        tests[1 + body.count("\n", 0, body.index(anchor))] = r".*decide"
        mutant = mutant.replace(original, changed)
    return mutant, tests
