"""Perturb route direction, coverage, heights, signed decoding and self-application."""


def alter(body, mutant):
    tests = {}
    for header, old, new in (
        ("theorem words_match :", "wordSum (2*x)", "wordSum (4*x)"),
        ("theorem sample_parity_1 :", "toNat = 1", "toNat = 0"),
        ("theorem cover_all :", "x / 4", "x / 3"),
        ("theorem cover_count :", "length = 4", "length = 5"),
        ("theorem packet_count :", "length = 3", "length = 4"),
        ("theorem packet_exact :", " = true", " = false"),
        ("theorem report_row_1 :", " = true", " = false"),
        ("theorem report_trace :", " = false", " = true"),
        ("theorem report_negative :", "(-37)", "(-36)"),
        ("theorem pilot_rows :", "[3,0,2,1]", "[1,3,2,0]"),
        ("theorem pilot_full :", "x.length == 4", "x.length == 3"),
        ("theorem pilot_dest :", "[1,3,2,0]", "[3,0,2,1]"),
        ("theorem pilot_size :", "378,188", "378,189"),
        ("theorem pilot_table :", "[-1,1,1,-1]", "[1,1,1,-1]"),
        ("theorem pilot_self :", "true = (-1)", "true = (1)"),
        ("theorem pilot_rank :", "val = 68", "val = 69"),
        ("theorem pilot_rom :", "false] = (-1)", "false] = (1)"),
    ):
        if body.count(header) != 1:
            raise ValueError(f"Missing assertion {header}")
        line = body[body.index(header):].splitlines()[0]
        if line.count(old) != 1 or mutant.count(line) != 1:
            raise ValueError(f"Unexpected assertion {line}")
        tests[1 + body.count("\n", 0, body.index(header))] = r".*decide"
        mutant = mutant.replace(line, line.replace(old, new))
    return mutant, tests
