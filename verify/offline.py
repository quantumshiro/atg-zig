"""Check OpenAI modules, the bridge and fresh Zig output with an existing Mathlib build."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

from vendor_check import ROOT, VENDOR, check

negative = "--negative" in sys.argv
cases = [Path(f).resolve() for f in sys.argv[1:] if f != "--negative"]
if negative and not cases:
    sys.exit("The negative check needs generated Lean cases.")
override = os.environ.get("MATHLIB_PACKAGES")
packages = Path(override).resolve() if override else None
os.chdir(ROOT)
check()
local_config = Path(".cache/mathlib-packages")
if not packages and local_config.is_file():
    candidate = Path(local_config.read_text().strip())
    if candidate.is_dir():
        packages = candidate
base = packages or Path(".lake/packages").resolve()
mathlib = base / "mathlib"
built = mathlib / ".lake/build/lib/lean/Mathlib.olean"
if not built.exists():
    sys.exit("Run the Mathlib setup in verify/README.md or set MATHLIB_PACKAGES to a built Lake packages directory.")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
expected = Path("lean-toolchain").read_text().strip().split(":v")[-1]
if f"version {expected}," not in version:
    sys.exit(f"Lean {expected} required, found {version}")
if (mathlib / ".git").exists():
    rev = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    if f'rev = "{rev}"' not in Path("lakefile.toml").read_text():
        sys.exit(f"Unexpected Mathlib revision {rev}. See verify/lakefile.toml")
else:
    rev = str(built.stat().st_mtime_ns)

out = Path(".cache/oleans").resolve()
out.mkdir(parents=True, exist_ok=True)
libs = sorted(p for p in base.glob("*/.lake/build/lib/lean") if p.is_dir())
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
flags = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
context = repr((version, rev, base, flags)).encode()

sources = {
    ".".join(f.relative_to(VENDOR).with_suffix("").parts): (VENDOR, f)
    for f in VENDOR.rglob("*.lean")
}
for f in [*Path("AtgCheck").rglob("*.lean"), Path("AtgCheck.lean")]:
    sources[".".join(f.with_suffix("").parts)] = (Path("."), f)
imports = re.compile(r"^(?:public )?(?:meta )?import (?:all )?((?:OAI|AtgCheck)[\w.]*)", re.M)
deps = {name: set(imports.findall(f.read_text())) for name, (_, f) in sources.items()}
graph = TopologicalSorter(deps)
graph.prepare()
keys = {}


def compile_one(name):
    root, src = sources[name]
    dest = out / (name.replace(".", "/") + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    stamp = dest.with_suffix(".hash")
    inputs = "".join(keys[i] for i in sorted(deps[name])).encode()
    digest = sha256(src.read_bytes() + context + inputs).hexdigest()
    # An interactive Lean invocation may overwrite an object without updating
    # our dependency stamp. Rebuild it before checking downstream cases.
    if not (dest.exists() and stamp.exists()
            and dest.stat().st_mtime_ns <= stamp.stat().st_mtime_ns
            and stamp.read_text() == digest):
        print("Checking", name, flush=True)
        stamp.unlink(missing_ok=True)
        if subprocess.run([*flags, "-R", root, "-o", dest, src], env=env).returncode:
            return False
        stamp.write_text(digest)
    keys[name] = digest
    return True


try:
    jobs = int(os.environ.get("ATG_LEAN_JOBS", "4"))
    if jobs < 1:
        raise ValueError
except ValueError:
    sys.exit("ATG_LEAN_JOBS must be a positive integer.")

with ThreadPoolExecutor(max_workers=jobs) as pool:
    pending = {}
    while graph.is_active():
        for name in graph.get_ready():
            pending[pool.submit(compile_one, name)] = name
        if not pending:
            break
        for task in wait(pending, return_when=FIRST_COMPLETED).done:
            name = pending.pop(task)
            if task.result():
                graph.done(name)
failed = set(sources) - set(keys)
if failed:
    sys.exit("Unbuilt modules: " + ", ".join(sorted(failed)))
print(f"{len(keys)} Lean modules checked on Lean {expected}", flush=True)

for case in cases:
    result = subprocess.run([*flags, case], env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    if result.returncode or "sorryAx" in result.stdout:
        sys.exit("Lean did not certify the generated cases")
    count = len(re.findall(r"^(?:example|theorem)\b", case.read_text(), re.M))
    if not count:
        sys.exit("Empty set of Lean cases")
    print(f"Lean checked {count} generated declarations in {case.name}")
    if negative:
        # A rejected file is not enough. Check that Lean rejected the
        # specific false conclusion, after accepting the unmodified proof.
        body = case.read_text()
        known = "theorem checked : X.rank = 4 := by"
        if body.count(known) != 1:
            sys.exit("The rank example for the mutation test changed.")
        with tempfile.TemporaryDirectory(dir=".cache") as work:
            bad = Path(work) / "Mutant.lean"
            # Keep line numbers stable. Require a mathematical failure at
            # each altered assertion in addition to the rank diagnostic.
            circuit = "example : (output * slices input [observe 0 second, observe 0 first]) 0 0 = (-16:ℤ)"
            rail = "example : (1:ℚ) = ((-8796084633601:ℚ)"
            if body.count(circuit) != 1 or body.count(rail) != 2:
                sys.exit("The circuit or rail examples for the mutation test changed.")
            lines = [body[:body.index(t)].count("\n") + 1 for t in (circuit, rail)]
            mutant = body.replace(known, known.replace("= 4", "= 5"))
            mutant = mutant.replace(circuit, circuit.replace("-16", "-15"))
            mutant = mutant.replace(rail, rail.replace("-8796084633601", "-8796084633600"), 1)
            high = "def high0 : Binary.Number := [(1000,false)]"
            high_check = "theorem checked0 : Binary.split 1000"
            enormous = "def large0 : Binary.Number := [(1000000000130,false)]"
            recovery_check = "theorem reconstructed0 : Binary.recovery 1"
            if any(body.count(t) != 1 for t in (high, high_check, enormous, recovery_check)):
                sys.exit("Missing wide controller or rail certificate")
            bad_high_line = body[:body.index(high_check)].count("\n") + 1
            recovery_line = body[:body.index(recovery_check)].count("\n") + 1
            mutant = mutant.replace(high, high.replace("1000", "999"))
            mutant = mutant.replace(enormous, enormous.replace("130,false", "129,false"))
            # Both independently generated embeddings must be checked against
            # the exported distance table, even if they agree with one another.
            table = "def distances : Matrix (Fin 4) (Fin 4) ℚ := !![((0:ℚ)/1),((2:ℚ)/1)"
            if body.count(table) != 1:
                sys.exit("Missing squared distances for the congruence test.")
            mutant = mutant.replace(table, table.replace("2:ℚ", "3:ℚ"))
            for proof in ("theorem d_original ", "theorem d_reduced "):
                if body.count(proof) != 1:
                    sys.exit("Missing congruence proof.")
                lines.append(body[:body.index(proof)].count("\n") + 1)
            scale = "def scale : Fin 2 → ℚ := ![(1:ℚ)*2^(-17:ℤ)"
            failed = "· exact ⟨0, by norm_num [target, scale, rows, Fin.sum_univ_two]⟩"
            if body.count(scale) != 1 or body.count(failed) != 1:
                sys.exit("Missing signed-plane comparison.")
            mutant = mutant.replace(scale, scale.replace("-17:", "-7:"))
            lines.append(body[:body.index(failed)].count("\n") + 1)
            powers = "def powers : Fin 3 → ℤ := ![0,-240,240]"
            repeated = "· exact ⟨-1, by norm_num [accuracy, demand, digits, powers, Fin.sum_univ_succ]"
            if body.count(powers) != 1 or body.count(repeated) != 1:
                sys.exit("Missing repetition test.")
            mutant = mutant.replace(powers, powers.replace("-240", "-239"))
            lines.append(body[:body.index(repeated)].count("\n") + 1)
            box = "def insideSquared : ℚ := ((145:ℚ)/18)"
            final = "    dist (chord a b lowerParam) (chord c d upperParam)^2 = insideSquared := by"
            if body.count(box) != 1 or body.count(final) != 1:
                sys.exit("Missing rectangle certificate.")
            mutant = mutant.replace(box, box.replace("145:", "144:"))
            lines.append(body[:body.index(final)].count("\n") + 1)
            term = "def G1 : ℚ := ((-1:ℚ)*2^(3:ℤ))"
            step = "theorem output1 : Entry 1 1 2 3 (0) Z1 G1 L1 := by"
            if body.count(term) != 1 or body.count(step) != 1:
                sys.exit("Missing high term of the template.")
            mutant = mutant.replace(term, term.replace("3:ℤ", "2:ℤ"))
            lines.append(body[:body.index(step)].count("\n") + 1)
            spare = "def spare : Bundle Site := [(1,2),(4,4)]"
            if body.count(spare) != 1:
                sys.exit("Missing spare edges in the path example.")
            mutant = mutant.replace(spare, spare.replace("(1,2)", "(0,1)"))
            routing_line = body[:body.index("  decide +kernel", body.index(spare))].count("\n") + 1
            lift = "def rows : Matrix (Fin 17) (Fin 8) ℚ := !![1,1,1,1"
            annihilates = "theorem annihilates (i : Fin 17)"
            if body.count(lift) != 1 or body.count(annihilates) != 1:
                sys.exit("Missing repeated integral dictionary.")
            mutant = mutant.replace(lift, lift.replace("[1,1", "[0,1"))
            lines.append(body[:body.index(annihilates)].count("\n") + 1)
            digits = "def digits : ℕ := 3"
            selected = "theorem selected : ⌈precisionCost (some 2) 255 / copies⌉₊ = digits"
            if body.count(digits) != 1 or body.count(selected) != 1:
                sys.exit("Missing denominator selector certificate.")
            mutant = mutant.replace(digits, digits.replace(":= 3", ":= 2"))
            lines.append(body[:body.index(selected)].count("\n") + 1)
            weight = "def signedWeight : ℤ := -1"
            residual = "theorem residual : (5/8:ℚ) * signedWeight"
            if body.count(weight) != 1 or body.count(residual) != 1:
                sys.exit("Missing signed interpolation witness.")
            mutant = mutant.replace(weight, weight.replace("-1", "1"))
            lines.append(body[:body.index(residual)].count("\n") + 1)
            decoder = "def decoder : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,3,1]]"
            corrected = "theorem correction : signs (decoder 2 3)"
            if body.count(decoder) != 1 or body.count(corrected) != 1:
                sys.exit("Missing boundary decoder.")
            mutant = mutant.replace(decoder, decoder.replace("0,2,3,1", "0,2,1,3"))
            decoder_line = body[:body.index(corrected)].count("\n") + 1
            interior = "def interior : ℕ := 4"
            parity = "theorem parity : ∀ c, (read c 0"
            graded = "def tiny : ℚ := ((47:ℚ)*2^(-14:ℤ))"
            identity = "theorem recover : keep + tiny + large"
            if any(body.count(t) != 1 for t in (interior, parity, graded, identity)):
                sys.exit("Missing tile or graded expansion certificate.")
            mutant = mutant.replace(interior, interior.replace(":= 4", ":= 3"))
            mutant = mutant.replace(graded, graded.replace("47:ℚ", "46:ℚ"))
            parity_line = body[:body.index(parity)].count("\n") + 1
            lines.append(body[:body.index(identity)].count("\n") + 1)
            rate = "def selectedRate : ℕ := 307"
            hi_rate = "theorem highRate : config.highRate"
            if body.count(rate) != 1 or body.count(hi_rate) != 1:
                sys.exit("Missing weighted substitution certificate.")
            mutant = mutant.replace(rate, rate.replace("307", "306"))
            lines.append(body[:body.index(hi_rate)].count("\n") + 1)
            traffic = "def traffic : ℕ := 4"
            congestion = "theorem capacity : (2:ℕ) * traffic"
            port_map = "def origin : Fin 16 → Fin 8 := ![0,1,"
            inverse_port = "theorem inverse : ∀ i, origin (pick i)"
            if any(body.count(t) != 1 for t in (traffic, congestion, port_map, inverse_port)):
                sys.exit("Missing route capacity or restoration certificate.")
            mutant = mutant.replace(traffic, traffic.replace(":= 4", ":= 3"))
            lines.append(body[:body.index(congestion)].count("\n") + 1)
            mutant = mutant.replace(port_map, port_map.replace("![0,1,", "![1,1,"))
            port_line = body[:body.index(inverse_port)].count("\n") + 1
            order = "def sortedIdx : Fin 19 → Fin 19 := ![2,7,"
            inverse_order = "theorem inverse : ∀ i, undo (sortedIdx i)"
            packing = "def packedIdx : Fin 4 → Fin 8 := ![0,1,5,6]"
            unique = "theorem unique_output : ∀ i j, packedIdx i"
            if any(body.count(t) != 1 for t in (order, inverse_order, packing, unique)):
                sys.exit("Missing lifted sorter or sparse compaction certificate.")
            mutant = mutant.replace(order, order.replace("![2,7,", "![7,7,"))
            mutant = mutant.replace(packing, packing.replace("![0,1,", "![0,0,"))
            order_line = body[:body.index(inverse_order)].count("\n") + 1
            compact_line = body[:body.index(unique)].count("\n") + 1
            subdivision = "def subdivisions : Fin 4 → ℕ := ![66,33,110,132]"
            check_floor = "theorem restored : ∀ i, subdivisions i = ports i"
            amount = "def supplyBits : Fin 8 → ℕ := ![295,221,246,1183,591,147,492,1478]"
            inside = "theorem inside : supplyBits ∈ net AtgCheck.Motif.q denominator radius := by"
            if any(body.count(t) != 1 for t in (subdivision, check_floor, amount, inside)):
                sys.exit("Missing motif selection or subdivision certificate.")
            mutant = mutant.replace(subdivision, subdivision.replace("33,", "34,"))
            mutant = mutant.replace(amount, amount.replace("1478]", "1500]"))
            split_line = body[:body.index(check_floor)].count("\n") + 1
            lines.append(body[:body.index(inside)].count("\n") + 1)
            sys.path.insert(0, str(ROOT.parent / "tools"))
            import circuit_mutations
            import halving_mutations
            import rounds_mutations
            import planes_mutations
            import task_tree_mutations
            import tasks_mutations
            import zig_mutations
            import load_mutations
            import probe_mutations
            import shrink_mutations
            import task_sum_mutations
            import tag_ram_mutations
            import packets_mutations
            import islands_mutations
            import task_truth_mutations
            import motif_mutations
            import fusion_mutations
            import island_ram_mutations
            import source_mutations
            import lift_mutations
            import delayed_mutations
            import chain_mutations
            import pipeline_mutations
            import repack_mutations
            import lanes_mutations
            import poincare_mutations
            import appendix_mutations
            import transfer_mutations
            diagnostics = {}
            for suite in (appendix_mutations, transfer_mutations, poincare_mutations, lanes_mutations, circuit_mutations, halving_mutations, rounds_mutations, planes_mutations, task_tree_mutations, tasks_mutations, zig_mutations, load_mutations, probe_mutations, shrink_mutations, task_sum_mutations, tag_ram_mutations, packets_mutations, islands_mutations, task_truth_mutations, motif_mutations, fusion_mutations, island_ram_mutations, source_mutations, lift_mutations, delayed_mutations, chain_mutations, pipeline_mutations, repack_mutations):
                mutant, tests = suite.alter(body, mutant)
                if diagnostics.keys() & tests.keys() or mutant.count("\n") != body.count("\n"):
                    sys.exit(f"Overlapping diagnostics or changed line numbering in {suite.__name__}")
                diagnostics.update(tests)
            bad.write_text(mutant)
            # Deliberate failures can emit several diagnostics each. Let Lean
            # reach every altered declaration before matching individual errors.
            max_errors = max(500, 8 * (len(diagnostics) + len(lines) + 10))
            rejection = subprocess.run([*flags, f"-DmaxErrors={max_errors}", bad], env=env, text=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            expected = ["Mutant.lean:", "rank_certificate", "X.rank = 4", "X.rank = 5"]
            if not rejection.returncode or not all(t in rejection.stdout for t in expected):
                print(rejection.stdout, end="")
                sys.exit("Lean did not reject the false rank for the expected reason")
            for line, reason in diagnostics.items():
                if not re.search(rf"Mutant\.lean:{line}:\d+: error: {reason}", rejection.stdout):
                    print(rejection.stdout, end="")
                    sys.exit(f"Missing expected certificate failure on line {line}")
            print(f"Checked {len(diagnostics)} additional mutation diagnostics.")
            for line in [bad_high_line, recovery_line, order_line, compact_line, split_line]:
                if not re.search(rf"Mutant\.lean:{line}:\d+: error: .*decide", rejection.stdout):
                    print(rejection.stdout, end="")
                    sys.exit(f"Lean did not reject the altered certificate on line {line}")
            for line in lines:
                match = rf"Mutant\.lean:{line}:\d+: error: unsolved goals"
                if not re.search(match, rejection.stdout):
                    print(rejection.stdout, end="")
                    sys.exit(f"Lean did not reject the false equation on line {line}")
            if not re.search(rf"Mutant\.lean:{routing_line}:\d+: error: .*decide", rejection.stdout):
                print(rejection.stdout, end="")
                sys.exit("Lean did not reject the reused wire in the path certificate")
            if not re.search(rf"Mutant.lean:{decoder_line}:\d+: error: .*decide", rejection.stdout):
                print(rejection.stdout, end="")
                sys.exit("Lean did not reject the wrong inverse for the signed support")
            if not re.search(rf"Mutant\.lean:{parity_line}:\d+: error: .*decide", rejection.stdout):
                sys.exit("Lean did not reject the wrong tile symbol")
            if not re.search(rf"Mutant\.lean:{port_line}:\d+: error: .*decide", rejection.stdout):
                sys.exit("Lean did not reject the misdirected port bit")
            print("Negative tests passed. Lean rejected the false rank, circuit entry, rail sum, high error, squared distance, digit exponent, repetition precision, interpolated distance, template correction, wire multiplicity, integral dictionary, denominator selector, exterior sign, boundary decoder, tile parity, graded expansion, substitution rate, route capacity, port bit, trillion-bit rail exponent, sorter permutation, repeated output, motif mass and supply radius.")
