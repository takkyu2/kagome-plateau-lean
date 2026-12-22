#!/usr/bin/env python3
"""Build and audit the proof once, or verify the release manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "2"))
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
GOALS = [
    ("Kagome.model_faithfulness", "ModelFaithfulness", Path("Solution.lean")),
    ("Kagome.crystal_structure", "CrystalStructure", Path("Solution.lean")),
    ("Kagome.saturation_field", "SaturationField", Path("Solution.lean")),
    ("Kagome.uniform_plateau", "UniformPlateau", Path("Solution.lean")),
    ("Kagome.heisenberg_plateau", "HeisenbergPlateau", Path("Solution.lean")),
    ("Kagome.neutral_spectrum", "NeutralSpectrum", Path("Solution.lean")),
    ("Kagome.plateau_width", "PlateauWidth", Path("Solution.lean")),
    ("Kagome.full_interior", "FullInterior", Path("Solution.lean")),
    ("Kagome.zero_susceptibility", "ZeroSusceptibility", Path("Solution.lean")),
    ("Kagome.local_phases", "LocalPhases", Path("Solution.lean")),
]
TARGETS = [name for name, _, _ in GOALS]
STATEMENTS = [f"theorem {name.split('.')[1]} : {prop} := by sorry" for name, prop, _ in GOALS]
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar person records and fixed CFF layout without a YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [person]
            and project["responsible_maintainers"] == [person["name"]], "Unexpected project metadata")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex"
            and methods[0].get("tool_setup") and methods[0].get("prompting_notes"),
            "Unexpected automation metadata")
    proof, *references = meta["sources"]
    require(proof["title"] == project["name"] and proof["authors"] == project["authors"]
            and proof["type"] == "original-proof" and proof["relationship"] == "other",
            "Unexpected proof provenance")
    require(len(references) == 3 and all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["authors"] and all(isinstance(a, str) and a.strip() for a in ref["authors"])
        for ref in references), "Invalid background references")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Proof metadata mismatch")
    results = status["main_results"]
    require(len(results) == len(GOALS), "Wrong number of main results")
    for result, (name, _, path) in zip(results, GOALS):
        require(result["declaration"] == name and result["file"] == str(path)
                and result["comparator_config"] == "comparator.json"
                and result["sorry_count"] == 0 and result["axioms"] == AX
                and result["literature_dependencies"] == [], f"Result metadata mismatch for {name}")
    given, family = person["name"].split()
    header, _, keywords = read("CITATION.cff").partition("keywords:\n")
    require(header.splitlines() == [
        "cff-version: 1.2.0",
        'message: "If you use this Lean 4 formalization, please cite it using these metadata."',
        f'title: "{project["name"]} (Lean 4 Formalization)"',
        "type: software", "authors:",
        f"  - family-names: {family}", f"    given-names: {given}",
        '    affiliation: "Sakana AI"',
        f'    orcid: "https://orcid.org/{person["orcid"]}"',
        'repository-code: "https://github.com/takkyu2/kagome-plateau-lean"',
        f'license: {project["license"]}'], "CITATION.cff does not match formalization.yaml")
    terms = keywords.splitlines()
    require(all(t.startswith("  - ") and t[4:].strip() for t in terms)
            and {"  - Lean 4", "  - XXZ model", "  - kagome lattice"} <= set(terms),
            "Invalid citation keywords")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name == ".git":
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def audit():
    require(1 <= JOBS <= 2, "Invalid number of workers")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    require("commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected Lean revision")
    require(hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() ==
            "a5f0860d469b1870844fefc6a15c894842443dd4c7028b9df5c8adc98822b935",
            "Unexpected build settings")
    require(hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() ==
            "0f2a5e12212f3b193e2e04b50d62be84b1ec8dd89b362d3891bb7f457e6c3ea4",
            "Unexpected package manifest")
    deps = load_json("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", REV)], "Unexpected Mathlib revision")
    for dep in deps:
        root = Path(".lake/packages", dep["name"])
        actual = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
        subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
        extra = subprocess.check_output(["git", "-C", root, "ls-files", "--others",
                                         "--exclude-standard", "--", "*.lean"])
        require(not extra, f"Untracked Lean sources in {root}")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    spec = read("Challenge.lean")
    require(len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
            "Challenge too large")
    require(len(spec.splitlines()) <= 300 and Path("Challenge.lean").stat().st_size <= 32768,
            "Exceeds the recommended Challenge size")
    require(spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
            "Unexpected challenge imports")
    model = read("Kagome/Model.lean").split("/-!", 1)[1].removesuffix("end Kagome\n")
    header = "module\n\npublic import Mathlib\n\n/-!"
    require(spec == header + model + "\n".join(STATEMENTS) + "\n\nend Kagome\n",
            "Statement and solution must have identical model source")
    require(re.findall(r"^theorem .*", spec, re.M) == STATEMENTS and spec.count("sorry") == len(GOALS),
            "Only the ten independent statements may contain placeholders")
    solution = read("Solution.lean")
    inventory = ["Kagome." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    for (name, prop, path), statement in zip(GOALS, STATEMENTS):
        require(read(path).count(statement.removesuffix(" by sorry")) == 1,
                f"Missing unconditional proof of {name} : {prop}")
    require(inventory and len(set(inventory)) == len(inventory), "Invalid solution inventory")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
            "Update Axioms.lean")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("Kagome").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    total = 0
    sizes = {"comparator.json": 2**20, "lakefile.toml": 2**20, "lakefile.lean": 2**20,
             "LICENSE": 2**20, "formalization.yaml": 256 * 1024}
    require(Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
            "Expected only lakefile.toml")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    for path in release_files():
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    print(f"Project size {total} bytes, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(len(actual) == 19 and actual == set(files), "Unexpected or missing Lean source")
    graph = {}
    for p in files:
        code = read(p)
        require(not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Module header, symlink or line limit: {p}")
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            for statement in STATEMENTS:
                scan = scan.replace(statement, "", 1)
        match = BAN.search(scan)
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps = imports(code)
        require(all(n == "Mathlib" or n.startswith(("Mathlib.", "Kagome.")) for n in deps),
                f"Forbidden import in {p}")
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps if n.startswith("Kagome.")}
    visited = {Path("Challenge.lean")}
    stack = [Path("Solution.lean")]
    while stack:
        path = stack.pop()
        require(path in graph, f"Missing module {path}")
        if path not in visited:
            visited.add(path)
            stack.extend(graph[path])
    require(visited == set(graph), "Unreachable proof module")
    return graph, inventory, files


SUPPORT = tuple(map(Path, (
    ".gitignore", ".github/workflows/palomar-preflight.yml", "README.md", "CITATION.cff",
    "docs/Proof.md", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json",
    "LICENSE", "scripts/verify.sh", "scripts/check.py", "scripts/compare.sh",
    "formalization.yaml")))
RECORDS = {Path("docs/Verification.md"), Path("docs/verified.txt")}
RECORD_HASH = re.compile(rb"(?m)^repository-sha256  ([0-9a-f]{64})$")


def manifest(paths, *, normalize=False):
    """Hash raw bytes in path order. Only the two records carry the digest of their own tree."""
    rows = []
    for path in sorted(paths, key=lambda p: p.as_posix()):
        raw = path.read_bytes()
        if normalize and path in RECORDS:
            raw, count = RECORD_HASH.subn(b"repository-sha256  " + b"0" * 64, raw)
            require(count == 1, f"Expected one repository digest in {path}")
        rows.append(f"{hashlib.sha256(raw).hexdigest()}  {path.as_posix()}\n")
    return "".join(rows)


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def check_manifest():
    """Check a release offline, without building or reading a dependency cache."""
    files = set(release_files())
    lean = {p for p in files if p.suffix == ".lean"}
    require(len(lean) == 19 and set(SUPPORT) | RECORDS | lean == files,
            "Unexpected or missing release file")
    repository = digest(manifest(files, normalize=True))
    summary = [f"Repository: {len(files)} files, {sum(p.stat().st_size for p in files)} bytes",
               f"Lean files: {len(lean)}", f"Verification inputs: {len(files - RECORDS)}"]
    print(*summary, sep="\n")
    hashes = [f"lean-sha256        {digest(manifest(lean))}",
              f"inputs-sha256      {digest(fingerprint(lean))}",
              f"repository-sha256  {repository}"]
    print(*hashes, sep="\n")
    for path in sorted(RECORDS):
        lines = read(path).splitlines()
        require(all(lines.count(row) == 1 for row in summary + hashes), f"Manifest mismatch in {path}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as output:
        p = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                           stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    return label, p.returncode, dest


def report(result):
    label, status, path = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [f"{label}:{lines.index(s) + 1}:8: warning: declaration uses `sorry`"
                    for s in STATEMENTS]
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "warning:" not in output, f"{label} failed or warned (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        while index < len(order) and order[index] in results:
            p = order[index]
            report(results.pop(p))
            index += 1
            print(f"[{index}/{len(order)}] Built {p}", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted(m[2].split(", ")) == sorted(AX), "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


def restate():
    """Extract each proposition body from Challenge and check it with the proof.

    Keep the physical definitions in their original namespace. The independent
    full model is compared constant by constant by scripts/Interface.lean.
    """
    spec = read("Challenge.lean")
    code = """module

public import Solution

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Kagome Kagome.Gap Kagome.Fold

namespace Restated

"""
    names = []
    for name, prop, _ in GOALS:
        short = name.split(".")[1]
        prefix = f"def {prop} : Prop :=\n"
        require(spec.count(prefix) == 1, f"Missing unique definition of {prop}")
        body = spec.split(prefix, 1)[1].split("\n\n", 1)[0]
        require(body.strip() and all(line.startswith("  ") for line in body.splitlines()),
                f"Unexpected body of {prop}")
        code += f"theorem {short} :\n{body} := {name}\n\n"
        names.append("Restated." + short)
    return (code + "end Restated\n\nset_option pp.fullNames true\n" + "".join(
                "#print axioms " + n + "\n" for n in names), names)


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [p for p in lean_path.split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for root in roots:
        for item in ("Kagome", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *roots])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        shadow = work / "Restated.lean"
        source, names = restate()
        shadow.write_text(source, encoding="utf-8")
        reports = batch(pool, logs, [("axioms", ["Axioms.lean"]), ("independent", [str(shadow)])])
        check_axioms(reports["axioms"], inventory)
        check_axioms(reports["independent"], names)
        print(f"Checked {len(inventory)} solution and {len(names)} restated theorems.",
              flush=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text("".join(".".join(p.with_suffix("").parts) + "\n"
                                   for p in sorted(graph) if p != Path("Challenge.lean")), encoding="utf-8")
        driver = lib / "scripts/Interface.olean"
        driver.parent.mkdir(exist_ok=True)
        batch(pool, logs, [("interface", [f"--load-dynlib={lake}", "-o", str(driver),
                                         "--run", "scripts/Interface.lean", "comparator.json", str(modules)])])


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest]")
    start = time.monotonic()
    graph, inventory, files = audit()
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    print(f"All local Lean checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
