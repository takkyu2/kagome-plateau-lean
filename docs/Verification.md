# Verification and Reproduction

[Challenge.lean](../Challenge.lean) provides the independent specification, and
[Solution.lean](../Solution.lean) assembles the proofs of all ten closed target
propositions specified in [comparator.json](../comparator.json), together with
all definitions appearing in their types.

| Target | Independent declaration | Proof |
| --- | --- | --- |
| `Kagome.model_faithfulness` | [Model](../Challenge.lean#L283) | [Solution](../Solution.lean#L29) |
| `Kagome.crystal_structure` | [Crystals](../Challenge.lean#L284) | [Solution](../Solution.lean#L42) |
| `Kagome.saturation_field` | [Saturation](../Challenge.lean#L285) | [Solution](../Solution.lean#L66) |
| `Kagome.uniform_plateau` | [Uniform interval](../Challenge.lean#L286) | [Solution](../Solution.lean#L85) |
| `Kagome.heisenberg_plateau` | [Isotropic point](../Challenge.lean#L287) | [Solution](../Solution.lean#L96) |
| `Kagome.neutral_spectrum` | [Neutral gap](../Challenge.lean#L288) | [Solution](../Solution.lean#L112) |
| `Kagome.plateau_width` | [Plateau width](../Challenge.lean#L289) | [Solution](../Solution.lean#L115) |
| `Kagome.full_interior` | [Full interior](../Challenge.lean#L290) | [Solution](../Solution.lean#L123) |
| `Kagome.zero_susceptibility` | [Susceptibility](../Challenge.lean#L291) | [Solution](../Solution.lean#L140) |
| `Kagome.local_phases` | [Local observables](../Challenge.lean#L292) | [Solution](../Solution.lean#L144) |

[Verification log](verified.txt) · [Proof guide](Proof.md) ·
[README](../README.md) · [Comparator configuration](../comparator.json)

## Checked inputs

| Component | Checked value |
| --- | --- |
| [Lean](../lean-toolchain) | `leanprover/lean4:v4.36.0`, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Mathlib](../lake-manifest.json) | `v4.36.0`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [Lake project](../lakefile.toml) | Nine pinned dependency checkouts at their exact manifest revisions |
| [Challenge](../Challenge.lean) | `public import Mathlib` only, 294 lines, 17,906 bytes |
| [Proof](../Solution.lean) | 15 modules under `Kagome/` and `Solution.lean` (16 proof modules total) |
| Axiom queries | 12 declarations in [Axioms.lean](../Axioms.lean) and 10 expanded proposition restatements |

Each of the ten independent theorem declarations in `Challenge.lean` contains a
single intentional `by sorry` placeholder, producing expected warnings at lines
283 through 292. The [proof model](../Kagome/Model.lean) reproduces the exact
model definitions independently of `Challenge.lean`; no proof module imports
`Challenge.lean`, introduces a custom axiom, or uses compiler-trusted
evaluation such as `native_decide`.

## Reproduce the checks

Start from a clean checkout with Git, Bash, `elan`, and Python 3.9 or newer
installed, and run all commands from the repository root. The manifest check
uses only the Python standard library and runs offline before fetching Lean
dependencies.

```sh
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
LEAN_NUM_THREADS=1 lake exe cache get
```

With the pinned dependencies and Mathlib cache present and no pre-existing
project build directory, execute the comparison and clean build checks in
order. On macOS, prefix each command with `/usr/bin/time -l` to record the same
timing and peak RSS metrics.

```sh
./scripts/compare.sh
VERIFY_JOBS=2 ./scripts/verify.sh
```

### Comparing the statement with the proof

[scripts/compare.sh](../scripts/compare.sh) validates the committed
[comparator.json](../comparator.json) (which omits `external_kernels`, as
required for Palomar submission) and writes a temporary configuration that
[adds a single external checker](../scripts/compare.sh#L49),
`con-ron --jobs=2 --verified`, deleting the temporary file on exit. Lake
Comparator exports both `Challenge` and `Solution`, checks agreement of all ten
target declarations and their dependencies, and replays the exported solution
with both `con-ron` and Lean's default kernel.

On Linux, Lake Comparator isolates execution with `bubblewrap` and unprivileged
user namespaces. On macOS, because Linux namespaces are unavailable,
[scripts/compare.sh](../scripts/compare.sh) wraps the entire process tree in
macOS Seatbelt (`sandbox-exec`) with an isolated temporary `HOME`, disabled
network access, and write permissions restricted to `.lake/`, the temporary
directory, and `/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which
produces the warning at the top of [verified.txt](verified.txt)). Because this
macOS wrapper does not replicate the hosted Linux sandbox, local scripts should
only be run on trusted checkouts.

### One clean build and declaration audit

[scripts/verify.sh](../scripts/verify.sh) fixes single-threaded environment
variables (`LEAN_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`,
`MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `BLIS_NUM_THREADS=1`,
`NUMEXPR_NUM_THREADS=1`, `PYTHONHASHSEED=0`) and launches up to `VERIFY_JOBS`
workers (default `2`), each running `lean -j1`. The
[driver](../scripts/check.py#L395) strips `.lake/build/lib/lean` from
`LEAN_PATH`, builds all 17 buildable modules (`Challenge` plus 16 proof
modules) once into an empty temporary directory via a
[topological scheduler](../scripts/check.py#L303) (longest import chain: 13
modules), checks each module log in a fixed order, and aborts on any build
error or unexpected warning.

The [source audit](../scripts/check.py#L127) verifies the canonical Apache-2.0
license text, Lean and Mathlib pins, clean dependency git checkouts,
`formalization.yaml` and `CITATION.cff` consistency, file-size and line-count
limits, `module` headers, prohibited tokens, reachability of every proof
module, and verbatim equality between the model sections of `Challenge.lean`
and `Kagome/Model.lean`. After the build, it checks [Axioms.lean](../Axioms.lean)
together with [ten expanded restatements](../scripts/check.py#L360) of the
proposition bodies from `Challenge.lean`, confirming that all 22 queries depend
solely on `propext`, `Classical.choice`, and `Quot.sound`. Finally,
[scripts/Interface.lean](../scripts/Interface.lean#L83) loads `Challenge` and
`Solution` into separate environments, runs
[Lake's axiom and dependency traversal](../scripts/Interface.lean#L53) from
every local kernel declaration (including private lemmas and generated
auxiliaries), checks `Interface` itself outside both mathematical environments,
and verifies exact type and definition agreement with `Lake.Check.compareAt`
and `Lake.Check.checkAxioms`.

## Observed results

The timed runs below were executed on this standalone repository on
2026-12-22 UTC (`18:38:52` to `18:52:24` UTC) on macOS 27.2.1 (`26B131`, arm64)
with Python 3.12.3. Subsequent edits were confined to replacing `LICENSE` with
the verbatim official Apache License 2.0 text from
`https://www.apache.org/licenses/LICENSE-2.0.txt` (updating its expected digest
in `scripts/check.py`), synchronizing the project title and abstract in
`formalization.yaml`, `CITATION.cff`, and `README.md`, and refreshing these
manifest records, leaving all 19 Lean files (`lean-sha256`) byte-for-byte
unchanged. Elapsed times exclude
dependency fetching and Mathlib cache retrieval. Maximum resident set size
(RSS) is reported in bytes by macOS `/usr/bin/time -l`, representing a
single-process peak rather than the sum over concurrent workers or a Linux
cgroup peak.

| Command | Elapsed seconds | Maximum RSS in bytes | Exit status |
| --- | ---: | ---: | ---: |
| `./scripts/compare.sh` | 459.16 | 4,824,039,424 | 0 |
| `VERIFY_JOBS=2 ./scripts/verify.sh` | 352.84 | 3,374,153,728 | 0 |

The combined local verification took 812.00 seconds (13.53 minutes). In the
comparison pass, `con-ron --jobs=2 --verified` accepted all 39,183 exported
declarations (including transitive Mathlib and Lean core dependencies), and
both `con-ron` and Lean's default kernel accepted all ten targets. In the local
interface audit, `Solution` checked all 2,690 local kernel declarations (2,138
theorems and 487 definitions), `Challenge` checked all 89 non-placeholder model
declarations (19 theorems and 70 definitions), and `scripts/Interface.lean`
checked all 43 of its own declarations.

The repository contains 19 Lean source files totaling 14,430 physical lines;
every Lean file begins with `module`, and the longest file is
[Kagome/Cycles.lean](../Kagome/Cycles.lean) at 1,510 lines (well within
Palomar's 10,000-line per-file limit). [Challenge.lean](../Challenge.lean) has
294 lines and 17,906 bytes (within both the 1,000-line / 100 KiB hard cap and
the 300-line / 32 KiB recommended bound). The full repository occupies
712,830 bytes, well below Palomar's 500 MiB limit, and all internal
documentation links and source line anchors were verified to resolve.

## Identifying the checked files

```text
Repository: 35 files, 712830 bytes
Lean files: 19
Verification inputs: 33
lean-sha256        4cf7eb1a9932abc1baaff3b8b865eda5269541cb45a1766caef44c26bf199cb5
inputs-sha256      2c0c72681af69ca21c28d35917adabd5e3d0bd0727e171aa531e4ea1ca4ac8da
repository-sha256  03f983c3bd11177813c55c151a3a0f69c7105c7f7993ab91ee5e51a4c5e75424
```

The [manifest routine](../scripts/check.py#L235) sorts relative paths in
ascending order using forward slashes; each UTF-8 row consists of the lowercase
SHA-256 digest of the file bytes, two spaces, the relative path, and a single
LF newline, and each reported digest is the SHA-256 of the concatenated rows.

* `lean-sha256` covers all 19 Lean source files.
* `inputs-sha256` covers all 33 verification inputs (the 19 Lean files plus 14
  support files: scripts, metadata, `README.md`, `docs/Proof.md`, workflow,
  license, and version pins). The driver verifies this digest before and after
  the clean build and records `sources.sha256` inside `.lake/verify-*/`.
* `repository-sha256` covers every regular file outside `.git` and `.lake`,
  including this document and [verified.txt](verified.txt). To avoid a circular
  hash, the 64 hexadecimal digits on the `repository-sha256` line in each of
  those two records are replaced by 64 zeros during this calculation only; the
  reported byte count uses the actual file sizes.

The initial commit also carries a `Source-Manifest-SHA256` trailer recording
the raw byte-for-byte digest of all 35 release files (including both reports
without zero-substitution). On a clean checkout, the commands below print the
recorded trailer and recompute it:

```sh
git log --max-parents=0 --format='%(trailers:key=Source-Manifest-SHA256,valueonly)'
python3 -B - <<'PY'
import sys
sys.path.insert(0, "scripts")
import check
print(check.digest(check.manifest(check.release_files())))
PY
```

## Metadata and Palomar preflight

[formalization.yaml](../formalization.yaml) is written in the JSON subset of
YAML, and the
[manual GitHub Actions workflow](../.github/workflows/palomar-preflight.yml)
pins `PalomarRegistry/PalomarSubmission` at
`44e9b92236abf993fa0e97c7d01046bd661a8d61`. Local checks using that pinned
pipeline passed `load_formalization_metadata` (person records, ORCID checksum,
original-proof provenance, and arXiv/MSC2020 subject codes),
`inspect_lean_sources` (zero issues across all 19 Lean files),
`load_comparator_config` (all ten target names with no `external_kernels`), and
`repository_license_file` (verbatim official Apache-2.0 text). [CITATION.cff](../CITATION.cff)
also parses cleanly under CFF 1.2.0.

All results reported above were obtained locally; hosted GitHub Actions
execution, Palomar Registry acceptance, Verso rendering, and independent peer
review are outside the scope of this record.
