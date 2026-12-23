# The 7/9 Magnetization Plateau and Full Spectral Gap in the Spin-1/2 Kagome Heisenberg and XXZ Antiferromagnets

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves ten closed
theorems establishing an incompressible $m = 7/9$ magnetization plateau, the
exact threefold-degenerate ground space spanned by the three
$\sqrt{3} \times \sqrt{3}$ localized-magnon crystal states, and a full spectral
gap (including magnetization-conserving neutral excitations) for the spin-$1/2$
kagome XXZ antiferromagnet across all exchange anisotropies $\Delta > -1/2$,
including the isotropic Heisenberg point $\Delta = 1$. The proofs act directly on the full $2^V$-dimensional spin
Hilbert space, establish both an explicit volume-independent interval below
saturation (valid for every compatible torus, including $L = 9$) and uniform
gap and vanishing-susceptibility theorems throughout the entire open interior
of the thermodynamic plateau, and are independently verified by both Lean's
default kernel and `con-ron`.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Verification log](docs/verified.txt) · [Citation](CITATION.cff)

## Model, volume-independent interval, and spectral gap

We consider spin-$1/2$ degrees of freedom on the two-dimensional periodic
kagome lattice of Bravais side length $L = 3(n + 3)$ with $n \in \mathbb N$
(so $L = 9, 12, 15, \ldots$), total site count $V = 3L^2$, and close-packing
down-spin number $q = V/9 = 3(n + 3)^2$. Counting each undirected
nearest-neighbor bond once and fixing the planar exchange coupling to
$J_{xy} = 1$, the Hamiltonian is

$$
H_L(\Delta, h)
  = \sum_{\langle i, j \rangle}
    \bigl(S_i^x S_j^x + S_i^y S_j^y + \Delta S_i^z S_j^z\bigr)
    - h \sum_i S_i^z,
\qquad
h_s = 1 + 2\Delta,
\quad
\mu = h_s - h.
$$

Define the explicit constants
$g = \min(1/2, 1/2 + \Delta)$, $\eta = 2^{-72}$, $K_0 = 2^{2^{2^{256}}}$, and
$K = K_0^2$. For every fixed $\Delta > -1/2$, every compatible torus size
$L = 3(n + 3)$ (including $L = 9$), and every applied field satisfying
$0 < \mu < g/K$, we prove that

$$
E_0 = \frac{V(\Delta - h)}{2} - \mu q,
\qquad
\ker(H_L - E_0) = \mathrm{span}_{\mathbb C}\{\Omega_0, \Omega_1, \Omega_2\},
\qquad
\gamma_L \ge \frac{\min(g - \mu K, \mu\eta)}{K} > 0.
$$

Here $\gamma_L$ is the sharp lower bound on the quadratic form of $H_L - E_0$
over the entire orthogonal complement of the three-dimensional ground space,
without any restriction on the total down-spin number, and this sharp bound is
attained by a nonzero eigenstate. Every ground vector has exactly $N = q$ down
spins, corresponding to normalized magnetization $2 S_{\mathrm{tot}}^z / V = 7/9$.
At the isotropic Heisenberg point $\Delta = 1$, saturation occurs at $h_s = 3$
and the explicit volume-independent interval is $3 - 1/(2K) < h < 3$. The large
explicit constants are chosen for an unconditional existence proof rather than
for numerical tightness.

**Finite-volume overlaps and covariant orthonormalization.** The three
normalized alternating hexagon-magnon products $\Omega_a$ (`omega`, indexed by
the three translation colors $a \in \mathbb Z / 3\mathbb Z$) are linearly
independent on every compatible torus. For any pair of distinct colors
$a \ne b$, their inner product is $s_L = \langle \Omega_a, \Omega_b \rangle = (-1)^q M_L / 6^q$,
where $M_L \in \mathbb N$ satisfies $1 \le M_L \le 3^q$ and counts the common
configurations shared by the two color classes (see
[docs/Proof.md](docs/Proof.md#overlap)). In particular, this finite-volume
overlap is strictly nonzero for every compatible $L$, yet it decays
exponentially as $|s_L| \le 2^{-q} \to 0$. Symmetrically orthonormalizing
$\{\Omega_0, \Omega_1, \Omega_2\}$ yields a translation-covariant orthonormal
basis $\{B_0, B_1, B_2\}$ of the same three-dimensional ground space with the
exact same energy, particle number, and magnetization. Each basis vector
satisfies $\lVert B_a - \Omega_a \rVert \le 2^{1-q}$, so replacing $\Omega_a$ with $B_a$
changes the expectation value of any contraction by at most $4 \cdot 2^{-q}$.

## Thermodynamic plateau interior and scope

For fixed $\Delta > -1/2$, let $w_L$ be the largest nonnegative offset $\mu$
for which the finite-volume ground energy equals the crystal energy line
$E_0(\Delta, h_s - \mu)$, and let $w$ be the corresponding endpoint for the
thermodynamic ground energy density per spin. Both agreement sets are proved to
be closed intervals $[0, w_L]$ and $[0, w]$ satisfying
$g/K \le w_L, w \le 2 - \sqrt{2}$ and $w_L \to w$ as $L \to \infty$. Writing
$\gamma_{\mathrm{n}} = g\eta / [K(K + \eta)] > 0$, the formalization
establishes the following global properties:

* **Neutral spectrum and near-saturation exact gap.** At every compatible
  volume, the minimum excitation energy $z_L$ inside the $N = q$ sector above
  the crystal line satisfies $\gamma_{\mathrm{n}} \le z_L \le 1/2$ and is
  attained by a nonzero orthogonal eigenstate independent of the magnetic field
  $h$. For every $0 < \mu \le w_L / 2$, the full spectral gap equals
  $\gamma_L = \min(\mu, z_L)$, and sufficiently close to saturation it equals
  $\mu$ exactly.
* **Full thermodynamic plateau interior.** At every fixed $0 < \mu < w$, the
  exact threefold-degenerate crystal ground space holds for all sufficiently large
  compatible tori and the spectral gap satisfies
  $\liminf_{L \to \infty} \gamma_L \ge \min(\mu, w - \mu, \gamma_{\mathrm{n}}) > 0$.
  Moreover, on every compact interior subinterval $[a, b] \subset (0, w)$, both
  a positive gap lower bound and a volume threshold can be chosen uniformly.
* **Zero-temperature susceptibility and ground-state convergence.** Taking the
  compatible-volume limit at fixed $\Delta$ and $h$ before differentiating with
  respect to $h$, the limiting energy density $e(\Delta, h)$ exists at every
  field. Throughout the open interior $0 < \mu < w$, the magnetization
  $-2 \partial_h e(\Delta, h)$ equals $7/9$ identically and has zero field
  derivative, and the expectation value of the magnetization operator converges
  to $7/9$ along every sequence of normalized finite-volume ground states.
* **Local commutator gap and phase mixtures.** Throughout the open interior
  $0 < \mu < w$, local operators supported on at most $\lfloor q/2 \rfloor$
  sites obey a uniform commutator gap inequality around each pure crystal
  product $\Omega_a$. Furthermore, for every normalized ground state
  $\psi \in \mathrm{span}\{\Omega_0, \Omega_1, \Omega_2\}$, there exists
  a single three-component probability distribution over the three colors that
  approximates $\langle \psi, A\psi \rangle$ uniformly across all such local
  contractions $A$ with an error tending to zero as $L \to \infty$.

**Scope limitations.** This formalization does not determine the exact
numerical value of the thermodynamic plateau width $w$, does not treat torus
side lengths outside the compatible sequence $L = 3(n + 3)$, and makes no claim
of a positive spectral gap or vanishing susceptibility at the endpoints
$h = h_s$ or $h = h_s - w$. As detailed in [docs/Proof.md](docs/Proof.md#scope),
the finite-volume local commutator theorem is also distinguished from
infinite-volume GNS or momentum-resolved spectral classifications.

## Verified theorems

All ten comparison targets specified in [comparator.json](comparator.json) are
closed propositions in the `Kagome` namespace. The independent specification in
[Challenge.lean](Challenge.lean) imports only `Mathlib` and leaves one
intentional `by sorry` placeholder at each of the ten target declarations,
while [Kagome/Model.lean](Kagome/Model.lean) defines the identical model using
targeted Mathlib imports and no proof module imports `Challenge.lean`. Common
predicates [`ExactGround` and `Gapped`](Challenge.lean#L149) express the exact
ground-space and spectral-gap assertions.

| Proposition in `Challenge.lean` | Proof in `Solution.lean` | Verified content |
| --- | --- | --- |
| [`ModelFaithfulness`](Challenge.lean#L160) | [`model_faithfulness`](Solution.lean#L29) | Parameterization of compatible sizes $L = 3(n+3)$, full $2^V$-dimensional Hilbert space, simple $4$-regular kagome bond structure, spin-$1/2$ Pauli algebra, self-adjointness of $H_L$, and attainment of the variational ground energy. |
| [`CrystalStructure`](Challenge.lean#L179) | [`crystal_structure`](Solution.lean#L42) | Linear independence, exact energy and magnetization, local one-site densities, translation covariance, strictly nonzero signed overlaps with exponential decay, and symmetric covariant orthonormalization with contraction bounds. |
| [`SaturationField`](Challenge.lean#L198) | [`saturation_field`](Solution.lean#L66) | Positivity of $h_s = 1 + 2\Delta$, characterization of saturation $h \ge h_s$, uniqueness and sharp gap $h - h_s$ of the polarized vacuum for $h > h_s$, and exact ground energies in all sectors $k \le q$. |
| [`UniformPlateau`](Challenge.lean#L212) | [`uniform_plateau`](Solution.lean#L85) | Volume-independent open interval $0 < \mu < g/K$ valid for every compatible size including $L = 9$, full orthogonal-complement gap, exact gap $\mu$ near saturation, and particle-addition cost above $q$. |
| [`HeisenbergPlateau`](Challenge.lean#L221) | [`heisenberg_plateau`](Solution.lean#L96) | Isotropic Heisenberg specialization ($\Delta = 1$, $h_s = 3$) over $3 - 1/(2K) < h < 3$, including the uniform gap at every compatible volume, magnetization $7/9$, and vanishing susceptibility. |
| [`NeutralSpectrum`](Challenge.lean#L227) | [`neutral_spectrum`](Solution.lean#L112) | Existence of a field-independent neutral eigenstate realizing the minimum neutral excitation energy $z_L \in [\gamma_{\mathrm{n}}, 1/2]$ and the exact full gap $\gamma_L = \min(\mu, z_L)$ for $0 < \mu \le w_L / 2$. |
| [`PlateauWidth`](Challenge.lean#L237) | [`plateau_width`](Solution.lean#L115) | Identification of the finite and thermodynamic agreement sets as $[0, w_L]$ and $[0, w]$, convergence $w_L \to w$ with explicit one-sided finite-size control, and an actual level crossing with a sector $k > q$ at $\mu = w_L$. |
| [`FullInterior`](Challenge.lean#L251) | [`full_interior`](Solution.lean#L123) | Full gap on $(0, w_L)$ at fixed volume, eventual exact crystal ground space and $\liminf$ gap bound throughout $(0, w)$, and uniform positive gap bounds on every compact subinterval $[a, b] \subset (0, w)$. |
| [`ZeroSusceptibility`](Challenge.lean#L262) | [`zero_susceptibility`](Solution.lean#L140) | Existence of the limiting energy density $e(\Delta, h)$ at every field, exact values at and above saturation and on the closed plateau $[0, w]$, a strict upper bound by the crystal energy line below the plateau ($h < h_s - w$), differentiability with magnetization $7/9$ and zero susceptibility on $(0, w)$, and magnetization convergence along every sequence of normalized ground states. |
| [`LocalPhases`](Challenge.lean#L274) | [`local_phases`](Solution.lean#L144) | Eventual uniform local commutator gap around each pure crystal phase and a common three-component classical mixture approximating all local contractions uniformly in the ground space. |

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical guide
mapping the proof steps to the fifteen Lean modules under `Kagome/` and
discussing the background literature.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 recorded in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
From the repository root, with Git, Bash, `elan`, and Python 3.9 or newer
installed, run:

```sh
python3 -B scripts/check.py --manifest
LEAN_NUM_THREADS=1 lake exe cache get
./scripts/compare.sh
./scripts/verify.sh
```

The manifest command checks all repository digests offline without touching
Lean build artifacts. `scripts/compare.sh` validates the committed
[comparator.json](comparator.json), writes a temporary configuration adding
only `con-ron --jobs=2 --verified`, and runs Lake Comparator so that both the
Lean default kernel and `con-ron` independently replay all ten exported
targets. `scripts/verify.sh` runs a single clean parallel build (with up to two
single-threaded workers, controlled by `VERIFY_JOBS`), instantiates all ten
expanded proposition bodies against `Solution.lean`, and audits every local
declaration and axiom dependency. All proofs depend exclusively on the three
standard axioms `propext`, `Classical.choice`, and `Quot.sound`. See
[docs/Verification.md](docs/Verification.md) and
[docs/verified.txt](docs/verified.txt) for platform details, macOS sandbox
isolation, and measured verification records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, the formal proofs, verification
scripts, and documentation were developed with OpenAI Codex on Lean 4.36.0 and
Mathlib v4.36.0. No theorem from any background paper is assumed as an external
dependency; the checks reported here constitute a local self-assessment and do
not constitute independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly), recording the ten comparison targets, background references, and
scope boundaries. The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (requiring the repository to
be public).
