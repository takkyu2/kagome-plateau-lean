# Proof Guide: Three-Color Magnon Crystals and Full Spectral Gap on the Kagome Torus

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof assembly](../Solution.lean) · [Verification](Verification.md)

Throughout this guide, we set $J_{xy} = 1$, work at zero temperature, and write
$\Delta$ for the longitudinal XXZ anisotropy. The periodic kagome torus has
Bravais side length $L = 3(n + 3)$ with $n \in \mathbb N$ (exhausting all
compatible sizes $L = 9, 12, 15, \ldots$), total number of spins $V = 3L^2$,
close-packing down-spin count $q = V/9 = 3(n + 3)^2$, and field offset
$\mu = 1 + 2\Delta - h$. Note that $q$ always denotes the close-packing
particle number rather than a wavevector.

## Main mathematical statements

For every fixed $\Delta > -1/2$, set $h_s = 1 + 2\Delta$,
$g = \min(1/2, 1/2 + \Delta)$, $\eta = 2^{-72}$, $K_0 = 2^{2^{2^{256}}}$, and
$K = K_0^2$. For every compatible size $L = 3(n + 3)$ and every field in the
volume-independent open interval $0 < \mu < g/K$, the formalization proves the
following simultaneous conclusions:

$$
\begin{aligned}
E_* &= \frac{V(\Delta - h)}{2} - \mu q = \min \mathrm{spec}\, H_L, \\
\mathcal C_L &= \mathrm{span}_{\mathbb C}\{\Omega_0, \Omega_1, \Omega_2\}
              = \ker(H_L - E_*), \qquad \dim_{\mathbb C}\mathcal C_L = 3, \\
\bigl(2 S_{\mathrm{tot}}^z / V\bigr)\big|_{\mathcal C_L} &= \frac{7}{9} I, \\
\langle \psi, (H_L - E_*)\psi \rangle &\ge
  K^{-1}\min(g - \mu K, \mu\eta)\,\lVert\psi\rVert^2
  \qquad (\psi \perp \mathcal C_L).
\end{aligned}
$$

The final quadratic-form bound imposes no restriction on the total down-spin
number $N$, and [`Gapped`](../Challenge.lean#L154) also proves that the sharp
lower bound on $\mathcal C_L^\perp$ is attained by a nonzero eigenstate. At the
isotropic Heisenberg point $\Delta = 1$, saturation occurs at $h_s = 3$ and the
explicit interval is $3 - 1/(2K) < h < 3$; at zero field ($h = 0$), the
crystal eigenvalue has exchange energy density $1/6$ per spin.

Beyond the explicit near-saturation interval, let $w$ denote the thermodynamic
plateau width. At every fixed $0 < \mu < w$, the exact crystal ground-space
characterization holds for all sufficiently large compatible tori, and on every
compact interior subinterval $[a, b] \subset (0, w)$ both a positive spectral
gap lower bound and a volume threshold can be chosen uniformly (see
[Section 6](#width) for the exact order of quantifiers and limits).

<a id="literature"></a>

## Background literature and module architecture

The three primary references below were consulted directly in their full arXiv
texts for physical background and context:

| Reference | Context |
| --- | --- |
| [M. E. Zhitomirsky and H. Tsunetsugu, *Exact low-temperature behavior of kagomé antiferromagnet at high fields*](https://arxiv.org/pdf/cond-mat/0405578#page=2) (p. 2, Fig. 1 and accompanying text) | Localized alternating-sign magnons on kagome hexagons, maximal independent filling at density $1/9$, and the three translational crystal sublattices. |
| [S. Capponi, O. Derzhko, A. Honecker, A. M. Läuchli, and J. Richter, *Numerical study of magnetization plateaux in the spin-1/2 kagome Heisenberg antiferromagnet*](https://arxiv.org/pdf/1307.0975#page=2) (Section II, eqs. (2)–(4) and following paragraph) | Exact localized-magnon product states at magnetization $7/9$ and fixed-magnetization ground-state energy at the isotropic point, together with the conjectured excitation gap. |
| [J. Motruk and A. Mielke, *Bose-Hubbard model on two-dimensional line graphs*](https://arxiv.org/pdf/1112.0131#page=10) (Proposition 3) | Expansion of low-filling ground states on line graphs of finite $2$-connected planar bipartite graphs in terms of cycle-set states. |

No theorem or numerical estimate from any of these papers is assumed as an
external axiom or dependency. The formalization proves its own tree-based
symmetric-tensor cycle expansion, eliminates noncontractible winding on the
torus, derives finite-dimensional and volume-independent spectral bounds, and
establishes the thermodynamic limits from first principles.

### Module architecture

Every mathematical stage is self-contained inside this repository and maps to
the fifteen implementation modules under `Kagome/` in the dependency order
below:

| Mathematical stage | Lean modules |
| --- | --- |
| Lattice geometry, spin-$1/2$ algebra, saturation decomposition, and localized magnons | [`Kagome/Model.lean`](../Kagome/Model.lean) $\to$ [`Kagome/Magnons.lean`](../Kagome/Magnons.lean) |
| Tree-based symmetric-tensor cycle expansion and planar packing windows | [`Kagome/Cycles.lean`](../Kagome/Cycles.lean) $\to$ [`Kagome/IncidenceKernel.lean`](../Kagome/IncidenceKernel.lean#L322) |
| Periodic incidence kernel, winding elimination, and small-volume spectral estimates | [`Kagome/IncidenceKernel.lean`](../Kagome/IncidenceKernel.lean#L497) $\to$ [`Kagome/Winding.lean`](../Kagome/Winding.lean) $\to$ [`Kagome/FiniteSpectra.lean`](../Kagome/FiniteSpectra.lean) $\to$ [`Kagome/Counting.lean`](../Kagome/Counting.lean#L130) |
| Multiscale color tests, conditional contractions, and large-volume packing budget | [`Kagome/Patches.lean`](../Kagome/Patches.lean) $\to$ [`Kagome/Counting.lean`](../Kagome/Counting.lean#L169) $\to$ [`Kagome/Packing.lean`](../Kagome/Packing.lean) |
| Three-color local patch projections, overlap angles, and uniform field gap | [`Kagome/ProjectionAngles.lean`](../Kagome/ProjectionAngles.lean) $\to$ [`Kagome/FieldGap.lean`](../Kagome/FieldGap.lean) |
| Thermodynamic energy density, seam-measurement width convergence, and susceptibility | [`Kagome/Thermodynamics.lean`](../Kagome/Thermodynamics.lean) $\to$ [`Kagome/Thresholds.lean`](../Kagome/Thresholds.lean) |
| Neutral excitation spectrum, symmetric orthonormalization, and local phase mixtures | [`Kagome/NeutralExcitations.lean`](../Kagome/NeutralExcitations.lean) and [`Kagome/LocalObservables.lean`](../Kagome/LocalObservables.lean) |

## 1. Model and saturation decomposition

In [`Site` and `tri`](../Challenge.lean#L26), the edges of the periodic
triangular lattice serve as kagome sites and the elementary triangles serve as
vertices of the dual honeycomb lattice. The three edge directions
$(1, 0)$, $(0, -1)$, and $(-1, 1)$ are oriented so that each step increases
the hexagon-center color $x_1 - x_2 \bmod 3$ by $1$. Each of the two
orientations of elementary triangles contributes its three cyclic adjacent
pairs of sites. Theorem [`model_faithfulness`](../Solution.lean#L29) proves
that this produces a simple $4$-regular bond graph with no self-loops and no
duplicate undirected bonds.

The Hilbert space consists of complex amplitudes on all subsets $s$ of the $V$
sites (recording down spins), giving dimension $2^V$. With $b_i = S_i^+$
removing a down spin at site $i$, $b_i^\dagger = S_i^-$, $n_i = b_i^\dagger b_i$,
and $S_i^z = 1/2 - n_i$, [`model_faithfulness`](../Solution.lean#L29) verifies
self-adjointness, the Pauli squares $(S_i^\alpha)^2 = I/4$, the on-site
commutation relations, mutual commutativity across distinct sites, and
attainment of the variational minimum of $H_L(\Delta, h)$ by a normalized
eigenstate.

For each honeycomb vertex (elementary triangle) $v$, define the triangle
annihilation operator $A_v = \sum_{i \in v} b_i$, the nonnegative incidence
operator $F = \sum_v A_v^\dagger A_v$, the triangle pair-occupation penalty
$W = \sum_v \sum_{\{i,j\} \subset v} n_i n_j$, and the total down-spin number
$N = \sum_i n_i$. The [saturation expansion](../Kagome/Magnons.lean#L456) and
[local coercivity bound](../Kagome/Magnons.lean#L314) establish

$$
H_L = E_{\mathrm{pol}} I + K_s - \mu N,
\qquad
E_{\mathrm{pol}} = \frac{V(\Delta - h)}{2},
\qquad
K_s = \frac{1}{2} F + \Delta W,
\qquad
0 \le W \le F,
\qquad
K_s \ge g F.
$$

Hexagons of the same color share no vertices. Placing a single alternating-sign
magnon on any $k \le q$ hexagons of one color annihilates every $A_v$ and every
pair term in $W$, so the minimum energy in the $k$-particle sector is exactly
$E_{\mathrm{pol}} - \mu k$. Consequently, the polarized all-up state is the
unique ground state for $h > h_s$ with sharp gap $h - h_s$, multiple particle
sectors tie at $h = h_s$, and for $h < h_s$ the crystal states lie strictly
below the polarized state.

<a id="overlap"></a>

## 2. Three crystal colors and finite-volume overlaps

For a fixed color $a \in \mathbb Z / 3\mathbb Z$, the unnormalized crystal
vector selects one site from each of the $q$ hexagons of color $a$, giving
$6^q$ occupied configurations. Outgoing edges from color-$a$ centers carry sign
$+$ and incoming edges carry sign $-$, so the normalized product $\Omega_a$ has
amplitude magnitude $6^{-q/2}$ on every allowed configuration and one-site
down-spin density $1/6$ on sites touching color $a$ (and $0$ otherwise).

Any configuration common to colors $a$ and $a + 1$ must choose every occupied
site from the edges directed from color $a$ to color $a + 1$. Because each
color-$a$ hexagon has exactly three outgoing edges (for instance, choosing the
$(1, 0)$ edge on every color-$a$ hexagon always produces a shared
configuration), the number $M_L$ of shared configurations satisfies
$1 \le M_L \le 3^q$. Every shared configuration enters the inner product with
the same sign $(-1)^q$, and translation covariance together with Hermitian
symmetry ensures the same off-diagonal value for every unequal pair $a \ne b$.
Combining the [shared-configuration proof](../Kagome/Magnons.lean#L876) with
[translation covariance](../Kagome/LocalObservables.lean#L21) gives

$$
s_L = \langle \Omega_a, \Omega_b \rangle = \frac{(-1)^q M_L}{6^q},
\qquad
0 < |s_L| \le 2^{-q} \qquad (a \ne b).
$$

Even on the smallest torus $L = 9$ ($V = 243$, $q = 27$), this yields
$-2^{-27} \le s_9 \le -6^{-27} < 0$, confirming that the alternating product
states are strictly non-orthogonal at every finite volume (rephasing cannot
change $|s_L|$).

The $3 \times 3$ Gram matrix has eigenvalues $1 + 2 s_L$ (simple) and
$1 - s_L$ (double), all strictly positive. Letting
$\bar{\Omega} = (\Omega_0 + \Omega_1 + \Omega_2)/3$, the
[symmetric orthonormalization](../Kagome/LocalObservables.lean#L102)

$$
B_a = \frac{\Omega_a - \bar{\Omega}}{\sqrt{1 - s_L}}
    + \frac{\bar{\Omega}}{\sqrt{1 + 2 s_L}}
$$

produces an orthonormal basis of $\mathcal C_L$ that transforms covariantly
under lattice translations and preserves the exact particle number,
magnetization, and energy eigenvalue. Because $\lVert B_a - \Omega_a\rVert \le 2^{1-q}$,
the expectation value of any contraction $A$ differs between $B_a$ and
$\Omega_a$ by at most $4 \cdot 2^{-q}$. Both finite-volume orthonormalization
and asymptotic orthogonality of the product states are collected in
[`crystal_structure`](../Solution.lean#L42).

## 3. From planar cycle expansion to the periodic incidence kernel

At saturation, zero kinetic energy corresponds to $A_v \psi = 0$ for every
triangle $v$, which decouples across particle-number sectors $N = k$. In
[the symmetric-tensor encoding](../Kagome/IncidenceKernel.lean#L22), complex
$k$-particle amplitudes are represented as symmetric order-$k$ tensors indexed
by multisets of labels (vanishing whenever a site is repeated), matching the
convention of partial derivatives at the origin so that differentiation $D_i$
simply inserts a label $i$. Second-order derivatives along edges vanish, and
the three edge derivatives around each elementary triangle sum to zero.

### Tree-based cycle expansion

Given an integer pseudometric $d$ and a root $o$, suppose an order-$k$ tensor
$P$ satisfies $D_o P = 0$ and $(D_i - D_j)^{d(i,j)+1} P = 0$. Theorem
[`complete`](../Kagome/Cycles.lean#L1330) proves that $P$ is a linear
combination of products of $k$ cut linear forms indexed by edges of a rooted
tree, where each label is assigned a path $p_i$ to the root whose symmetric
difference satisfies $|p_i \triangle p_j| \le d(i, j)$:

1. Identify labels at distance zero and pick an inclusion-minimal coordinate
   restriction containing the root on which $P$ remains nonzero.
2. Minimality forces every remaining non-root coordinate to divide the
   restricted tensor as a linear factor. Dividing out these factors lowers the
   order for induction, and reinserting them attaches a dedicated terminal tree
   edge to each forced label.
3. In [path extension](../Kagome/Cycles.lean#L597), each newly restored point
   $x$ chooses an existing point maximizing $\max(|p_i| - d(x, i), 0)$ and takes
   the corresponding prefix of $p_i$, preserving both the metric constraints and
   leaf uniqueness.
4. Subtracting the extended product sum eliminates the minimal restriction
   without reviving previously cleared restrictions, terminating the expansion.

Inside a planar window, integrating the triangle null relations along lattice
axes writes each edge derivative as the difference of adjacent face potentials
at tree distance at most $1$. Every edge in the window therefore crosses at
most one cut, and [`Packed`](../Kagome/IncidenceKernel.lean#L356) assigns a
distinct crossing cut to every occupied edge of any configuration carrying
nonzero amplitude (without restricting cut intersections outside the window).

### Eliminating noncontractible winding on the torus

On a periodic torus, a single-valued face potential misses global harmonic
circulations. Theorem [`encoded`](../Kagome/IncidenceKernel.lean#L706) splits
off the two global cycle averages as explicit winding variables while keeping
face potentials periodic, recovering all physical tensor coefficients with
three cyclic winding increments $X$, $Y$, and $-X - Y$.

For $k \ge q$, select a minimal nonzero coordinate restriction that retains the
winding variables. Let $s$ be the number of forced faces, $p$ the highest
nonzero winding order, and $a, b, c$ the winding degrees in the three straight
directions. [Peeling off forced face factors](../Kagome/IncidenceKernel.lean#L1174)
reduces the derivative bound between distinct marked faces by $2$ while leaving
pure winding degrees unchanged, which prevents marked faces from being adjacent.

* [Binary-tensor degree bounds](../Kagome/IncidenceKernel.lean#L734) and
  wrapping around length-$L$ cycles yield $2p \le a + b + c$ and
  $a, b, c \le L$.
* [Detouring around marked triangles along adjacent parallel rows](../Kagome/Winding.lean#L317)
  and averaging over starting points implies that either $2s \le L$ or
  $L x + 3s \le L^2$ holds for all three directions $x \in \{a, b, c\}$.
* After removing $p$ winding derivatives, $k - p$ face cuts remain. Their
  [total perimeter](../Kagome/Winding.lean#L782) is at most $2L^2$; every
  nontrivial cut has perimeter at least $6$, and every cut other than tree
  leaves and at most one root edge has perimeter at least $18$, so
  [`Minimal.estimate`](../Kagome/Winding.lean#L954) gives
  $18(k - p) \le 2L^2 + 12s + 12$.

Since $3q = L^2$, this implies $2L^2 \le 6s + 6 + 9p$. Combining these integer
inequalities in [`no_winding`](../Kagome/Winding.lean#L389) forces $p = 0$ for
every $L \ge 9$. Iterating across minimal restrictions eliminates both winding
variables completely.

Once winding vanishes, all $k$ remaining cuts satisfy $6k \le 2L^2$. Thus every
component with $k > q$ is identically zero, while at $k = q$ every cut must
isolate a single hexagon (or its complement) of perimeter $6$. Because every
elementary triangle touches exactly one chosen hexagon, adjacent triangles lock
all chosen hexagons into a single color class. Translating back to spin
amplitudes establishes [`maximal_kernel` and `higher_kernel`](../Kagome/Winding.lean#L1447)
uniformly across all compatible sizes $L \ge 9$.

## 4. Two volume-independent quadratic estimates

For an arbitrary unnormalized vector $\psi$, write
$f = \langle \psi, F \psi \rangle$ and
$X = \langle \psi, N \psi \rangle - q\lVert\psi\rVert^2$. The predicate
[`Estimates`](../Kagome/Counting.lean#L35) asserts that for every
$\psi \perp \mathcal C_L$ there exists a single defect weight $d \ge 0$ (whose
definition may depend on $L$) such that

$$
X + \eta d \le K f,
\qquad
\lVert\psi\rVert^2 \le K(f + d).
\tag{A}
$$

Theorem [`estimates`](../Kagome/FieldGap.lean#L212) proves (A) for every
$n \in \mathbb N$.

### Integral matrices and small tori

For any positive semidefinite integer matrix with at least one positive
eigenvalue, factoring out the zero-eigenvalue powers from its characteristic
polynomial leaves a nonzero integer constant term of absolute value at least
$1$; bounding the remaining eigenvalues by the matrix dimension and entry cap
yields an explicit lower bound on the smallest positive eigenvalue.
[Finite-matrix spectral bounds](../Kagome/FiniteSpectra.lean#L23) apply this
estimate to local operators after conditioning on the spin configuration
outside their support. Whenever a local term acts on $m \le 2^{252}$ sites with
integer entries bounded by $B \le 2^{260}$, the tower constant satisfies
$(1 + 2^m B)^{2^m} \le K_0$ symbolically without diagonalizing any large
matrix.

Set $M = 2^{120}$. For small tori $L \le 10M$ (which includes $L = 9$), choose
$d$ to be the squared norm of the $N < q$ component of $\psi$. By the periodic
kernel classification of Section 3, both the projection onto $N > q$ and the
projection onto $(N \ge q) \cap \mathcal C_L^\perp$ vanish on $\ker F$.
Applying the integral-matrix bound in
[`small_estimates`](../Kagome/Counting.lean#L130) directly yields both
inequalities in (A).

### Multiscale particle-number budget on large tori

For $L > 10M$, define a local color test at face $x$ and color $a$ requiring
every occupied edge incident to $x$ to touch color $a$, and if $x$ itself has
color $a$, requiring exactly one occupied edge around $x$. A periodic
$\ell^\infty$-window of radius $2^{20}$ is called defective if no single color
passes at every face in the window; here $d$ is the expected number of defects.

1. In [six-vertex allocation](../Kagome/Packing.lean#L34), each cut inside a
   planar window supplies six distinct honeycomb vertices within distance $24$
   of its occupied edge. Using [quiet square shells](../Kagome/Patches.lean#L747),
   any allocation other than the six vertices surrounding a single hexagon
   leaves an unused vertex nearby, forcing color uniformity throughout any
   interior devoid of unused vertices.
2. Each face selects the color passing out to the largest radius. Where two
   colors compete, [well-separated local probes](../Kagome/Patches.lean#L479)
   contract the conditioned mass by $18/19$ per probe up to a local $F$ error.
   Assigning each error term to the first failing radius keeps error supports
   disjoint across scales.
3. Weighting by the [compactly supported exponential](../Kagome/Packing.lean#L394)
   $(1 - 2^{-100})^\rho$ truncated at radius $M$, balancing $6$ vertices per
   occupied edge against $1$ per honeycomb vertex, and summing over all
   translations of the window center yields, in the
   [final aggregation](../Kagome/Packing.lean#L862),

$$
6X + 15\eta d \le 200 J + 2^{259} U,
\qquad
J \le 2^{-100} d + 2^{30} f,
\qquad
U \le K_0 2^{250} f,
$$

where $U$ totals the unallocated weight and $J$ totals the
[color-jump events](../Kagome/Counting.lean#L183). Rearranging gives the first
inequality in (A) without restricting particle number or normalization, and
without introducing a volume-proportional additive error that would obscure the
cost of adding a single particle.

### Patch-projection gap for the three-color subspace

The first inequality in (A) alone does not rule out neutral ($N = q$)
excitations. For a patch $V$ and color $a$,
[`Phase`](../Kagome/ProjectionAngles.lean#L44) defines the local pure-color
subspace where edges in $V$ not touching color $a$ are empty and every color-$a$
hexagon fully contained in $V$ carries an alternating single-magnon ring (with
no constraint on cut hexagons crossing the boundary). Let $Q_x$ be the
orthogonal projection onto the orthogonal complement of the sum of the three
color subspaces on patch $x$.

* Covering the torus by a [maximal $R$-separated net](../Kagome/ProjectionAngles.lean#L520)
  with $R = 2^{16}$, assigning each face to its nearest center, and grouping
  cells within distance $3R$ yields overlapping patches such that any two
  overlapping patches share a window of radius $R/2$, without introducing any
  additional divisibility requirement on $L$.
* Placing [$2{,}000$ separated local probes](../Kagome/ProjectionAngles.lean#L274)
  in the shared window bounds the normalized inner product between distinct
  color subspaces by $2^{-60}$. On every overlap, the three-color decomposition
  is therefore unique and compatible, so propagating across the connected torus
  yields $\ker B \subset \mathcal C_L$ for $B = \sum_x Q_x$.
* Distant patch projections commute, while the negative part of the real
  overlap product of neighboring projections is controlled by the angle bound.
  Theorem [`Mesh.square`](../Kagome/FieldGap.lean#L157) deduces
  $\langle \psi, B\psi \rangle \le 2\lVert B\psi\rVert^2$, hence
  $\lVert\psi\rVert^2 \le 2 \langle \psi, B\psi \rangle$ for all
  $\psi \perp \mathcal C_L$.
* Conditioning on the exterior of a patch,
  [two occupied edges of distinct orientations](../Kagome/ProjectionAngles.lean#L760)
  uniquely determine the passing color, whereas if only one orientation is
  visible, one distant particle can be held fixed while $A_v \psi = 0$ moves
  another onto a distinct edge type. Combining this local kernel inclusion with
  the integral-matrix bound gives
  [`Mesh.compare`](../Kagome/FieldGap.lean#L189),
  $\langle \psi, B\psi \rangle \le K_0 [d + (2 \cdot 2^{20} + 1)^2 f]$.

Combining these bounds yields the second inequality of (A) without ever
treating the three finite-volume crystal products as orthogonal.

## 5. Full excitation gap and neutral spectrum

Substituting (A) into the saturation decomposition shows that for every
$\psi \perp \mathcal C_L$ and $0 < \mu < g/K$,

$$
\begin{aligned}
\langle \psi, (H_L - E_*)\psi \rangle
  &\ge g f - \mu X \ge (g - \mu K) f + \mu\eta d \\
  &\ge K^{-1} \min(g - \mu K, \mu\eta)\,\lVert\psi\rVert^2.
\end{aligned}
$$

Theorem [`Estimates.separate`](../Kagome/FieldGap.lean#L34) establishes this
inequality on the full orthogonal complement $\mathcal C_L^\perp$. Decomposing
an arbitrary vector into its crystal projection and orthogonal remainder
eliminates cross terms because $\mathcal C_L$ is an eigenspace, so positivity
of the gap coefficient immediately gives the
[reverse eigenspace inclusion](../Kagome/FieldGap.lean#L119)
$\ker(H_L - E_*) = \mathcal C_L$.

Within the neutral orthogonal complement $(N = q) \cap \mathcal C_L^\perp$, we
have $X = 0$. The first inequality of (A) gives $\eta d \le K f$, and
eliminating $d$ in the second yields the field-independent lower bound

$$
\langle \psi, K_s \psi \rangle \ge \gamma_{\mathrm{n}}\lVert\psi\rVert^2,
\qquad
\gamma_{\mathrm{n}} = \frac{g\eta}{K(K + \eta)} > 0.
$$

To obtain an explicit upper bound and non-emptiness, the
[neutral trial subspace](../Kagome/NeutralExcitations.lean#L104) replaces one
color-$a$ ring factor by an even-parity ring mode with equal amplitudes on
opposite hexagon edges and directional weights $(1, 0, -1)$. Assigning
independent weights to the $q$ hexagons of one color produces a $q$-dimensional
space; since $q \ge 27 > 3$, it contains a nonzero vector orthogonal to all
three crystal products, whose $K_s$ Rayleigh quotient equals $1/2$. Theorem
[`minimum`](../Kagome/NeutralExcitations.lean#L299) therefore yields a minimum
neutral excitation energy $z_L \in [\gamma_{\mathrm{n}}, 1/2]$ attained by a
nonzero eigenstate common to every magnetic field $h$.

Removing $r$ particles ($N = q - r$) costs exactly $r\mu$, while adding $r$
particles ($N = q + r$) costs at least $r(w_L - \mu)$. Because particle-number
projections commute with $H_L$, the
[sector-by-sector sum](../Kagome/FieldGap.lean#L224) applies directly to
arbitrary superpositions across sectors. For $0 < \mu \le w_L/2$, every
addition sector lies at least $\mu$ above $E_*$, while both single-particle
removal and the neutral minimum $z_L$ are realized; hence
$\gamma_L = \min(\mu, z_L)$, and in particular $\gamma_L = \mu$ for
$0 < \mu \le \min(\gamma_{\mathrm{n}}, g/(2K))$.

<a id="width"></a>

## 6. Finite-volume plateau widths and the thermodynamic limit

In [`Fold`](../Challenge.lean#L118), $E_L(\Delta, h)$ is defined as the
variational ground-state energy on the full Hilbert space,
$d_L(\mu) = [E_L(\Delta, h_s - \mu) - E_*(\Delta, h_s - \mu)]/V$, $w_L$ is the
supremum of nonnegative $\mu$ with $d_L(\mu) = 0$, and $w$ is the supremum of
nonnegative $\mu$ for which $d_L(\mu) \to 0$. The formalization proves both
existence of the limiting energy density and convergence of the plateau
endpoints.

### Existence of the energy density and endpoints

1. Given two compatible sizes with $L \mid L'$, restricting from the larger
   torus to the smaller torus by conditioning on exterior configurations, and
   reversely tiling copies of the smaller torus by a site permutation,
   preserves expected particle density and matches every triangle away from the
   cut boundaries. Theorem [`Cover.density_bound`](../Kagome/Thermodynamics.lean#L764)
   proves $|d_L(\mu) - d_{L'}(\mu)| \le 108(1 + |\Delta|)/L$; comparing any two
   compatible sizes through a common multiple proves that $E_L(\Delta, h)/V$
   converges at every fixed real field $h$.
2. A [two-particle ring trial state](../Kagome/Thermodynamics.lean#L827) places
   two non-adjacent particles on each hexagon of one color with relative
   amplitude $1 : -\sqrt{2}$ on distance-$2$ versus distance-$3$ pairs. Its
   normalized $K_s$ expectation is $(2 - \sqrt{2})q$, giving the common upper
   bound $w_L, w \le 2 - \sqrt{2}$.
3. Monotonicity in $\mu \ge 0$, Lipschitz control in the field, estimate (A),
   and the variational upper bound show in
   [`width_agrees`](../Kagome/Thermodynamics.lean#L1169) that the limiting
   agreement set is exactly $[0, w]$ with $g/K \le w \le 2 - \sqrt{2}$, and
   that $e(\Delta, h_s - \mu)$ lies strictly below the crystal line for every
   $\mu > w$.
4. At finite volume, [`crossing`](../Kagome/Thresholds.lean#L869) proves that
   $w_L = \min_{1 \le r \le V - q} \min \mathrm{spec}(K_s|_{N = q + r}) / r$,
   attained by a nonzero simultaneous eigenstate of $N$ and $H_L$. The finite
   agreement set is $[0, w_L]$, and at $\mu = w_L$ an addition sector crosses
   the crystal line, making the separation measured from the crystal line on
   $\mathcal C_L^\perp$ equal to zero (note that this differs from the next
   spectral gap above the enlarged degenerate ground space at the crossing).

### Seam-measurement site permutation and width convergence

A naive boundary estimate introduces $O(L)$ total energy error, which is too
large to control single-particle additions ($r = 1$). To compare the ratio
$\langle K_s \rangle / r$ uniformly down to $r = 1$,
[`Thresholds`](../Kagome/Thresholds.lean#L28) performs a diagonal projective
measurement in the occupation basis that checks color consistency along a seam
and assigns each site to a replicated copy according to the marked endpoint
rule (tail if unmarked, tip if marked). Because this assignment is a
[bijection of sites](../Kagome/Thermodynamics.lean#L504) on each measurement
outcome, summing over outcomes preserves both the squared norm and the exact
particle number with no cross terms and without assuming factorization across
the cut.

Whenever a seam window is regular, two sites sharing a marked vertex belong to
the same copy, so the lost triangle cancellation is bounded by the opposite-edge
occupation and the window-failure weight. Because remote subwindows are
unaffected by single-edge moves across a cut triangle, the energy cost of the
measurement itself is bounded in terms of $F$. Setting
$\ell = \lceil \log_2 L \rceil$, $u_L = \ell^3 / L$, and
$C = K^4 (1 + |\Delta|) / g$, choosing test radius $512\ell + 4$, and averaging
over seam positions (two powers of $\ell$ from test area and one from strip
width), [`width_finite`](../Kagome/Thresholds.lean#L706) proves for every large
compatible torus and every $N = q + r$ ($r \ge 1$) that

$$
w r \lVert\psi\rVert^2 \le (1 + C u_L)\langle \psi, K_s \psi \rangle.
$$

Connecting to small tori via $w / (1 + C u_L) \le g/K$ gives
$w_L \ge \max\bigl(g/K, w / (1 + C u_L)\bigr)$ for all compatible sizes.
Conversely, for any fixed $\mu > w$ the limiting density offset is strictly
negative, forcing $w_L < \mu$ for all sufficiently large $L$. Thus
[`finite_limit`](../Kagome/Thresholds.lean#L899) establishes $w_L \to w$
without imposing any positive lower bound on $r/V$.

### Interior gap limit and zero susceptibility

For $0 < \mu < w_L$, the finite-volume spectral gap satisfies
$\gamma_L \ge \min(\mu, w_L - \mu, \gamma_{\mathrm{n}})$. Fixing $\Delta > -1/2$
and $0 < \mu < w$ before sending $n \to \infty$,
[`interior`](../Kagome/Thresholds.lean#L1032) obtains

$$
\liminf_{n \to \infty} \gamma_{3(n + 3)}
  \ge \min(\mu, w - \mu, \gamma_{\mathrm{n}}) > 0.
$$

For any compact subinterval $0 < a \le b < w$, choosing $d \in (b, w)$ yields
the uniform positive gap $\min(a, d - b, \gamma_{\mathrm{n}})$ on all
compatible tori large enough that $w_L > d$. (No single uniform positive lower
bound is claimed across the entire open interval $(0, w)$ up to its endpoints.)

Taking the ground-state energy density limit $e(\Delta, h) = \lim_{n \to \infty} E_{3(n+3)}(\Delta, h) / V$
at fixed $\Delta$ and $h$ before differentiating in $h$, we obtain on the open
interior $0 < \mu < w$ that

$$
e(\Delta, h) = \frac{\Delta - h}{2} - \frac{h_s - h}{9},
\qquad
\partial_h e = -\frac{7}{18},
\qquad
m = -2 \partial_h e = \frac{7}{9},
\qquad
\partial_h m = 0.
$$

Theorems [`derivative` and `susceptibility`](../Kagome/Thresholds.lean#L1097)
establish both differentiability and the exact derivatives via `HasDerivAt`,
and prove that every sequence of normalized finite-volume ground states has
magnetization expectation converging to $7/9$, without assuming interchange of
limits and differentiation.

<a id="scope"></a>

## 7. Local observables and scope boundaries

Fix $\Delta > -1/2$, $0 < \mu < w$, and
$c < \min(\mu, w - \mu, \gamma_{\mathrm{n}})$. For all sufficiently large
compatible tori, uniformly over all colors $a$, all site subsets $T$ with
$|T| \le \lfloor q/2 \rfloor$, and all operators $A$ commuting with $S_i^+$ for
every $i \notin T$ (which holds in particular for every operator supported on
$T$), the formalization proves the local commutator inequality

$$
\mathrm{Re}\,\langle A\Omega_a, [H_L, A]\Omega_a \rangle
  \ge c\Bigl(\lVert A\Omega_a\rVert^2 - |\langle \Omega_a, A\Omega_a \rangle|^2\Bigr).
$$

The key ingredient is a
[centered crystal-projection bound](../Kagome/LocalObservables.lean#L344)
showing that after subtracting $\langle \Omega_a, A\Omega_a \rangle \Omega_a$,
the squared norm of the projection of $A\Omega_a$ onto $\mathcal C_L$ is at
most $30 \cdot 2^{-\lfloor q/2 \rfloor}$ times the squared norm of the centered
vector. Furthermore, for any normalized ground vector $\psi \in \mathcal C_L$,
setting $p_a = |\langle B_a, \psi \rangle|^2$ defines a probability
distribution independent of the observable $A$, and
[`mixture`](../Kagome/LocalObservables.lean#L575) proves for every such local
contraction $A$ that

$$
\left|
  \langle \psi, A\psi \rangle
  - \sum_{a \in \mathbb Z / 3\mathbb Z} p_a \langle \Omega_a, A\Omega_a \rangle
\right|
  \le 9\Bigl(4 \cdot 2^{-q} + \sqrt{2^{-\lfloor q/2 \rfloor}}\Bigr)
  \longrightarrow 0.
$$

### Scope and open points

No floating-point approximation or numerical extrapolation is used anywhere in
the proof; all integer inequalities and trial-state evaluations are checked
exactly by the Lean kernel. The formalization does not compute the exact
numerical value of $w$, does not establish a quantitative upper bound on
$w_L - w$, does not address torus side lengths outside $L = 3(n + 3)$, makes no
claim regarding the gap or susceptibility at the plateau endpoints $h = h_s$
and $h = h_s - w$, and does not formulate infinite-volume GNS representations
or momentum-resolved essential-spectrum inclusions.
