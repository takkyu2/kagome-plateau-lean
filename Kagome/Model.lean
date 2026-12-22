module

-- Maintain the same instance order as the full Mathlib import in Challenge.
-- This includes proof arguments for the adjoint and for real differentiation.
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Kagome 7/9 plateau, spin 1/2 XXZ and Heisenberg

The full spin space is indexed by subsets of the 3L² sites. A site
is an oriented edge between triangular-lattice hexagon centres. Each
centre-to-centre direction increases the colour by one. Each elementary
triangle contributes its three undirected bonds. Jxy = 1.

The normalized alternating products have nonzero finite-volume overlaps.
CrystalStructure also specifies a covariant orthonormal basis exponentially
close to them. The ground space in every statement uses the products.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome

/-- Bravais side length L. -/ abbrev side (n : ℕ) := 3 * (n + 3)
/-- A cyclic coordinate modulo L. -/ abbrev Coord (n : ℕ) := ZMod (side n)
/-- Hexagon centres. -/ abbrev Face (n : ℕ) := Coord n × Coord n
/-- One of three oriented edges per cell. -/ abbrev Site (n : ℕ) := Face n × Fin 3
/-- The two elementary triangle orientations. -/ abbrev Vertex (n : ℕ) := Face n × Bool
/-- Translation colours. -/ abbrev Color := ZMod 3
/-- Complex amplitudes on down-spin sets. -/ abbrev Wave (X : Type) := EuclideanSpace ℂ (Finset X)
/-- Linear spin operators. -/ abbrev Op (X : Type) := Module.End ℂ (Wave X)
/-- Number of spins V. -/ def vol (n : ℕ) : ℕ := 3 * side n ^ 2
/-- Close-packing number V/9. -/ def filled (n : ℕ) : ℕ := 3 * (n + 3) ^ 2

variable {n : ℕ}
/-- Centre colour x₁ − x₂ modulo three. -/ def color (x : Face n) : Color :=
  ZMod.castHom (dvd_mul_right 3 (n + 3)) Color (x.1 - x.2)
/-- Three directions increasing the colour by one. -/ def dir (i : Fin 3) : Face n :=
  if i = 0 then (1, 0) else if i = 1 then (0, -1) else (-1, 1)
/-- Head of an edge. -/ def tip (e : Site n) : Face n := e.1 + dir e.2
/-- Cyclic list of the sites of a triangle. -/ def tri (v : Vertex n) (i : Fin 3) : Site n :=
  let x := v.1
  if i = 0 then (x, 0)
  else if i = 1 then (x + dir 0, if v.2 then 2 else 1)
  else if v.2 then (x - dir 1, 1) else (x - dir 2, 2)
/-- Whether either end of a site has the chosen colour. -/
def touches (a : Color) (e : Site n) : Prop := color e.1 = a ∨ color (tip e) = a
/-- For a touching edge, the centre with the chosen colour. -/
def owner (a : Color) (e : Site n) : Face n := if color e.1 = a then e.1 else tip e
/-- Every centre of a fixed colour. -/
def palette (n : ℕ) (a : Color) : Finset (Face n) := univ.filter (fun x => color x = a)

/-- Exactly one particle on the six edges of each selected hexagon, vacuum elsewhere. -/
def Fits (a : Color) (s : Finset (Site n)) : Prop :=
  s.card = filled n ∧ (∀ e ∈ s, touches a e) ∧ s.image (owner a) = palette n a

/-- Outgoing edges have sign +, incoming edges sign −. -/
def crystal (n : ℕ) (a : Color) : Wave (Site n) :=
  WithLp.toLp 2 fun s => if Fits a s then (-1 : ℂ) ^ (s.filter (fun e => color (tip e) = a)).card else 0
/-- The normalized product for one colour. -/
def omega (n : ℕ) (a : Color) : Wave (Site n) := (‖crystal n a‖ : ℂ)⁻¹ • crystal n a
/-- Complex span of all three products. -/ def crystals (n : ℕ) := Submodule.span ℂ (Set.range (omega n))

variable {X : Type} [Fintype X] [DecidableEq X]

/-- S⁺ removes a down spin. -/
def ann (e : X) : Op X where
  toFun ψ := WithLp.toLp 2 fun s => if e ∈ s then 0 else ψ (insert e s)
  map_add' φ ψ := by ext s; by_cases h : e ∈ s <;> simp [h]
  map_smul' z ψ := by ext s; simp
/-- Spin lowering S⁻. -/ def cre (e : X) : Op X := LinearMap.adjoint (ann e)
/-- Projector onto a down spin. -/ def occ (e : X) : Op X := cre e * ann e
/-- Longitudinal spin. -/ def sz (e : X) : Op X := (2 : ℂ)⁻¹ • (1 : Op X) - occ e
/-- First transverse spin. -/ def sx (e : X) : Op X := (2 : ℂ)⁻¹ • (ann e + cre e)
/-- Second transverse spin. -/ def sy (e : X) : Op X := (Complex.I * 2)⁻¹ • (ann e - cre e)
/-- Total down-spin count. -/ def number (X : Type) [Fintype X] [DecidableEq X] : Op X := ∑ e : X, occ e
/-- The all-up vector. -/ def vacuum (X : Type) [Fintype X] : Wave X := EuclideanSpace.single ∅ 1
/-- XXZ exchange with planar coefficient one. -/ def bond (Δ : ℝ) (i j : X) : Op X :=
  sx i * sx j + sy i * sy j + (Δ : ℂ) • (sz i * sz j)
/-- Total longitudinal spin divided by V/2. -/ def magnetization (n : ℕ) : Op (Site n) :=
  ((2 : ℂ) / vol n) • (∑ i : Site n, sz i)

/-- Each pair of successive sites on each triangle is counted once. -/
def ham (n : ℕ) (Δ h : ℝ) : Op (Site n) :=
  (∑ v : Vertex n, ∑ i : Fin 3, bond Δ (tri v i) (tri v (i + 1))) -
    (h : ℂ) • (∑ i : Site n, sz i)
/-- Candidate saturation field. -/ def hs (Δ : ℝ) := 1 + 2 * Δ
/-- All-up energy. -/ def polarized (n : ℕ) (Δ h : ℝ) : ℝ := vol n * (Δ - h) / 2
/-- Energy of any normalized vector in the crystal span. -/
def line (n : ℕ) (Δ h : ℝ) : ℝ := polarized n Δ h - (hs Δ - h) * filled n
/-- Unnormalized quadratic form. -/ def rayleigh (H : Op X) (ψ : Wave X) : ℝ := (inner ℂ ψ (H ψ)).re
/-- A lower bound on every Rayleigh quotient. -/
def Lower (H : Op X) (E : ℝ) : Prop := ∀ ψ, E * ‖ψ‖ ^ 2 ≤ rayleigh H ψ
/-- The eigenspace at energy E. -/ def Level (H : Op X) (E : ℝ) := Module.End.eigenspace H (E : ℂ)

/-- Local coercivity coefficient. -/ def g (Δ : ℝ) := min (1 / 2) (1 / 2 + Δ)

namespace Basis
/-- Lattice translation on sites. -/ def shift (x : Face n) : Equiv.Perm (Site n) :=
  (Equiv.addRight x).prodCongr (Equiv.refl (Fin 3))
/-- Translation on configurations. -/ def move (x : Face n) := Equiv.finsetCongr (shift x)
end Basis

namespace Gap
/-- Local finite-matrix bound. -/ def K₀ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℕ)^256))
/-- Volume-independent comparison constant. -/ def K : ℝ := K₀ ^ 2
/-- Penalty per detected defect. -/ def eta : ℝ := ((2 : ℝ)^72)⁻¹
/-- Explicit full gap bound. -/ def gamma (Δ μ : ℝ) := K⁻¹ * min (g Δ - μ*K) (μ*eta)
/-- Neutral gap bound. -/ def neutralGap (Δ : ℝ) := g Δ * eta / (K * (K + eta))
/-- A lower bound for all states perpendicular to the three products. -/
def ExcitationBound (n : ℕ) (Δ h c : ℝ) : Prop :=
  ∀ ψ ∈ (crystals n)ᗮ, (line n Δ h + c) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ
end Gap
open Gap

namespace Fold
/-- The absolute minimum energy, defined on the whole Hilbert space. -/
def ground (n : ℕ) (Δ h : ℝ) := sSup {E | Lower (ham n Δ h) E}
/-- Ground energy per site relative to the crystal line. -/ def offsetDensity (n : ℕ) (Δ μ : ℝ) :=
  (ground n Δ (hs Δ - μ) - line n Δ (hs Δ - μ)) / vol n
/-- Nonnegative offsets at which the two energy densities agree in the limit. -/
def agreement (Δ : ℝ) := {μ : ℝ | 0 ≤ μ ∧ Tendsto (fun n => offsetDensity n Δ μ) atTop (𝓝 0)}
/-- Thermodynamic plateau width. -/ def width (Δ : ℝ) := sSup (agreement Δ)
/-- Endpoint of the finite interval of exact agreement. -/ def finiteWidth (n : ℕ) (Δ : ℝ) :=
  sSup {μ : ℝ | 0 ≤ μ ∧ ground n Δ (hs Δ - μ) = line n Δ (hs Δ - μ)}
/-- The sharp lower bound relative to the crystal energy, on its orthogonal complement. -/
def separation (n : ℕ) (Δ h : ℝ) := sSup {c | ExcitationBound n Δ h c}
/-- A nonzero perpendicular eigenstate at energy c above the crystal line. -/
def Witness (n : ℕ) (Δ h c : ℝ) : Prop :=
  ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ ψ ∈ (crystals n)ᗮ ∧
    ψ ∈ Level (ham n Δ h) (line n Δ h + c)
/-- First take the volume limit with the couplings and the applied field fixed. -/
def energy (Δ h : ℝ) := limUnder atTop (fun n => ground n Δ h / vol n)
/-- Magnetization from the energy density. -/ def response (Δ h : ℝ) := -2 * deriv (energy Δ) h
end Fold
open Fold

namespace LocalGap
/-- Gap inequality for local variations about one product after removing its mean. -/
def LocalBound (n : ℕ) (Δ h c : ℝ) : Prop :=
  ∀ (a : Color) (t : Finset (Site n)) (A : Op (Site n)), t.card ≤ filled n / 2 →
    (∀ e ∉ t, Commute A (ann e)) →
    c * (‖A (omega n a)‖^2 - ‖inner ℂ (omega n a) (A (omega n a))‖^2) ≤
      (inner ℂ (A (omega n a)) ((ham n Δ h * A - A * ham n Δ h) (omega n a))).re
end LocalGap

/-- Exact ground energy, space, dimension and magnetization. -/ def ExactGround (n : ℕ) (Δ h : ℝ) : Prop :=
  ground n Δ h = line n Δ h ∧ Level (ham n Δ h) (ground n Δ h) = crystals n ∧
  Module.finrank ℂ (Level (ham n Δ h) (ground n Δ h)) = 3 ∧
  ∀ ψ ∈ Level (ham n Δ h) (ground n Δ h), magnetization n ψ = ((7:ℂ)/9) • ψ

/-- The first excitation energy is attained and has the stated positive lower bound. -/
def Gapped (n : ℕ) (Δ h c : ℝ) : Prop :=
  ExactGround n Δ h ∧ 0 < c ∧ c ≤ separation n Δ h ∧
  ExcitationBound n Δ h (separation n Δ h) ∧ Witness n Δ h (separation n Δ h)

/-- Geometry, the spin algebra, and attainment of the variational minimum. -/
def ModelFaithfulness : Prop :=
  (∀ L, (3 ∣ L ∧ 9 ≤ L) ↔ ∃ n, side n = L) ∧ ∀ n : ℕ,
  Fintype.card (Site n) = vol n ∧ vol n = 9 * filled n ∧
  Module.finrank ℂ (Wave (Site n)) = 2 ^ vol n ∧
  (∀ (v : Vertex n) i, tri v i ≠ tri v (i + 1)) ∧
  Function.Injective (fun p : Vertex n × Fin 3 => s(tri p.1 p.2, tri p.1 (p.2+1))) ∧
  (∀ e : Site n, (univ.filter fun p : Vertex n × Fin 3 =>
    tri p.1 p.2 = e ∨ tri p.1 (p.2+1) = e).card = 4) ∧
  (∀ e : Site n, (sx e).IsSymmetric ∧ (sy e).IsSymmetric ∧ (sz e).IsSymmetric ∧
    (∀ A ∈ ({sx e,sy e,sz e} : Set (Op (Site n))), A * A = (4:ℂ)⁻¹ • (1 : Op (Site n))) ∧
    sx e * sy e - sy e * sx e = Complex.I • sz e ∧
    sy e * sz e - sz e * sy e = Complex.I • sx e ∧
    sz e * sx e - sx e * sz e = Complex.I • sy e) ∧
  (∀ e f : Site n, e ≠ f → ∀ A ∈ ({sx e,sy e,sz e} : Set (Op (Site n))),
    ∀ B ∈ ({sx f,sy f,sz f} : Set (Op (Site n))), Commute A B) ∧
  ∀ Δ h, (ham n Δ h).IsSymmetric ∧ Lower (ham n Δ h) (ground n Δ h) ∧
    ∃ ψ : Wave (Site n), ‖ψ‖ = 1 ∧ ψ ∈ Level (ham n Δ h) (ground n Δ h)

/-- Product states, signed overlaps, independence and symmetric orthogonalization. -/
def CrystalStructure : Prop :=
  (∀ a b : Color, a ≠ b → Tendsto (fun n => ‖inner ℂ (omega n a) (omega n b)‖) atTop (𝓝 0)) ∧
  ∀ n, LinearIndependent ℂ (omega n) ∧ Module.finrank ℂ (crystals n) = 3 ∧
  (∀ a, ‖omega n a‖ = 1 ∧ number _ (omega n a) = (filled n:ℂ) • omega n a ∧
    magnetization n (omega n a) = ((7:ℂ)/9) • omega n a ∧
    (∀ Δ h, omega n a ∈ Level (ham n Δ h) (line n Δ h)) ∧
    (∀ e, rayleigh (occ e) (omega n a) = if touches a e then 1/6 else 0) ∧
    ∀ x s, omega n (a+color x) (Basis.move x s) = omega n a s) ∧
  (∃ m : ℕ, 1 ≤ m ∧ m ≤ 3^filled n ∧ ∀ a b : Color, a ≠ b →
    inner ℂ (omega n a) (omega n b) = (m:ℂ) * (-1)^filled n / 6^filled n ∧
    0 < ‖inner ℂ (omega n a) (omega n b)‖ ∧ ‖inner ℂ (omega n a) (omega n b)‖ ≤ (1/2:ℝ)^filled n) ∧
  ∃ B : Color → Wave (Site n), Orthonormal ℂ B ∧ LinearIndependent ℂ B ∧
    Submodule.span ℂ (Set.range B) = crystals n ∧ ∀ a, ‖B a - omega n a‖ ≤ 2*(1/2:ℝ)^filled n ∧
    number _ (B a) = (filled n:ℂ) • B a ∧ magnetization n (B a) = ((7:ℂ)/9) • B a ∧
    (∀ Δ h, B a ∈ Level (ham n Δ h) (line n Δ h)) ∧
    (∀ x s, B (a+color x) (Basis.move x s) = B a s) ∧
    ∀ A : Op (Site n), (∀ u, ‖A u‖ ≤ ‖u‖) →
      ‖inner ℂ (B a) (A (B a)) - inner ℂ (omega n a) (A (omega n a))‖ ≤ 4*(1/2:ℝ)^filled n

/-- Saturation threshold, polarized gap and exact removal energies. -/ def SaturationField : Prop :=
  ∀ (n : ℕ) (Δ h : ℝ), -(1/2) < Δ → 0 < hs Δ ∧
  (ground n Δ h = polarized n Δ h ↔ hs Δ ≤ h) ∧
  (hs Δ < h → Level (ham n Δ h) (ground n Δ h) = Submodule.span ℂ {vacuum (Site n)} ∧
    (∀ ψ : Wave (Site n), inner ℂ (vacuum _) ψ = 0 →
      (polarized n Δ h + (h - hs Δ)) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ) ∧
    ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ inner ℂ (vacuum _) ψ = 0 ∧
      ψ ∈ Level (ham n Δ h) (polarized n Δ h + (h - hs Δ))) ∧
  ∀ k ≤ filled n, (∀ ψ : Wave (Site n), number _ ψ = (k:ℂ) • ψ →
    (polarized n Δ h - (hs Δ - h) * k) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ) ∧
    ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ number _ ψ = (k:ℂ) • ψ ∧
      ψ ∈ Level (ham n Δ h) (polarized n Δ h - (hs Δ - h) * k)

/-- All volumes, including L = 9. The excitation bound has no number restriction. -/
def UniformPlateau : Prop :=
  0 < K ∧ 0 < eta ∧ ∀ Δ : ℝ, -(1/2) < Δ → 0 < g Δ / K ∧ ∀ (n : ℕ) (h : ℝ),
    (0 < hs Δ - h → hs Δ - h < g Δ / K → Gapped n Δ h (gamma Δ (hs Δ - h))) ∧
    (0 < hs Δ - h → hs Δ - h ≤ min (neutralGap Δ) (g Δ / (2*K)) →
      separation n Δ h = hs Δ - h) ∧
    ∀ (k : ℕ) (ψ : Wave (Site n)), filled n < k → number _ ψ = (k:ℂ) • ψ →
      (line n Δ h + (finiteWidth n Δ - (hs Δ - h)) * ((k:ℝ) - filled n)) * ‖ψ‖^2 ≤
        rayleigh (ham n Δ h) ψ

/-- The isotropic specialization in units of the exchange. -/ def HeisenbergPlateau : Prop :=
  hs 1 = 3 ∧ 0 < 1/(2*K) ∧ ∀ h : ℝ, 3-1/(2*K) < h → h < 3 →
  (∀ n, Gapped n 1 h (K⁻¹ * min (1/2 - (3-h)*K) ((3-h)*eta))) ∧
    response 1 h = 7/9 ∧ HasDerivAt (response 1) 0 h

/-- A field-independent neutral minimum realized by a common eigenvector. -/
def NeutralSpectrum : Prop :=
  ∀ (n : ℕ) (Δ : ℝ), -(1/2) < Δ → 0 < neutralGap Δ ∧
  ∃ z : ℝ, neutralGap Δ ≤ z ∧ z ≤ 1/2 ∧
    (∀ h : ℝ, ∀ ψ ∈ (crystals n)ᗮ, number _ ψ = (filled n:ℂ) • ψ →
      (line n Δ h + z) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ) ∧
    (∃ ψ : Wave (Site n), ψ ≠ 0 ∧ ψ ∈ (crystals n)ᗮ ∧ number _ ψ = (filled n:ℂ) • ψ ∧
      ∀ h : ℝ, ψ ∈ Level (ham n Δ h) (line n Δ h + z)) ∧
    ∀ h : ℝ, 0 < hs Δ - h → hs Δ - h ≤ finiteWidth n Δ / 2 →
      separation n Δ h = min (hs Δ - h) z

/-- Closed agreement interval, finite-size control and a level crossing. -/ def PlateauWidth : Prop :=
  ∀ Δ : ℝ, -(1/2) < Δ → g Δ / K ≤ width Δ ∧ width Δ ≤ 2-Real.sqrt 2 ∧
  agreement Δ = Set.Icc 0 (width Δ) ∧ Tendsto (fun n => finiteWidth n Δ) atTop (𝓝 (width Δ)) ∧
  ∀ n, g Δ / K ≤ finiteWidth n Δ ∧ finiteWidth n Δ ≤ 2-Real.sqrt 2 ∧
    width Δ / (1 + K^4*(1+|Δ|)/g Δ * ((Nat.clog 2 (side n):ℝ)^3 / side n)) ≤ finiteWidth n Δ ∧
    (∀ μ : ℝ, 0 ≤ μ → (ground n Δ (hs Δ-μ) = line n Δ (hs Δ-μ) ↔ μ ≤ finiteWidth n Δ)) ∧
    separation n Δ (hs Δ - finiteWidth n Δ) = 0 ∧
    ∃ (k : ℕ) (ψ : Wave (Site n)), filled n < k ∧ ψ ≠ 0 ∧ number _ ψ = (k:ℂ) • ψ ∧
      ψ ∈ Level (ham n Δ (hs Δ - finiteWidth n Δ)) (line n Δ (hs Δ - finiteWidth n Δ))

/-- Asymptotic lower bound at a fixed interior field. -/
def interiorGap (Δ h : ℝ) := min (hs Δ - h) (min (width Δ - (hs Δ - h)) (neutralGap Δ))

/-- The volume threshold can be taken uniformly on every compact interior interval. -/
def FullInterior : Prop :=
  ∀ Δ : ℝ, -(1/2) < Δ →
  (∀ n h, 0 < hs Δ - h → hs Δ - h < finiteWidth n Δ →
    Gapped n Δ h (min (hs Δ-h) (min (finiteWidth n Δ-(hs Δ-h)) (neutralGap Δ)))) ∧
  (∀ h, 0 < hs Δ - h → hs Δ - h < width Δ →
    (∀ᶠ n in atTop, ExactGround n Δ h) ∧ 0 < interiorGap Δ h ∧
      interiorGap Δ h ≤ liminf (fun n => separation n Δ h) atTop) ∧
  ∀ a b : ℝ, 0 < a → a ≤ b → b < width Δ →
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ h : ℝ, a ≤ hs Δ - h → hs Δ - h ≤ b → Gapped n Δ h c

/-- Response after the thermodynamic limit and convergence for every ground-state choice. -/
def ZeroSusceptibility : Prop :=
  ∀ Δ h : ℝ, -(1/2) < Δ →
  Tendsto (fun n => ground n Δ h / vol n) atTop (𝓝 (energy Δ h)) ∧
  (hs Δ ≤ h → energy Δ h = (Δ-h)/2) ∧
  (0 ≤ hs Δ-h → hs Δ-h ≤ width Δ → energy Δ h = (Δ-h)/2 - (hs Δ-h)/9) ∧
  (width Δ < hs Δ-h → energy Δ h < (Δ-h)/2 - (hs Δ-h)/9) ∧
  (0 < hs Δ-h → hs Δ-h < width Δ →
    HasDerivAt (energy Δ) (-(7/18)) h ∧ response Δ h = 7/9 ∧ HasDerivAt (response Δ) 0 h ∧
    ∀ ψ : (n : ℕ) → Wave (Site n), (∀ n, ‖ψ n‖ = 1 ∧ ψ n ∈ Level (ham n Δ h) (ground n Δ h)) →
      Tendsto (fun n => rayleigh (magnetization n) (ψ n)) atTop (𝓝 (7/9)))

/-- Local variations in a single colour and a common mixture for all local measurements. -/
def LocalPhases : Prop :=
  (∀ Δ h c : ℝ, -(1/2) < Δ → 0 < hs Δ-h → hs Δ-h < width Δ → c < interiorGap Δ h →
    ∀ᶠ n in atTop, LocalGap.LocalBound n Δ h c) ∧
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ ψ ∈ crystals n, ‖ψ‖ = 1 →
    ∃ p : Color → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
    ∀ (t : Finset (Site n)) (A : Op (Site n)), t.card ≤ filled n / 2 →
      (∀ e ∉ t, Commute A (ann e)) → (∀ u, ‖A u‖ ≤ ‖u‖) →
      ‖inner ℂ ψ (A ψ) - ∑ a, (p a:ℂ) * inner ℂ (omega n a) (A (omega n a))‖ ≤ ε n

end Kagome
