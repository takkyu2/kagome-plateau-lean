module

public import Kagome.Thermodynamics
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# From the bulk width to finite excitation energies

A diagonal measurement at a cut and a permutation of sites preserve the
total particle number exactly. The measured copy estimate controls even
one added particle. Identify the attained crossings, take the volume
limit, and derive both the spectral and differential statements.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Fold

open Gap

/-! A projective measurement in the occupation basis, with the
outcomes retained. Coherence here means that all nonzero terms which
interfere in an incidence amplitude give the same outcome. -/

variable {X I : Type} [Fintype X] [Fintype I] {n : ℕ}

def branch (f : Finset X → I) (i : I) := select (X := X) (fun s => f s = i)

omit [Fintype X] [Fintype I] in
theorem branch_apply (f : Finset X → I) (i : I) (ψ : Wave X) (s : Finset X) :
    branch f i ψ s = if f s = i then ψ s else 0 := rfl

omit [Fintype X] [Fintype I] in
theorem branch_ne {f : Finset X → I} {i : I} {ψ : Wave X} {s : Finset X}
    (h : branch f i ψ s ≠ 0) : f s = i ∧ ψ s ≠ 0 := by
  by_cases hi : f s = i
  · exact ⟨hi,by simpa [branch_apply,hi] using h⟩
  simp [branch_apply,hi] at h

theorem branch_mass (f : Finset X → I) (ψ : Wave X) :
    ∑ i, ‖branch f i ψ‖^2 = ‖ψ‖^2 := by
  simp only [wave_mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (f s)]
  · simp [branch_apply]
  · intro i _ hi
    simp [branch_apply,hi.symm]
  · simp

theorem branch_weight (f : Finset X → I) (ψ : Wave X) (E : Event X) :
    ∑ i, weight (branch f i ψ) E = weight ψ E := by
  simp only [← select_mass]
  have he (i) : select E (branch f i ψ) = branch f i (select E ψ) := by
    apply PiLp.ext
    intro s
    by_cases h : E s <;> simp [select_apply,branch_apply,h]
  simp_rw [he,branch_mass]

variable {v : Vertex n} {f : Finset (Site n) → I} {ψ : Wave (Site n)}

def Coherent (v : Vertex n) (f : Finset (Site n) → I) (ψ : Wave (Site n)) :=
  ∀ s i j, ann (tri v i) ψ s ≠ 0 → ann (tri v j) ψ s ≠ 0 →
    f (insert (tri v i) s) = f (insert (tri v j) s)

omit [Fintype I] in
theorem ann_branch (v : Vertex n) (f : Finset (Site n) → I)
    (z : I) (ψ : Wave (Site n)) (s : Finset (Site n)) (i : Fin 3) :
    ann (tri v i) (branch f z ψ) s =
      if f (insert (tri v i) s) = z then ann (tri v i) ψ s else 0 := by
  by_cases h : tri v i ∈ s <;> simp [ann_apply,branch_apply,h]

omit [Fintype I] in
theorem Coherent.select_outcome (h : Coherent v f ψ) (s : Finset (Site n)) :
    ∃ t, ∀ z, incidence v (branch f z ψ) s = if t = z then incidence v ψ s else 0 := by
  have ht : ∃ t, ∀ i, ann (tri v i) ψ s ≠ 0 → f (insert (tri v i) s) = t := by
    by_cases hn : ∃ i, ann (tri v i) ψ s ≠ 0
    · obtain ⟨i,hi⟩ := hn
      exact ⟨_,fun j hj => h s j i hj hi⟩
    exact ⟨f s,fun i hi => (hn ⟨i,hi⟩).elim⟩
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,fun z => ?_⟩
  have hh (i : Fin 3) : ann (tri v i) (branch f z ψ) s =
      if t = z then ann (tri v i) ψ s else 0 := by
    rw [ann_branch]
    by_cases hn : ann (tri v i) ψ s = 0
    · simp [hn]
    simp [ht i hn]
  simp only [incidence,LinearMap.sum_apply,wave_sum,hh]
  by_cases he : t = z <;> simp [he]

theorem Coherent.mass (h : Coherent v f ψ) :
    ∑ z, ‖incidence v (branch f z ψ)‖^2 = ‖incidence v ψ‖^2 := by
  simp only [wave_mass]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  obtain ⟨t,ht⟩ := h.select_outcome s
  rw [sum_eq_single t]
  · simp [ht]
  · intro z _ hz
    simp [ht,hz.symm]
  · simp

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The number and the diagonal interaction are preserved by the
measurement. For the incidence energy, a violation of coherence is
paid for at the level of squared norms. -/

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {n : ℕ}

theorem branch_number (f : Finset X → I) (ψ : Wave X) :
    ∑ z, rayleigh (number _) (branch f z ψ) = rayleigh (number _) ψ := by
  simp only [number_count,ann_mass]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => branch_weight _ _ _

theorem together_weight (e g : X) (ψ : Wave X) :
    rayleigh (together e g) ψ = weight ψ (fun s => e ∈ s ∧ g ∈ s) := by
  have hh : together e g = select (fun s => e ∈ s ∧ g ∈ s) := by
    ext u s
    by_cases he : e ∈ s <;> by_cases hg : g ∈ s <;> simp [together_apply,select_apply,he,hg]
  rw [hh,ray_select]

variable {v : Vertex n} {f : Finset (Site n) → I} {ψ : Wave (Site n)}

theorem Coherent.term_eq (h : Coherent v f ψ) (Δ : ℝ) :
    ∑ z, term Δ v (branch f z ψ) = term Δ v ψ := by
  simp only [term,Wv,localW,ray_add,together_weight,sum_add_distrib,← mul_sum,h.mass,branch_weight]

theorem cost_after (v : Vertex n) (f : Finset (Site n) → I) (ψ : Wave (Site n))
    (D : Event (Site n)) (h : Coherent v f (ψ - select D ψ)) :
    ∑ z, ‖incidence v (branch f z ψ)‖^2 ≤ 4*‖incidence v ψ‖^2 + 54*weight ψ D := by
  let u := select D ψ
  have h₁ : ‖incidence v (ψ - u)‖^2 ≤ 2*(‖incidence v ψ‖^2 + 9 * ‖u‖^2) := by
    rw [map_sub,sub_eq_add_neg]
    have ht := add_sq (incidence v ψ) (-incidence v u)
    rw [norm_neg] at ht
    linarith only [ht,incidence_le v u]
  have h₂ (z) : ‖incidence v (branch f z ψ)‖^2 ≤
      2*(‖incidence v (branch f z (ψ-u))‖^2 + 9*‖branch f z u‖^2) := by
    have ht := add_sq (incidence v (branch f z (ψ-u))) (incidence v (branch f z u))
    rw [← map_add,← map_add,sub_add_cancel] at ht
    linarith only [ht,incidence_le v (branch f z u)]
  have ht := sum_le_sum (s := univ) fun z _ => h₂ z
  rw [← mul_sum,sum_add_distrib,← mul_sum,h.mass,branch_mass] at ht
  have he : ‖u‖^2 = weight ψ D := select_mass _ _
  linarith only [he,h₁,ht]

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! A regular neighbourhood determines one and the same colour
for every relevant mark. The probability of failure is estimated
relative to the incidence energy even for a single added particle. -/

variable {n r k : ℕ} {x y b : Face n} {a d : Color} {s t : Finset (Site n)}
    {ψ : Wave (Site n)} {v : Vertex n}

def Trouble (x : Face n) (r : ℕ) (s : Finset (Site n)) :=
  Bad x (2*r+4) s ∨ ∃ y ∈ box x (r+4), Confused y r s

structure Regular (x : Face n) (r : ℕ) (s : Finset (Site n)) (a : Color) : Prop where
  good : Good s a x (2*r+4)
  unique : ∀ y, rho x y ≤ r+4 → ∀ d, Good s d y r → d = a

theorem regular_of_good (h : ¬Trouble x r s) : ∃ a, Regular x r s a := by
  obtain ⟨a,ha⟩ := Classical.not_forall_not.mp (show ¬ Bad x (2*r+4) s from fun hn => h (.inl hn))
  refine ⟨a,ha,?_⟩
  intro y hy d hd
  by_contra hn
  exact h (.inr ⟨y,box_mem.mpr hy,d,a,hn,hd,ha.move (by omega)⟩)

structure TestsFit (n r : ℕ) : Prop where
  space : r+4 ≤ side n / 2
  count : ∃ j, 16*j+3 ≤ r ∧ (side n:ℝ)^2 * alpha^j ≤ 1

theorem high_budget (hl : Large n) (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) :
    ‖ψ‖^2 ≤ K*rayleigh (F n) ψ ∧ defect ψ ≤ 2^72 * (K*rayleigh (F n) ψ) := by
  have he := deficit_large hl ψ
  rw [deficit,number_ray hn,← sub_mul] at he
  have hg := le_mul_of_one_le_left (sq_nonneg ‖ψ‖) (one_excess hk)
  have hh := mul_nonneg eta_pos.le (defect_pos ψ)
  unfold eta at he hh
  constructor <;> linarith only [hg,hh,he,sq_nonneg ‖ψ‖]

theorem joint_budget (hl : Large n) (hr : TestsFit n r)
    (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) :
    defect ψ + jumps ψ + (∑ x, weight ψ (Confused x r)) ≤ 2^80 * K * rayleigh (F n) ψ := by
  obtain ⟨hw,hd⟩ := high_budget hl hn hk
  obtain ⟨j,hj,hj'⟩ := hr.count
  have ht := confused_total (by have := hr.space;omega : 16*j ≤ side n / 2) hj hj' ψ
  have hf := F_nonneg ψ
  linarith only [hw,hd,hf,le_mul_of_one_le_left hf K_one,sum_jumps ψ,ht]

theorem trouble_total (hl : Large n) (hr : TestsFit n r)
    (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) :
    ∑ x, weight ψ (Trouble x r) ≤ (4*(r:ℝ)+9)^2 * (2^80 * K * rayleigh (F n) ψ) := by
  have hu (x : Face n) : weight ψ (Trouble x r) ≤ weight ψ (Bad x (2*r+4)) +
      ∑ y ∈ box x (r+4), weight ψ (Confused y r) :=
    (weight_or ψ _ _).trans (add_le_add le_rfl (weight_cover ψ fun _ h => h))
  refine (sum_le_sum fun x _ => hu x).trans ?_
  rw [sum_add_distrib]
  have hh := sum_box_le (r+4) (f := fun y => weight ψ (Confused y r)) (fun _ => weight_pos _ _)
  have hz : (2*(((r+4:ℕ):ℝ))+1)^2 ≤ (4*(r:ℝ)+9)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  refine (add_le_add (sum_bad _ _) (hh.trans
    (mul_le_mul_of_nonneg_right hz (sum_nonneg fun _ _ => weight_pos _ _)))).trans ?_
  rw [show 2*(((2*r+4:ℕ):ℝ))+1 = 4*(r:ℝ)+9 by push_cast;ring,← mul_add]
  exact mul_le_mul_of_nonneg_left (joint_budget hl hr hn hk) (sq_nonneg _)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Mark a face along the seam precisely when the entire test
window passes for its own colour. A remote subwindow, disjoint from
the incident triangle, fixes the colour under every one-edge move. -/

variable {n r k : ℕ} {x y b : Face n} {a d : Color} {s t : Finset (Site n)}
    {ψ : Wave (Site n)} {v : Vertex n}

def marks (b : Face n) (r : ℕ) (s : Finset (Site n)) : Finset (Face n) :=
  univ.filter fun x => Band b x 1 ∧ Good s (color x) x r

theorem marks_mem : y ∈ marks b r s ↔ Band b y 1 ∧ Good s (color y) y r := by simp [marks]

theorem blind_good {e : Site n} (h : r+1 < rho y e.1) :
    Good (insert e s) a y r ↔ Good s a y r := by
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro hz
  have hh : 1 < rho z e.1 := by
    have := rho_tri y z e.1
    omega
  exact blind_pass a hh s

theorem mark_far (b : Face n) (s : Finset (Site n)) (i : Fin 3)
    (h : r+2 < rho v.1 y) : y ∈ marks b r (insert (tri v i) s) ↔ y ∈ marks b r s := by
  rw [marks_mem,marks_mem]
  have he : r+1 < rho y (tri v i).1 := by
    have hh := rho_tri v.1 (tri v i).1 y
    rw [rho_symm (tri v i).1] at hh
    have := rho_cell v i
    omega
  rw [blind_good he]

theorem mark_near (h : Regular x r s a) (hy : rho x y ≤ r+4) :
    y ∈ marks b r s ↔ Band b y 1 ∧ color y = a := by
  rw [marks_mem]
  exact and_congr_right fun _ => ⟨h.unique y hy _,fun he => he.symm ▸ h.good.move (by omega)⟩

theorem marks_deep (h : ¬ Band b v.1 (r+4)) (ψ : Wave (Site n)) :
    Coherent v (marks b r) ψ := by
  intro s i j _ _
  ext y
  by_cases hb : Band b y 1
  · have ht : r+2 < rho v.1 y := by
      by_contra! hn
      obtain ⟨z,hz,hs⟩ := hb
      exact h ⟨z,box_mem.mpr ((near hn (box_mem.mp hz)).trans (by omega)),hs⟩
    rw [mark_far _ _ _ ht,mark_far _ _ _ ht]
  simp only [marks_mem,hb,false_and]

theorem agree_across (h : TestsFit n r) {i j : Fin 3}
    (hi : Regular v.1 r (insert (tri v i) s) a)
    (hj : Regular v.1 r (insert (tri v j) s) d) : d = a := by
  let z := axial v.1 (r+4)
  have he : rho v.1 z = r+4 := rho_axial _ h.space
  have hd (k : Fin 3) : r+1 < rho z (tri v k).1 := by
    have hh := rho_tri v.1 (tri v k).1 z
    rw [rho_symm (tri v k).1] at hh
    have := rho_cell v k
    omega
  apply hi.unique z he.le
  rw [blind_good (hd i),← blind_good (hd j)]
  exact hj.good.move (by omega)

theorem marks_regular (h : TestsFit n r) (b : Face n) (v : Vertex n) (ψ : Wave (Site n)) :
    Coherent v (marks b r) (ψ - select (Trouble v.1 r) ψ) := by
  intro s i j hi hj
  have hh (k : Fin 3) (hk : ann (tri v k) (ψ - select (Trouble v.1 r) ψ) s ≠ 0) :
      ∃ a, Regular v.1 r (insert (tri v k) s) a := by
    apply regular_of_good
    intro hn
    simp [ann_apply,select_apply,hn] at hk
  obtain ⟨a,ha⟩ := hh _ hi
  obtain ⟨d,hd⟩ := hh _ hj
  have he := agree_across h ha hd
  ext y
  rcases le_or_gt (rho v.1 y) (r+2) with hy|hy
  · rw [mark_near ha (by omega : rho v.1 y ≤ r+4),mark_near hd (by omega : rho v.1 y ≤ r+4),he]
  rw [mark_far _ _ _ hy,mark_far _ _ _ hy]

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! A triangle that crosses the cut has all its corners tested.
On a regular outcome two sites sharing the marked corner are kept
together. Only the opposite site can incur an additional loss. -/

variable {n r k : ℕ} {x y b : Face n} {a d : Color} {s t : Finset (Site n)}
    {ψ : Wave (Site n)} {v : Vertex n}

theorem weight_support {E D : Event (Site n)} (ψ : Wave (Site n))
    (h : ∀ s, ψ s ≠ 0 → E s → D s) : weight ψ E ≤ weight ψ D := by
  apply sum_le_sum
  intro s _
  by_cases hs : ψ s = 0
  · simp [hs]
  by_cases he : E s
  · simp [he,h _ hs he]
  simp only [he,ite_false]
  split <;> positivity

theorem corner_mark (hi : ¬ Cover.Interior b v) (h : Regular v.1 r s a) (i : Fin 3) :
    (tri v i).1 ∈ marks b r s ↔ color (tri v i).1 = a := by
  rw [mark_near h ((rho_cell v i).trans (by omega))]
  exact and_iff_right (Cover.crosses hi i)

theorem across (hi : ¬ Cover.Interior b v) {p : Finset (Face n)}
    (hm : ∀ s, ψ s ≠ 0 → marks b r s = p) :
    ‖ψ‖^2 ≤ weight ψ (Trouble v.1 r) ∨
    ∃ i, (tri v i).1 ∈ p ∧ (tri v (i+1)).1 ∉ p ∧
      ‖ann (tri v (i+1)) ψ‖^2 ≤ weight ψ (Trouble v.1 r) := by
  by_cases h : ∀ s, ψ s ≠ 0 → Trouble v.1 r s
  · left
    rw [← weight_all]
    exact weight_support ψ fun s hs _ => h s hs
  right
  obtain ⟨s,hs⟩ := not_forall.mp h
  obtain ⟨hs,ht⟩ := not_imp.mp hs
  obtain ⟨a,ha⟩ := regular_of_good ht
  obtain ⟨i,hh⟩ := tri_color v a
  have hp : (tri v i).1 ∈ p := by rw [← hm _ hs]; exact (corner_mark hi ha i).mpr hh
  refine ⟨i,hp,?_,?_⟩
  · rw [← hm _ hs,corner_mark hi ha,tri_next,hh]
    exact (color_succ a).1
  rw [ann_mass]
  apply weight_support
  intro t hψ he
  by_contra hn
  obtain ⟨d,hd⟩ := regular_of_good hn
  rw [← hm t hψ,corner_mark hi hd] at hp
  exact forbidden_pair v i (hp.symm ▸ hd.good.particle he ((rho_cell _ _).trans (by omega)))

namespace Cover

variable {m : ℕ} (c : Cover n m) (b : Face n) (p : Finset (Face n))

theorem incidence_after (V : Vertex m) {u : Wave (Site m)}
    (h : Copies (c.arrange b p) ψ u) (hm : ∀ s, ψ s ≠ 0 → marks b r s = p) :
    ‖incidence V u‖^2 ≤
      4*‖incidence (c.vertex V) ψ‖^2 + 9*weight ψ (Trouble (c.vertex V).1 r) := by
  have ht := weight_pos ψ (Trouble (c.vertex V).1 r)
  have hs := sq_nonneg ‖incidence (c.vertex V) ψ‖
  by_cases hi : Interior b (c.vertex V)
  · have he := c.aligned hi p
    have hh : ‖incidence V u‖^2 = ‖incidence (c.vertex V) ψ‖^2 := by
      have hh := h.triangle he 0
      simpa [term] using hh
    linarith only [hh,ht,hs]
  rcases across hi hm with ha|⟨i,hi,hn,ha⟩
  · have hh := incidence_le V u
    rw [h.norm] at hh
    linarith only [hh,ha,hs]
  linarith only [c.marked_pair b p h V i hi hn,ha,ht]

end Cover

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Copy each branch separately. There are no cross terms between
outcomes in the variational inequality. In particular the argument
does not assume factorization of the state on the cut. -/

variable {n m r : ℕ} {Δ μ : ℝ}

def risk (Δ : ℝ) (r : ℕ) (ψ : Wave (Site n)) (v : Vertex n) :=
  scale Δ * (16 * ‖incidence v ψ‖^2 + 225 * weight ψ (Trouble v.1 r))

def toll (Δ : ℝ) (r : ℕ) (b : Face n) (ψ : Wave (Site n)) :=
  ∑ v, flag (Band b v.1 (r+4)) * risk Δ r ψ v

theorem risk_pos (Δ : ℝ) (r : ℕ) (ψ : Wave (Site n)) (v : Vertex n) : 0 ≤ risk Δ r ψ v :=
  mul_nonneg (scale_pos Δ).le (add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (weight_pos _ _)))

namespace Cover

variable (c : Cover n m) {b : Face n} {ψ : Wave (Site n)}
    {u : Finset (Face n) → Wave (Site m)}

def Family (c : Cover n m) (b : Face n) (r : ℕ) (ψ : Wave (Site n))
    (u : Finset (Face n) → Wave (Site m)) :=
  ∀ p, Copies (c.arrange b p) (branch (marks b r) p ψ) (u p)

theorem pay (hΔ : -(1/2) < Δ) (hr : TestsFit n r) (hu : c.Family b r ψ u) (v : Vertex m) :
    ∑ p, term Δ v (u p) ≤ term Δ (c.vertex v) ψ +
      flag (Band b (c.vertex v).1 (r+4)) * risk Δ r ψ (c.vertex v) := by
  by_cases hb : Band b (c.vertex v).1 (r+4)
  · rw [flag_yes hb,one_mul]
    have he (p : Finset (Face n)) := c.incidence_after b p v (hu p)
      (fun _ hs => (branch_ne hs).1)
    have hh := sum_le_sum (s := univ) (fun p _ => he p)
    rw [sum_add_distrib,← mul_sum,← mul_sum,branch_weight] at hh
    have hg := cost_after (c.vertex v) (marks b r) ψ _ (marks_regular hr b _ ψ)
    refine le_add_of_nonneg_of_le (term_pos hΔ _ _) ?_
    refine (sum_le_sum fun _ _ => term_upper _ _ _).trans ?_
    rw [← mul_sum,risk]
    apply mul_le_mul_of_nonneg_left _ (scale_pos Δ).le
    linarith only [hh,hg]
  have ha : Interior b (c.vertex v) :=
    away fun h => hb (by
      obtain ⟨x,hx,he⟩ := h
      exact ⟨x,box_mem.mpr ((box_mem.mp hx).trans (by omega)),he⟩)
  rw [flag_no hb,zero_mul,add_zero]
  exact le_of_eq ((sum_congr rfl fun p _ => (hu p).triangle (c.aligned ha p) Δ).trans
    ((marks_deep hb ψ).term_eq Δ))

theorem price (hΔ : -(1/2) < Δ) (hr : TestsFit n r) (hu : c.Family b r ψ u) :
    ∑ p, rayleigh (cost m Δ) (u p) ≤
      Fintype.card c.Deck * (rayleigh (cost n Δ) ψ + toll Δ r b ψ) := by
  simp only [cost_sum]
  rw [sum_comm]
  refine (sum_le_sum fun v _ => c.pay hΔ hr hu v).trans_eq ?_
  rw [sum_add_distrib,c.sum_vertices b (fun w => term Δ w ψ),
    c.sum_vertices b (fun w => flag (Band b w.1 (r+4)) * risk Δ r ψ w),mul_add,toll]

theorem compare (hΔ : -(1/2) < Δ) (hr : TestsFit n r) (hu : c.Family b r ψ u) (μ : ℝ) :
    offsetDensity m Δ μ * vol n * ‖ψ‖^2 ≤ excess Δ μ ψ + toll Δ r b ψ := by
  have hx := sum_le_sum (s := univ) (fun p _ => variation Δ μ (u p))
  have h₁ : ∑ p, ‖u p‖^2 = ‖ψ‖^2 := by
    simp_rw [fun p => (hu p).norm,branch_mass]
  have h₂ : ∑ p, rayleigh (number _) (u p) =
      Fintype.card c.Deck * rayleigh (number _) ψ := by
    simp_rw [fun p => (hu p).number,← mul_sum,branch_number]
  simp only [excess,sum_sub_distrib,← mul_sum,h₁,h₂] at hx
  rw [← c.count,← c.number_ratio] at hx
  apply le_of_mul_le_mul_left _ c.count_pos
  rw [excess]
  linarith only [hx,c.price hΔ hr hu]

end Cover

theorem variational_cut (hΔ : -(1/2) < Δ) (hr : TestsFit n r) (b : Face n) (ψ : Wave (Site n)) :
    0 ≤ excess Δ (width Δ) ψ + toll Δ r b ψ := by
  let size (j : ℕ) := n + (n+3)*j
  have ht : Tendsto size atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    change j ≤ n + (n+3)*j
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < n+3)).trans (Nat.le_add_left _ _)
  have he := (((width_agrees hΔ).2.comp ht).mul_const (vol n:ℝ)).mul_const (‖ψ‖^2)
  simp only [zero_mul] at he
  apply le_of_tendsto' he
  intro j
  have c : Cover n (size j) := ⟨j+1,by unfold size side; ring⟩
  choose u hu using fun p => copies_exist (c.arrange b p) (branch (marks b r) p ψ)
  exact c.compare hΔ hr (u := u) (b := b) hu _

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Use the linear transverse size of a strip when averaging
over cuts. This gives three powers of the observation radius, two for
the area of a test and one for the boundary strip. -/

variable {n r k : ℕ} {b x : Face n} {ψ : Wave (Site n)}

def stripe (a : Coord n) (r : ℕ) :=
  (Icc (-(r:ℤ)) (r:ℤ)).image fun j : ℤ => a + (j : Coord n)

theorem stripe_size (a : Coord n) (r : ℕ) : (stripe a r).card ≤ 2*r+1 := by
  unfold stripe
  refine card_image_le.trans_eq ?_
  rw [Int.card_Icc]
  omega

theorem band_stripe (h : Band b x r) : x.1 ∈ stripe b.1 r ∨ x.2 ∈ stripe b.2 r := by
  obtain ⟨y,hy,he⟩ := h
  have hb := (rho_symm y x).trans_le (box_mem.mp hy)
  obtain ⟨hi,hj⟩ := relative_le hb
  rcases he with hx|hx
  · left
    rw [← hx]
    exact mem_image.mpr ⟨(relative y x).1,mem_Icc.mpr (by omega),
      congrArg Prod.fst (offset_relative y x)⟩
  · right
    rw [← hx]
    exact mem_image.mpr ⟨(relative y x).2,mem_Icc.mpr (by omega),
      congrArg Prod.snd (offset_relative y x)⟩

theorem strip_linear (x : Face n) (r : ℕ) :
    ∑ b, flag (Band b x r) ≤ (2*(r:ℝ)+1) * (2*side n) := by
  have he : (univ.filter fun b => Band b x r) ⊆
      (stripe x.1 r ×ˢ univ) ∪ (univ ×ˢ stripe x.2 r) := by
    intro b hb
    simpa only [mem_union,mem_product,mem_univ,and_true,true_and] using
      (band_stripe (mem_filter.mp hb).2.symm)
  have hh := (card_le_card he).trans (card_union_le _ _)
  simp only [card_product,card_univ,Coord,ZMod.card] at hh
  have ht := hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (stripe_size x.1 r))
    (Nat.mul_le_mul_left _ (stripe_size x.2 r)))
  unfold flag
  rw [sum_boole]
  exact_mod_cast (ht.trans_eq (by ring : (2*r+1)*side n + side n*(2*r+1) = (2*r+1)*(2*side n)))

theorem risk_vertex (r : ℕ) (ψ : Wave (Site n)) :
    ∑ v : Vertex n, weight ψ (Trouble v.1 r) = 2 * ∑ x, weight ψ (Trouble x r) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]

theorem risk_sum (hl : Large n) (hr : TestsFit n r) (hn : number _ ψ = (k:ℂ) • ψ)
    (hk : filled n < k) (Δ : ℝ) :
    ∑ v, risk Δ r ψ v ≤
      scale Δ * ((4*(r:ℝ)+9)^2 * (2^90 * K * rayleigh (F n) ψ)) := by
  simp only [risk,← mul_sum,sum_add_distrib,← F_form,risk_vertex]
  apply mul_le_mul_of_nonneg_left _ (scale_pos Δ).le
  have hf := F_nonneg ψ
  have hh : rayleigh (F n) ψ ≤ (4*(r:ℝ)+9)^2 * (K * rayleigh (F n) ψ) := by
    have hu := le_mul_of_one_le_left hf K_one
    refine hu.trans (le_mul_of_one_le_left (hf.trans hu) (one_le_pow₀ ?_))
    linarith only [Nat.cast_nonneg (α := ℝ) r]
  linarith only [trouble_total hl hr hn hk,hh,hf]

theorem toll_sum (hl : Large n) (hr : TestsFit n r) (hn : number _ ψ = (k:ℂ) • ψ)
    (hk : filled n < k) (Δ : ℝ) :
    ∑ b, toll Δ r b ψ ≤
      (2*((r+4:ℕ):ℝ)+1) * (2*side n) *
        (scale Δ * ((4*(r:ℝ)+9)^2 * (2^90 * K * rayleigh (F n) ψ))) := by
  unfold toll
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (risk_sum hl hr hn hk Δ) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (strip_linear _ _) (risk_pos _ _ _ _)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Choose a logarithmic observation radius. The cost per unit
length of boundary grows at most cubically in the logarithm. -/

def bits (n : ℕ) := Nat.clog 2 (side n)
def distance (n : ℕ) := 512*bits n + 4
def rate (n : ℕ) := (bits n:ℝ)^3 / side n
def factor (Δ : ℝ) := K^4 * scale Δ / g Δ

theorem bits_pos (n : ℕ) : 0 < bits n :=
  Nat.clog_pos (by decide) (by unfold side;omega)

theorem bits_low (n : ℕ) : side n ≤ 2^bits n := Nat.le_pow_clog (by decide) _

theorem bits_high (n : ℕ) : 2^bits n ≤ 2 * side n := by
  have ht : 2^(bits n-1) < side n :=
    Nat.pow_pred_clog_lt_self 2 (x := side n) (by unfold side;omega)
  calc
    _ = 2^(bits n-1+1) := by rw [Nat.sub_add_cancel (bits_pos n)]
    _ ≤ _ := by rw [pow_succ]; omega

theorem log_bound {j : ℕ} (h : 32 ≤ j) : 4*(512*j+8) ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

theorem fits_large {n : ℕ} (hl : Large n) : TestsFit n (distance n) := by
  constructor
  · have h : 31 < bits n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by
      unfold Large M at hl;omega)
    have hy := (log_bound h).trans (bits_high n)
    unfold distance
    omega
  refine ⟨32*bits n,by unfold distance;omega,?_⟩
  have ha : alpha^16 ≤ 1/2 := by norm_num [alpha]
  have hh : (side n:ℝ) ≤ (2:ℝ)^(bits n) := by exact_mod_cast bits_low n
  rw [show 32*bits n = 16*(bits n*2) by ring,pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (side_pos n).le hh 2)
    (pow_le_pow_left₀ (pow_nonneg alpha_pos.le _) ha _) (by have := alpha_pos;positivity)
    (by positivity)).trans_eq ?_
  rw [← pow_mul,one_div,inv_pow,mul_inv_cancel₀ (by positivity)]

theorem bits_top : Tendsto bits atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [side_top.eventually (eventually_gt_atTop (2^k))] with n hn
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le

theorem rate_pos (n : ℕ) : 0 < rate n :=
  div_pos (pow_pos (by exact_mod_cast bits_pos n) _) (side_pos n)

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).comp bits_top
  have hh : Tendsto (fun n => (bits n:ℝ)^3 / (2:ℝ)^bits n * 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using he.mul_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => (rate_pos n).le) ?_
  intro n
  have ht : (2:ℝ)^bits n ≤ 2 * side n := by exact_mod_cast bits_high n
  unfold rate
  dsimp only
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (side_pos n) (by positivity)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem factor_pos {Δ : ℝ} (hΔ : -(1/2) < Δ) : 0 < factor Δ :=
  div_pos (mul_pos (pow_pos K_pos _) (scale_pos Δ)) (g_pos hΔ)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Quantitative, one-sided comparison with the true width.
The ratio holds for every higher number sector, down to one additional
particle. -/

variable {n k : ℕ} {Δ : ℝ} {ψ : Wave (Site n)}

theorem K_budget : (2:ℝ)^128 ≤ K := by
  refine (K₀_budget 128 (by decide)).trans ?_
  rw [K,sq]
  exact le_mul_of_one_le_left K₀_pos.le K₀_one

theorem budget_mul : (2:ℝ)^127 * K ≤ K^4 := by
  have h : (2:ℝ)^127 ≤ K := (pow_le_pow_right₀ (by norm_num) (by decide : 127 ≤ 128)).trans K_budget
  exact (mul_le_mul_of_nonneg_right h K_pos.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ K_one (by decide))

theorem toll_cap (hl : Large n) (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) (Δ : ℝ) :
    ∑ b, toll Δ (distance n) b ψ ≤
      side n * scale Δ * (bits n:ℝ)^3 * (K^4*rayleigh (F n) ψ) := by
  have ht := toll_sum hl (fits_large hl) hn hk Δ
  have hb : 1 ≤ (bits n:ℝ) := by exact_mod_cast bits_pos n
  have h₁ : 2*((distance n+4:ℕ):ℝ)+1 ≤ 2^12 * (bits n:ℝ) := by
    unfold distance
    push_cast
    linarith
  have h₂ : 4*(distance n:ℝ)+9 ≤ 2^12 * (bits n:ℝ) := by
    unfold distance
    push_cast
    linarith
  have hf := F_nonneg ψ
  have hp := scale_pos Δ
  have hh := K_pos
  refine ht.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)) hp.le)
    (by positivity) (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right budget_mul hf) (by positivity))
  exact le_of_eq (by ring)

theorem relative_toll (hΔ : -(1/2) < Δ) (hl : Large n)
    (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) :
    ∑ b, toll Δ (distance n) b ψ ≤
      (side n:ℝ)^2 * (factor Δ * rate n * rayleigh (cost n Δ) ψ) := by
  refine (toll_cap hl hn hk Δ).trans ?_
  have hp := factor_pos hΔ
  have ht := rate_pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cost_lb Δ ψ) (by positivity)) (by positivity))
  have hg := g_pos hΔ
  have hs := side_pos n
  unfold factor rate
  apply le_of_eq
  field_simp

theorem width_finite (hΔ : -(1/2) < Δ) (hl : Large n)
    (hn : number _ ψ = (k:ℂ) • ψ) (hk : filled n < k) :
    width Δ * ((k:ℝ)-filled n) * ‖ψ‖^2 ≤
      (1 + factor Δ * rate n) * rayleigh (cost n Δ) ψ := by
  have he := sum_le_sum (s := univ) fun b _ => variational_cut hΔ (fits_large hl) b ψ
  rw [sum_const_zero,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,card_face,
    Nat.cast_pow,excess,number_ray hn] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (side_pos n))
  linarith only [he,relative_toll hΔ hl hn hk]

def lowerSlope (n : ℕ) (Δ : ℝ) := width Δ / (1 + factor Δ * rate n)

theorem slope_pos (n : ℕ) (hΔ : -(1/2) < Δ) : 0 < lowerSlope n Δ :=
  div_pos (width_pos hΔ) (add_pos zero_lt_one (mul_pos (factor_pos hΔ) (rate_pos n)))

theorem slope_limit (Δ : ℝ) :
    Tendsto (fun n => lowerSlope n Δ) atTop (𝓝 (width Δ)) := by
  have ht := (rate_limit.const_mul (factor Δ)).const_add 1
  rw [mul_zero,add_zero] at ht
  have hh := (tendsto_const_nhds (x := width Δ)).div ht one_ne_zero
  rw [div_one] at hh
  exact hh

theorem slope_large (hΔ : -(1/2) < Δ) (hl : Large n) : Addition n Δ (lowerSlope n Δ) := by
  intro k ψ hn hk
  unfold lowerSlope
  have hd := add_pos zero_lt_one (mul_pos (factor_pos hΔ) (rate_pos n))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm (rayleigh _ _)]
  exact width_finite hΔ hl hn hk

theorem slope_small (hΔ : -(1/2) < Δ) (hl : ¬Large n) : lowerSlope n Δ ≤ g Δ / K := by
  have hc : (side n:ℝ) ≤ K := by
    have ht : side n ≤ 2^128 := by unfold Large M at hl;omega
    exact le_trans (by exact_mod_cast ht) K_budget
  have hb : 1 ≤ (bits n:ℝ) := by exact_mod_cast bits_pos n
  have hr : 1 ≤ K * rate n := by
    rw [rate,← mul_div_assoc,le_div_iff₀ (side_pos n),one_mul]
    exact hc.trans (le_mul_of_one_le_right K_pos.le (one_le_pow₀ hb))
  have hu : width Δ ≤ K^2 := by
    have h := (width_bounds hΔ).2
    have ha : (2:ℝ) ≤ K := le_trans (by norm_num) K_budget
    exact le_trans (h.trans ((sub_le_self _ (Real.sqrt_nonneg _)).trans ha))
      (by rw [sq];exact le_mul_of_one_le_right K_pos.le K_one)
  have hs : 1 ≤ scale Δ := le_add_of_nonneg_right (abs_nonneg _)
  have hp := g_pos hΔ
  have hh := K_pos
  unfold lowerSlope
  rw [div_le_div_iff₀ (add_pos zero_lt_one (mul_pos (factor_pos hΔ) (rate_pos n))) K_pos]
  rw [mul_add]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  calc
    _ ≤ K^2 * K := mul_le_mul_of_nonneg_right hu hh.le
    _ ≤ K^2 * K * (scale Δ * (K * rate n)) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hs hr)
    _ = _ := by unfold factor; field_simp

theorem slope_bound (n : ℕ) (hΔ : -(1/2) < Δ) : Addition n Δ (lowerSlope n Δ) := by
  by_cases hl : Large n
  · exact slope_large hΔ hl
  intro k ψ hn hk
  have hh := (zero_le_one.trans (one_excess hk))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (slope_small hΔ hl) hh)
    (sq_nonneg _)).trans (safe_addition n hΔ k ψ hn hk)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The finite endpoint is an actual crossing with a sector of
strictly higher particle number. -/

variable {n k : ℕ} {Δ μ c : ℝ}

theorem threshold_iff (n : ℕ) (hΔ : -(1/2) < Δ) (hp : 0 ≤ μ) :
    ground n Δ (hs Δ - μ) = line n Δ (hs Δ - μ) ↔ Addition n Δ μ := by
  constructor
  · intro hg k ψ hn _
    have he := (attained n Δ (hs Δ - μ)).1 ψ
    rw [hg,sector_field hn,sub_sub_cancel] at he
    linarith only [he]
  · intro ha
    apply ground_eq
    intro ψ
    have hw := sector_form (1 : Op (Site n)) (fun k => Commute.one_right _) ψ
    simp only [ray_one] at hw
    rw [← hw,mul_sum,← sector_form _ (fun k => sector_ham n k Δ (hs Δ - μ))]
    apply sum_le_sum
    intro k _
    rw [sector_field (sector_number k ψ),sub_sub_cancel,le_sub_iff_add_le,add_le_add_iff_left]
    rcases lt_or_ge (filled n) k with hk|hk
    · exact ha _ _ (sector_number k ψ) hk
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (by exact_mod_cast hk)))
        (sq_nonneg _)).trans (cost_nonneg hΔ _)

theorem Addition.ub (ha : Addition n Δ μ) (hΔ : -(1/2) < Δ) (hp : 0 ≤ μ) :
    μ ≤ 2 - Real.sqrt 2 := by
  have hh := Hex.bound n Δ μ
  rw [offsetDensity,(threshold_iff n hΔ hp).mpr ha,sub_self,zero_div] at hh
  linarith

theorem Addition.mono (ha : Addition n Δ μ) (hc : c ≤ μ) : Addition n Δ c := by
  intro k ψ hn hk
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (zero_le_one.trans (one_excess hk))) (sq_nonneg _)).trans (ha k ψ hn hk)

theorem cost_sector (n k : ℕ) (Δ : ℝ) :
    Commute (sector (Site n) k) (cost n Δ) := by
  have he := sector_ham n k Δ (hs Δ)
  rw [ham_expand,sub_self,Complex.ofReal_zero,zero_smul,sub_zero] at he
  have hh := he.sub_right ((Commute.one_right _).smul_right (polarized n Δ (hs Δ) : ℂ))
  rwa [add_sub_cancel_left] at hh

theorem in_range {ψ : Wave (Site n)} (hn : number _ ψ = (k:ℂ) • ψ) (hu : ψ ≠ 0) :
    k < vol n + 1 := by
  have he := number_le ψ
  rw [number_ray hn] at he
  have hh := le_of_mul_le_mul_right he (sq_pos_of_pos (norm_pos_iff.mpr hu))
  exact Nat.lt_succ_of_le (by exact_mod_cast hh)

theorem crossing_exists (n : ℕ) (hΔ : -(1/2) < Δ) :
    ∃ c, Addition n Δ c ∧ ∃ (k : ℕ) (ψ : Wave (Site n)), filled n < k ∧ ψ ≠ 0 ∧
      number _ ψ = (k:ℂ) • ψ ∧ ψ ∈ Level (cost n Δ) (c * ((k:ℝ) - filled n)) := by
  let H := cost n Δ
  have hh := cost_symmetric n Δ
  let e := hh.eigenvectorBasis rfl
  let z := hh.eigenvalues rfl
  have he (i) : H (e i) = (z i : ℂ) • e i := hh.apply_eigenvectorBasis rfl i
  let I := Fin (vol n + 1) × Fin (Module.finrank ℂ (Wave (Site n)))
  let A := univ.filter (fun p : I => filled n < p.1.val ∧ sector _ p.1.val (e p.2) ≠ 0)
  let r (p : I) := z p.2 / ((p.1.val:ℝ) - filled n)
  have hb (c : ℝ) (hc : ∀ p ∈ A, c ≤ r p) : Addition n Δ c := by
    intro k ψ hn hk
    by_cases hu : ψ = 0
    · simp [hu,rayleigh]
    let j : Fin (vol n + 1) := ⟨k,in_range hn hu⟩
    rw [basis_form hh e z he,basis_mass e,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hz : inner ℂ (e i) ψ = 0
    · simp [hz]
    have hi : sector _ k (e i) ≠ 0 := by
      intro h
      have hs : (sector (Site n) k).IsSymmetric := select_symm _
      have ht := hs (e i) ψ
      rw [h,inner_zero_left,sector_eq,Jet.fixed_component hn] at ht
      exact hz ht.symm
    have hx := hc (j,i) (mem_filter.mpr ⟨mem_univ _,hk,hi⟩)
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀
      (sub_pos.mpr (by exact_mod_cast hk : (filled n:ℝ) < k))).mp hx) (sq_nonneg _)
  have ha : A.Nonempty := by
    by_contra hn
    have ht := (hb 3 (fun p hp => (hn ⟨p,hp⟩).elim)).ub hΔ (by norm_num)
    linarith [Real.sqrt_nonneg 2]
  obtain ⟨p,hp,hm⟩ := exists_min_image A r ha
  obtain ⟨hk,hu⟩ := (mem_filter.mp hp).2
  refine ⟨r p,hb _ hm,p.1.val,_,hk,hu,sector_number _ _,?_⟩
  unfold r
  rw [div_mul_cancel₀ _ (sub_pos.mpr (by exact_mod_cast hk : (filled n:ℝ) < p.1.val)).ne',
    Level,Module.End.mem_eigenspace_iff,← swap (cost_sector _ _ _),he p.2,map_smul]

theorem crossing (n : ℕ) (hΔ : -(1/2) < Δ) :
    Addition n Δ (finiteWidth n Δ) ∧
    (∀ c, Addition n Δ c → c ≤ finiteWidth n Δ) ∧
    ∃ (k : ℕ) (ψ : Wave (Site n)), filled n < k ∧ ψ ≠ 0 ∧ number _ ψ = (k:ℂ) • ψ ∧
      ψ ∈ Level (cost n Δ) (finiteWidth n Δ * ((k:ℝ) - filled n)) := by
  obtain ⟨c,hc,k,ψ,hk,hu,hn,he⟩ := crossing_exists n hΔ
  have hm (a : ℝ) (ha : Addition n Δ a) : a ≤ c := by
    have hh := ha k ψ hn hk
    rw [ray_eigen he] at hh
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hh
      (sq_pos_of_pos (norm_pos_iff.mpr hu))) (zero_lt_one.trans_le (one_excess hk))
  have hp := (div_pos (g_pos hΔ) K_pos).le.trans (hm _ (safe_addition n hΔ))
  have hg : IsGreatest {μ : ℝ | 0 ≤ μ ∧ ground n Δ (hs Δ - μ) = line n Δ (hs Δ - μ)} c :=
    ⟨⟨hp,(threshold_iff n hΔ hp).mpr hc⟩,fun a ha => hm a ((threshold_iff n hΔ ha.1).mp ha.2)⟩
  rw [show finiteWidth n Δ = c from hg.csSup_eq]
  exact ⟨hc,hm,k,ψ,hk,hu,hn,he⟩

theorem finite_bounds (n : ℕ) (hΔ : -(1/2) < Δ) :
    g Δ / K ≤ finiteWidth n Δ ∧ lowerSlope n Δ ≤ finiteWidth n Δ ∧
      finiteWidth n Δ ≤ 2 - Real.sqrt 2 := by
  obtain ⟨hw,hm,_⟩ := crossing n hΔ
  have ht := hm _ (slope_bound n hΔ)
  exact ⟨hm _ (safe_addition n hΔ),ht,hw.ub hΔ ((slope_pos n hΔ).le.trans ht)⟩

theorem finite_iff (n : ℕ) (hΔ : -(1/2) < Δ) (hp : 0 ≤ μ) :
    ground n Δ (hs Δ - μ) = line n Δ (hs Δ - μ) ↔ μ ≤ finiteWidth n Δ := by
  rw [threshold_iff n hΔ hp]
  obtain ⟨hw,hm,_⟩ := crossing n hΔ
  exact ⟨hm μ,hw.mono⟩

theorem finite_limit (hΔ : -(1/2) < Δ) :
    Tendsto (fun n => finiteWidth n Δ) atTop (𝓝 (width Δ)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    filter_upwards [(slope_limit Δ).eventually (lt_mem_nhds hc)] with n hn
    exact lt_of_lt_of_le hn (finite_bounds n hΔ).2.1
  · intro c hc
    obtain ⟨e,he,ht⟩ := outside hΔ hc
    filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
    by_contra! h
    have hg := (finite_iff n hΔ ((width_pos hΔ).trans hc).le).mpr h
    have hh : offsetDensity n Δ c < 0 := hn
    rw [offsetDensity,hg,sub_self,zero_div] at hh
    exact lt_irrefl _ hh

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The optimal bound on the orthogonal complement is attained.
It is measured relative to the crystal line. -/

variable {n : ℕ} {Δ h c t : ℝ}

theorem Witness.upper (hw : Witness n Δ h t) (hb : ExcitationBound n Δ h c) : c ≤ t := by
  obtain ⟨ψ,hu,ho,he⟩ := hw
  have hh := hb ψ ho
  rw [ray_eigen he] at hh
  exact le_of_add_le_add_left (le_of_mul_le_mul_right hh (sq_pos_of_pos (norm_pos_iff.mpr hu)))

theorem restricted_min {X : Type} [Fintype X] {H : Op X} (hh : H.IsSymmetric)
    {U : Submodule ℂ (Wave X)} (hc : Commute H (proj U)) {u : Wave X} (hu : u ≠ 0) (ho : u ∈ U) :
    ∃ t : ℝ, (∀ ψ ∈ U, t * ‖ψ‖^2 ≤ rayleigh H ψ) ∧
      ∃ ψ : Wave X, ψ ≠ 0 ∧ ψ ∈ U ∧ ψ ∈ Level H t := by
  let e := hh.eigenvectorBasis rfl
  let z := hh.eigenvalues rfl
  have he (i) : H (e i) = (z i : ℂ) • e i := hh.apply_eigenvectorBasis rfl i
  let A := univ.filter (fun i => proj U (e i) ≠ 0)
  have hmem (ψ : Wave X) (ho : ψ ∈ U) (i) (hi : inner ℂ (e i) ψ ≠ 0) : i ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,fun hp => hi ?_⟩
    rw [← proj_self ho,← proj_symm,hp,inner_zero_left]
  have hA : A.Nonempty := by
    by_contra hd
    have hzero (i) : inner ℂ (e i) u = 0 := by_contra fun hi => hd ⟨i,hmem u ho i hi⟩
    have ht := basis_mass e u
    simp [hzero,hu] at ht
  obtain ⟨i,hi,hm⟩ := exists_min_image A z hA
  refine ⟨z i,?_,_,(mem_filter.mp hi).2,proj_mem U (e i),?_⟩
  · intro ψ ho
    rw [basis_form hh e z he,basis_mass e,mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hz : inner ℂ (e j) ψ = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (hm j (hmem ψ ho j hz)) (sq_nonneg _)
  · rw [Level,Module.End.mem_eigenspace_iff,swap hc,he,map_smul]

theorem min_gap (n : ℕ) (hΔ : -(1/2) < Δ) (h : ℝ) :
    ExcitationBound n Δ h (separation n Δ h) ∧ Witness n Δ h (separation n Δ h) := by
  let H := ham n Δ h
  let U := (crystals n)ᗮ
  have hh := ham_symmetric n Δ h
  have hu : Stable H (crystals n) := by
    intro ψ hp
    rw [show H ψ = (line n Δ h : ℂ) • ψ from
      Module.End.mem_eigenspace_iff.mp (crystal_eigen n Δ h hp)]
    exact (crystals n).smul_mem _ hp
  have hc : Commute H (proj U) := (hu.orth hh).symm_comm hh
  obtain ⟨u,hp,ho,_⟩ := remove_one n hΔ h
  obtain ⟨z,hz,ψ,hψ,hu',he⟩ := restricted_min hh hc hp ho
  let t := z - line n Δ h
  have ht : line n Δ h + t = z := add_sub_cancel _ _
  have hb : ExcitationBound n Δ h t := fun φ hφ => ht.symm ▸ hz φ hφ
  have hw : Witness n Δ h t := ⟨ψ,hψ,hu',ht.symm ▸ he⟩
  have hg : IsGreatest {c | ExcitationBound n Δ h c} t := ⟨hb,fun _ ha => hw.upper ha⟩
  rw [show separation n Δ h = t from hg.csSup_eq]
  exact ⟨hb,hw⟩

theorem separation_le (n : ℕ) (hΔ : -(1/2) < Δ) (h : ℝ) : separation n Δ h ≤ hs Δ - h :=
  Witness.upper (remove_one n hΔ h) (min_gap n hΔ h).1

theorem sharp (n : ℕ) (hΔ : -(1/2) < Δ)
    (hh : 0 < hs Δ - h) (hu : hs Δ - h ≤ min (neutralGap Δ) (g Δ / (2*K))) :
    separation n Δ h = hs Δ - h :=
  le_antisymm (separation_le n hΔ h) ((min_gap n hΔ h).2.upper (near_saturation _ hΔ hh hu))

theorem crossing_witness (n : ℕ) (hΔ : -(1/2) < Δ) :
    ∃ (k : ℕ) (ψ : Wave (Site n)), filled n < k ∧ ψ ≠ 0 ∧ number _ ψ = (k:ℂ) • ψ ∧
      ψ ∈ Level (ham n Δ (hs Δ - finiteWidth n Δ)) (line n Δ (hs Δ - finiteWidth n Δ)) := by
  obtain ⟨_,_,k,ψ,hk,hu,hn,he⟩ := crossing n hΔ
  refine ⟨k,ψ,hk,hu,hn,?_⟩
  rw [Level,Module.End.mem_eigenspace_iff,ham_expand,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,LinearMap.smul_apply,
    hn,Module.End.mem_eigenspace_iff.mp he,smul_smul,line,sub_sub_cancel]
  push_cast
  module

theorem at_crossing (n : ℕ) (hΔ : -(1/2) < Δ) :
    separation n Δ (hs Δ - finiteWidth n Δ) = 0 := by
  obtain ⟨k,ψ,hk,hu,hn,he⟩ := crossing_witness n hΔ
  have hw : Witness n Δ (hs Δ - finiteWidth n Δ) 0 :=
    ⟨ψ,hu,number_orth hn hk.ne,by rwa [add_zero]⟩
  have hh := min_gap n hΔ (hs Δ - finiteWidth n Δ)
  have hp := (slope_pos n hΔ).le.trans (finite_bounds n hΔ).2.1
  apply le_antisymm (hw.upper hh.1) (hh.2.upper _)
  apply (crossing n hΔ).1.excitation hΔ le_rfl _ _ (neutral_pos hΔ).le
  · rwa [sub_sub_cancel]
  · rw [sub_sub_cancel,sub_self]

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Interior of the entire thermodynamic plateau. -/

variable {n : ℕ} {Δ h a b : ℝ}

theorem finite_interior (n : ℕ) (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h)
    (ht : hs Δ - h < finiteWidth n Δ) :
    ground n Δ h = line n Δ h ∧ Level (ham n Δ h) (ground n Δ h) = crystals n ∧
    min (hs Δ - h) (min (finiteWidth n Δ - (hs Δ - h)) (neutralGap Δ)) ≤ separation n Δ h := by
  let c := min (hs Δ - h) (min (finiteWidth n Δ - (hs Δ - h)) (neutralGap Δ))
  have hp : 0 < c := lt_min hm (lt_min (sub_pos.mpr ht) (neutral_pos hΔ))
  have he : ExcitationBound n Δ h c := (crossing n hΔ).1.excitation hΔ hp.le (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hg := ground_eq (he.lower hp)
  exact ⟨hg,hg.symm ▸ he.level hp,(min_gap n hΔ h).2.upper he⟩

theorem interior (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ) :
    (∀ᶠ n in atTop, ground n Δ h = line n Δ h ∧
      Level (ham n Δ h) (ground n Δ h) = crystals n) ∧
    0 < min (hs Δ - h) (min (width Δ - (hs Δ - h)) (neutralGap Δ)) ∧
    min (hs Δ - h) (min (width Δ - (hs Δ - h)) (neutralGap Δ)) ≤
      liminf (fun n => separation n Δ h) atTop := by
  have hev : ∀ᶠ n in atTop, hs Δ - h < finiteWidth n Δ :=
    (finite_limit hΔ).eventually (lt_mem_nhds ht)
  have hlo := lt_min hm (lt_min (sub_pos.mpr ht) (neutral_pos hΔ))
  refine ⟨?_,hlo,?_⟩
  · filter_upwards [hev] with n hn
    exact ⟨(finite_interior n hΔ hm hn).1,(finite_interior n hΔ hm hn).2.1⟩
  have hc := (tendsto_const_nhds (x := hs Δ - h)).min
    (((finite_limit hΔ).sub_const (hs Δ - h)).min (tendsto_const_nhds (x := neutralGap Δ)))
  refine hc.liminf_eq ▸ ?_
  apply liminf_le_liminf _ _ (isCoboundedUnder_ge_of_eventually_le _
    (Eventually.of_forall fun n => separation_le n hΔ h))
  · filter_upwards [hev] with n hn
    exact (finite_interior n hΔ hm hn).2.2
  · exact ⟨0,eventually_map.mpr (hc.eventually (le_mem_nhds hlo))⟩

theorem compact_interval (hΔ : -(1/2) < Δ) (ha : 0 < a) (hb : b < width Δ) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ h : ℝ, a ≤ hs Δ - h → hs Δ - h ≤ b →
      ground n Δ h = line n Δ h ∧ Level (ham n Δ h) (ground n Δ h) = crystals n ∧
      δ ≤ separation n Δ h := by
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  refine ⟨min a (min (d-b) (neutralGap Δ)),lt_min ha (lt_min (sub_pos.mpr hd) (neutral_pos hΔ)),?_⟩
  filter_upwards [(finite_limit hΔ).eventually (lt_mem_nhds hd')] with n hn
  intro h hm ht
  have he : d < finiteWidth n Δ := hn
  obtain ⟨hg,hl,hc⟩ := finite_interior n hΔ (ha.trans_le hm) (ht.trans_lt (hd.trans he))
  exact ⟨hg,hl,(min_le_min hm (min_le_min (sub_le_sub he.le ht) le_rfl)).trans hc⟩

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The zero-temperature susceptibility is evaluated after taking
the energy density limit at fixed anisotropy and fixed field. -/

variable {Δ h : ℝ}

theorem convergence (hΔ : -(1/2) < Δ) (h : ℝ) :
    Tendsto (fun n => ground n Δ h / vol n) atTop (𝓝 (energy Δ h)) := by
  obtain ⟨e,he⟩ := energy_limit hΔ h
  rwa [energy,he.limUnder_eq]

theorem energy_exact (hΔ : -(1/2) < Δ) (hm : 0 ≤ hs Δ - h) (ht : hs Δ - h ≤ width Δ) :
    energy Δ h = (Δ-h)/2 - (hs Δ-h)/9 := by
  have ha : hs Δ - h ∈ agreement Δ := (exact_interval hΔ).symm ▸ (show
    hs Δ - h ∈ Set.Icc 0 (width Δ) from ⟨hm,ht⟩)
  have he := ha.2
  simp only [offsetDensity,sub_sub_cancel,sub_div] at he
  simp only [line_density] at he
  have hg := tendsto_nhds_unique ((convergence hΔ h).sub_const ((Δ-h)/2 - (hs Δ-h)/9)) he
  exact sub_eq_zero.mp hg

theorem open_interior (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ) :
    ∀ᶠ x in 𝓝 h, 0 < hs Δ - x ∧ hs Δ - x < width Δ := by
  have he := (continuous_const.sub continuous_id :
    Continuous (fun x : ℝ => hs Δ - x)).continuousAt (x := h)
  exact (he.eventually (lt_mem_nhds hm)).and (he.eventually (gt_mem_nhds ht))

theorem derivative (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ) :
    HasDerivAt (energy Δ) (-(7/18)) h := by
  have ha := ((hasDerivAt_id' h).const_sub Δ).div_const 2
  have hb := ((hasDerivAt_id' h).const_sub (hs Δ)).div_const 9
  have hc := ha.sub hb
  rw [show -(1:ℝ)/2 - -1/9 = -(7/18) by norm_num] at hc
  apply hc.congr_of_eventuallyEq
  filter_upwards [open_interior hm ht] with x hx
  exact energy_exact hΔ hx.1.le hx.2.le

theorem response_eq (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ) :
    response Δ h = 7/9 := by
  rw [response,(derivative hΔ hm ht).deriv]
  norm_num

theorem susceptibility (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ) :
    HasDerivAt (response Δ) 0 h := by
  apply (hasDerivAt_const h (7/9:ℝ)).congr_of_eventuallyEq
  filter_upwards [open_interior hm ht] with x hx
  exact response_eq hΔ hx.1 hx.2

theorem state_limit (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ)
    (ψ : (n : ℕ) → Wave (Site n))
    (hg : ∀ n, ‖ψ n‖ = 1 ∧ ψ n ∈ Level (ham n Δ h) (ground n Δ h)) :
    Tendsto (fun n => rayleigh (magnetization n) (ψ n)) atTop (𝓝 (7/9)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(interior hΔ hm ht).1] with n hn
  have hu : ψ n ∈ crystals n := hn.2 ▸ (hg n).2
  have he : ψ n ∈ Level (magnetization n) (7/9) := by
    rw [Level,Module.End.mem_eigenspace_iff]
    push_cast
    exact crystal_mag hu
  rw [ray_eigen he,(hg n).1,one_pow,mul_one]

theorem energy_strict (hΔ : -(1/2) < Δ) (ht : width Δ < hs Δ - h) :
    energy Δ h < (Δ-h)/2 - (hs Δ-h)/9 := by
  obtain ⟨e,he,ht'⟩ := outside hΔ ht
  simp only [offsetDensity,sub_sub_cancel,sub_div] at ht'
  simp only [line_density] at ht'
  have hg := tendsto_nhds_unique ((convergence hΔ h).sub_const ((Δ-h)/2 - (hs Δ-h)/9)) ht'
  exact sub_neg.mp (hg.trans_lt he)

theorem energy_above (hΔ : -(1/2) < Δ) (ht : hs Δ ≤ h) :
    energy Δ h = (Δ-h)/2 := by
  have hh (n : ℕ) : ground n Δ h / vol n = (Δ-h)/2 := by
    obtain ⟨hb,u,hu,he⟩ := attained n Δ h
    have hw := hb (vacuum _)
    have hl := (sat_iff n hΔ h).mpr ht u
    rw [ray_eigen (vacuum_eigen _ _ _),vacuum] at hw
    simp at hw
    rw [ray_eigen he,hu,one_pow,mul_one,mul_one] at hl
    rw [le_antisymm hw hl,polarized]
    have hv := vol_pos_R n
    field_simp
  exact tendsto_nhds_unique (convergence hΔ h)
    (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => (hh n).symm)

end Kagome.Fold
