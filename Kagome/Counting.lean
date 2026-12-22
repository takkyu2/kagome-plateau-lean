module

public import Kagome.Patches

/-!
# Small volumes and consistency of the colour tests

For small volumes use the exact maximum-degree kernel and an integral
matrix bound. For large volumes control the weight of ambiguous colour
tests by iterating one-ring bounds.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! Two quadratic estimates suffice for the field and the neutral
sector. On the smaller tori the defect weight can simply be the mass
in the sectors strictly below close packing. -/

open Jet

variable {n : ℕ} {ψ : Wave (Site n)}

def M : ℕ := 2^120
def Large (n : ℕ) := 10*M < side n

def deficit (n : ℕ) (ψ : Wave (Site n)) (d : ℝ) : Prop :=
  rayleigh (number (Site n)) ψ - filled n * ‖ψ‖^2 + eta*d ≤ K * rayleigh (F n) ψ

def Estimates (n : ℕ) : Prop :=
  ∀ ψ ∈ (crystals n)ᗮ, ∃ d : ℝ, 0 ≤ d ∧ deficit n ψ d ∧
    ‖ψ‖^2 ≤ K * (rayleigh (F n) ψ + d)

def low (n : ℕ) : Event (Site n) := fun s => s.card < filled n
def high (n : ℕ) : Event (Site n) := fun s => filled n < s.card
def top (n : ℕ) : Event (Site n) := fun s => filled n ≤ s.card

theorem F_nonneg (ψ : Wave (Site n)) : 0 ≤ rayleigh (F n) ψ :=
  (FW_bounds ψ).1.trans (FW_bounds ψ).2

theorem F_zero {ψ : Wave (Site n)} (h : F n ψ = 0) : ∀ v, incidence v ψ = 0 := by
  apply F_zero_iff.mp
  simp [rayleigh,h]

theorem high_vanish (h : F n ψ = 0) {s : Finset (Site n)} (hs : high n s) : ψ s = 0 := by
  have hh := (component_high (F_zero h) (le_of_lt hs)).2 hs
  have ht := congrArg (fun φ : Wave (Site n) => φ s) hh
  simpa [component_apply] using ht

theorem top_kernel (h : F n ψ = 0) : select (top n) ψ ∈ crystals n := by
  have he : select (top n) ψ = component (filled n) ψ := by
    apply PiLp.ext
    intro s
    rw [select_apply,top,component_apply]
    rcases lt_trichotomy s.card (filled n) with hs|hs|hs
    · simp [hs.not_ge,hs.ne]
    · simp [hs]
    · simp [high_vanish h (s := s) hs]
  rw [he]
  exact (component_high (F_zero h) le_rfl).1

theorem top_orth (h : ψ ∈ (crystals n)ᗮ) : select (top n) ψ ∈ (crystals n)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  rw [← select_symm]
  have he : select (top n) φ = φ := by
    nth_rw 2 [← fixed_component (crystal_number hφ)]
    apply PiLp.ext
    intro s
    have hh := congrArg (fun u : Wave (Site n) => u s) (fixed_component (crystal_number hφ))
    rw [select_apply,top,component_apply]
    by_cases g : s.card = filled n
    · simp [g]
    · have hz : φ s = 0 := by simpa [component_apply,g] using hh.symm
      simp [hz]
  rw [he]
  exact (Submodule.mem_orthogonal _ _).mp h φ hφ

theorem split_mass (ψ : Wave (Site n)) :
    ‖ψ‖^2 = weight ψ (low n) + ‖select (top n) ψ‖^2 := by
  rw [select_mass,wave_mass,weight,weight,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rcases lt_or_ge s.card (filled n) with h|h
  · simp [low,top,h,h.not_ge]
  · simp [low,top,h,h.not_gt]

theorem excess_bound (ψ : Wave (Site n)) :
    rayleigh (number (Site n)) ψ - filled n * ‖ψ‖^2 + eta * weight ψ (low n) ≤
    vol n * weight ψ (high n) := by
  rw [number_form,wave_mass,weight,weight,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  unfold high low
  rw [← sub_mul]
  rcases lt_trichotomy s.card (filled n) with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,mul_zero,← add_mul]
    have he : (s.card : ℝ) + 1 ≤ filled n := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [eta_one]) (sq_nonneg _)
  · simp [h]
  · rw [ite_eq_left h,ite_eq_right h.not_gt,mul_zero,add_zero]
    have hv : (s.card : ℝ) ≤ vol n := by exact_mod_cast (card_le_univ s).trans_eq (card_site n)
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity)).trans hv) (sq_nonneg _)

theorem small_size (h : ¬Large n) : vol n ≤ 2^252 ∧ 1 + Fintype.card (Vertex n) * 9 ≤ 2^260 := by
  have hl : side n ≤ 10*M := le_of_not_gt h
  have hb := Nat.pow_le_pow_left hl 2
  unfold M at hb
  rw [card_vertex]
  unfold vol
  norm_num at hb
  omega

theorem small_test (h : ¬Large n) (A : Op (Site n)) (hc : ∀ φ, ‖A φ‖ ≤ ‖φ‖)
    (hk : ∀ φ, F n φ = 0 → A φ = 0) (ψ : Wave (Site n)) :
    ‖A ψ‖^2 ≤ K₀ * rayleigh (F n) ψ := by
  have hf : Local univ ((univ : Finset (Vertex n)).card * (9:ℝ)) (F n) :=
    Local.sum fun _ _ => Local.vertex fun _ => mem_univ _
  refine hf.dominate (F_symmetric _) F_nonneg ?_ ?_ hc hk ψ
  · rw [card_univ,card_site]
    exact (small_size h).1
  rw [card_univ]
  exact_mod_cast (show Fintype.card (Vertex n) * 9 ≤ 2^260 by have := (small_size h).2; omega)

theorem small_estimates (h : ¬Large n) : Estimates n := by
  intro φ ho
  have hF := F_nonneg φ
  have hv : (vol n : ℝ) ≤ K₀ := by
    have g : (vol n : ℝ) ≤ 2^252 := by exact_mod_cast (small_size h).1
    exact g.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 252 ≤ 4096)).trans
      K₀_large)
  have hw := weight_pos φ (low n)
  refine ⟨_,hw,?_,?_⟩
  · have hh : weight φ (high n) ≤ K₀ * rayleigh (F n) φ := by
      rw [← select_mass]
      apply small_test h _ (select_contract _)
      intro u hu
      apply PiLp.ext
      intro s
      rw [select_apply]
      split
      next g => exact high_vanish hu g
      · rfl
    exact (excess_bound φ).trans (by
      rw [K,sq,mul_assoc]
      exact mul_le_mul hv hh (weight_pos _ _) K₀_pos.le)
  · let A := proj (crystals n)ᗮ * select (top n)
    have hc (u) : ‖A u‖ ≤ ‖u‖ := (proj_norm _ _).trans (select_contract _ _)
    have hk (u) (hu : F n u = 0) : A u = 0 := by
      unfold A
      rw [mul_apply_eq_comp,proj_compl,proj_self (top_kernel hu),sub_self]
    have he := small_test h A hc hk φ
    unfold A at he
    rw [mul_apply_eq_comp,proj_self (top_orth ho)] at he
    have hle : K₀ ≤ K := by rw [K,sq]; exact le_mul_of_one_le_right K₀_pos.le K₀_one
    rw [split_mass,mul_add,add_comm]
    exact add_le_add (he.trans (mul_le_mul_of_nonneg_right hle hF))
      (le_mul_of_one_le_left hw K_one)

end Kagome.Gap

namespace Kagome.Gap

/-! Release the inner probes in order, retaining a first failing
radius on the outer annulus. For a fixed probe the resulting errors for
different failing radii have disjoint supports. -/

def radius : ℕ := 2^20
def reach : ℕ := 8*M

def rounds (t : ℕ) := t / 16 - 1
def radii (n : ℕ) := Icc (radius / 2) (side n / 2)

def RingTest {n : ℕ} (x : Face n) (a b : Color) (t j : ℕ) (s : Finset (Site n)) :=
  (∀ z, 16*j-4 ≤ rho x z → rho x z < t → Pass s a z ∧ Pass s b z) ∧
  (∃ y, rho x y = t ∧ ¬ Pass s a y) ∧ (∃ z, t ≤ rho x z ∧ rho x z ≤ t+reach ∧ ¬ Pass s b z)

def Jump {n : ℕ} (x : Face n) (s : Finset (Site n)) :=
  ∃ a b : Color, a ≠ b ∧ ∃ t ∈ radii n, RingTest x a b t 0 s

variable {n t u j : ℕ} {x : Face n} {a b : Color} {s : Finset (Site n)}

theorem round_bounds (ht : t ∈ radii n) (hj : j ≤ rounds t) :
    16*j+4 ≤ t ∧ 16*j ≤ side n / 2 := by
  rw [radii,mem_Icc,radius] at ht
  unfold rounds at hj
  omega

theorem RingTest.probe (h : RingTest x a b t j s) (ht : t ∈ radii n) (hj : j ≤ rounds t) :
    Probe (probeAt x a j) a b s := by
  obtain ⟨hl,hu⟩ := round_bounds ht hj
  have hg : ∀ z, rho (probeAt x a j) z ≤ 2 → Pass s a z ∧ Pass s b z := by
    intro z hz
    have hb := rho_tri x z (probeAt x a j)
    rw [rho_symm z] at hb
    have := probe_lower x a hu
    have := near (probe_upper x a j) hz
    exact h.1 z (by omega) (by omega)
  exact probe_of_good (x := probeAt x a j) (r := 2) (fun z hz => (hg z hz).1)
    (fun z hz => (hg z hz).2) (probe_color _ _ _) (by simp)

theorem RingTest.next (h : RingTest x a b t j s) : RingTest x a b t (j+1) s :=
  ⟨fun z hz => h.1 z (by omega),h.2⟩

theorem RingTest.bad (h : RingTest x a b t j s) (ht : t ∈ radii n)
    (hj : j ≤ rounds t) (hn : a ≠ b) : Bad x (t+reach) s := by
  intro c hc
  have := (round_bounds ht hj).1
  have hd := probe_upper x a j
  rcases (h.probe ht hj).excludes hn (hc _ (by omega)) with rfl|rfl
  · obtain ⟨y,hy,he⟩ := h.2.1
    exact he (hc _ (by omega))
  · obtain ⟨z,_,hz,he⟩ := h.2.2
    exact he (hc _ hz)

theorem ring_independent (x : Face n) (a b : Color) (ht : t ∈ radii n) (hj : j < rounds t) :
    Outside (probeAt x a j) 2 (RingTest x a b t (j+1)) := by
  intro e he s
  have h₁ := near (probe_upper x a j) he
  have h₂ := (round_bounds ht hj).1
  have eq (z : Face n) (c : Color) (hz : 16*(j+1)-4 ≤ rho x z) :
      Pass (insert e s) c z ↔ Pass s c z := by
    have h := rho_tri x e.1 z
    rw [rho_symm e.1] at h
    exact blind_pass _ (by omega) s
  unfold RingTest
  refine and_congr (forall_congr' fun z => imp_congr_right fun hz =>
    imp_congr_right fun _ => and_congr (eq _ _ hz) (eq _ _ hz)) ?_
  exact and_congr (exists_congr fun y => and_congr_right fun hy =>
    not_congr (eq _ _ (by omega))) (exists_congr fun z => and_congr_right fun hz =>
    and_congr_right fun _ => not_congr (eq _ _ (by omega)))

theorem RingTest.disjoint (h : RingTest x a b t (j+1) s) (g : RingTest x a b u (j+1) s)
    (ht : j < rounds t) (hu : j < rounds u) : t = u := by
  obtain ⟨y,hy,he⟩ := h.2.1
  obtain ⟨z,hz,hf⟩ := g.2.1
  unfold rounds at ht hu
  rcases lt_trichotomy t u with h'|h'|h'
  · exact (he (g.1 y (by omega) (by omega)).1).elim
  · exact h'
  · exact (hf (h.1 z (by omega) (by omega)).1).elim

def tailError (x : Face n) (a b : Color) (t : ℕ) (ψ : Wave (Site n)) :=
  ∑ j ∈ range (rounds t), alpha^j *
    probeCost (probeAt x a j) a b ψ (RingTest x a b t (j+1))

theorem ring_weight (x : Face n) (hn : a ≠ b) (ht : t ∈ radii n) (ψ : Wave (Site n)) :
    weight ψ (RingTest x a b t 0) ≤ alpha^(rounds t) * weight ψ (Bad x (t+reach)) +
      tailError x a b t ψ := by
  have h := probes (m := rounds t) x hn ψ (RingTest x a b t)
    (fun _ hj _ h => ⟨h.probe ht hj.le,h.next⟩) (fun _ hj => ring_independent x a b ht hj)
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (weight_mono ψ
    (fun _ g => g.bad ht le_rfl hn)) (pow_nonneg alpha_pos.le _)) _)

end Kagome.Gap

namespace Kagome.Gap

/-! Maximal radius rule. The same tie rule is used on every cell
if any colour passes everywhere. -/

variable {n r : ℕ} {x y : Face n} {a b : Color} {s : Finset (Site n)}

def Global (s : Finset (Site n)) (a : Color) := ∀ x, Pass s a x

def failures (s : Finset (Site n)) (a : Color) := univ.filter fun x => ¬ Pass s a x

theorem failures_nonempty (h : ¬ Global s a) : (failures s a).Nonempty := by
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

def rating (s : Finset (Site n)) (x : Face n) (a : Color) :=
  if h : Global s a then side n + 1
  else rho x (exists_min_image (failures s a) (rho x) (failures_nonempty h)).choose

theorem rating_fail (h : ¬ Global s a) (x : Face n) :
    ∃ y, rho x y = rating s x a ∧ ¬ Pass s a y := by
  rw [rating,dite_eq_right h]
  let t := exists_min_image _ (rho x) (failures_nonempty h)
  exact ⟨t.choose,rfl,(mem_filter.mp t.choose_spec.1).2⟩

theorem rating_le (h : ¬ Pass s a y) (x : Face n) : rating s x a ≤ rho x y := by
  have hg : ¬ Global s a := fun g => h (g y)
  rw [rating,dite_eq_right hg]
  exact (exists_min_image _ (rho x) (failures_nonempty hg)).choose_spec.2 y
    (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem pass_of_lt (h : rho x y < rating s x a) : Pass s a y :=
  by_contra fun hn => h.not_ge (rating_le hn x)

theorem rating_move (s : Finset (Site n)) (a : Color) (x y : Face n) :
    rating s x a ≤ rating s y a + rho x y := by
  by_cases g : Global s a
  · simp [rating,g]
  obtain ⟨z,hz,hf⟩ := rating_fail g y
  exact (rating_le hf x).trans ((rho_tri x y z).trans (by omega))

theorem good_iff : Good s a x r ↔ r < rating s x a ∨ Global s a := by
  constructor
  · intro h
    by_cases g : Global s a
    · exact .inr g
    obtain ⟨y,hy,he⟩ := rating_fail g x
    exact .inl (lt_of_not_ge fun hz => he (h y (hy.trans_le hz)))
  · rintro (h|h) y hy
    · exact pass_of_lt (hy.trans_lt h)
    · exact h y

def winner (s : Finset (Site n)) (x : Face n) : Color :=
  if h : ∃ a, Global s a then h.choose
  else (exists_max_image univ (rating s x) univ_nonempty).choose

theorem winner_max (h : ¬ ∃ a, Global s a) (x : Face n) (a : Color) :
    rating s x a ≤ rating s x (winner s x) := by
  rw [winner,dite_eq_right h]
  exact (exists_max_image univ (rating s x) univ_nonempty).choose_spec.2 _ (mem_univ _)

theorem winner_pass (h : ¬ Bad x r s) : Good s (winner s x) x r := by
  by_cases g : ∃ a, Global s a
  · rw [winner,dite_eq_left g]
    exact good_iff.mpr (.inr g.choose_spec)
  obtain ⟨a,ha⟩ := not_forall.mp h
  have hf := (good_iff.mp (not_not.mp ha)).resolve_right (fun k => g ⟨_,k⟩)
  exact good_iff.mpr (.inl (hf.trans_le (winner_max g _ _)))

theorem jump_of_pair (hn : a ≠ b) (ha : ¬Global s a) (hb : ¬Global s b)
    (hr : radius / 2 ≤ rating s x a)
    (h : rating s x a ≤ rating s x b) (hk : rating s x b ≤ rating s x a + reach) : Jump x s := by
  obtain ⟨y,hy,he⟩ := rating_fail ha x
  obtain ⟨z,hz,hf⟩ := rating_fail hb x
  have ht : rating s x a ∈ radii n := mem_Icc.mpr ⟨hr,hy ▸ rho_half _ _⟩
  exact ⟨a,b,hn,_,ht,⟨fun _ _ g => ⟨pass_of_lt g,pass_of_lt (g.trans_le h)⟩,
    ⟨y,hy,he⟩,⟨z,hz.symm ▸ h,hz.symm ▸ hk,hf⟩⟩⟩

theorem winner_same (hd : ¬ Bad x radius s) (hj : ¬ Jump x s) (hy : rho x y ≤ 10) :
    winner s y = winner s x := by
  by_cases g : ∃ a, Global s a
  · simp [winner,g]
  have nf (a) : ¬ Global s a := fun k => g ⟨_,k⟩
  by_contra hn
  have h := (good_iff.mp (winner_pass hd)).resolve_right (nf _)
  have h₁ := winner_max g y (winner s x)
  have h₂ := rating_move s (winner s x) x y
  have h₃ := rating_move s (winner s y) y x
  rw [rho_symm y] at h₃
  apply hj
  refine jump_of_pair hn (nf _) (nf _) ?_ (winner_max g x _) ?_
  · unfold radius at *
    omega
  · unfold reach M
    omega

theorem good_unique (ha : Good s a x radius) (hb : Good s b x radius) (hj : ¬ Jump x s)
    (hd : Bad y radius s) (he : rho x y + radius ≤ reach) : a = b := by
  have nf (c) : ¬ Global s c := fun g => hd c (good_iff.mpr (.inr g))
  have hh (c) : rating s x c ≤ reach := by
    have ht : rating s y c ≤ radius := le_of_not_gt fun g => hd c (good_iff.mpr (.inl g))
    have := rating_move s c x y
    omega
  have h₁ := (good_iff.mp ha).resolve_right (nf _)
  have h₂ := (good_iff.mp hb).resolve_right (nf _)
  by_contra hn
  apply hj
  rcases le_total (rating s x a) (rating s x b) with h|h
  · exact jump_of_pair hn (nf _) (nf _) (by omega) h ((hh b).trans (Nat.le_add_left _ _))
  · exact jump_of_pair (Ne.symm hn) (nf _) (nf _) (by omega) h ((hh a).trans (Nat.le_add_left _ _))

end Kagome.Gap

namespace Kagome.Gap

/-! Sum over all possible supports of one failed test. A large
failed square contains a fixed-radius failure or a change of winner. -/

variable {n r : ℕ} {x y : Face n} {a b : Color} {s : Finset (Site n)}

def defect (ψ : Wave (Site n)) := ∑ x, weight ψ (Bad x radius)
def jumps (ψ : Wave (Site n)) := ∑ x, weight ψ (Jump x)
def fault (x : Face n) (s : Finset (Site n)) := Bad x radius s ∨ Jump x s

theorem defect_pos (ψ : Wave (Site n)) : 0 ≤ defect ψ := sum_nonneg fun _ _ => weight_pos _ _
theorem jumps_pos (ψ : Wave (Site n)) : 0 ≤ jumps ψ := sum_nonneg fun _ _ => weight_pos _ _

theorem Bad.witness (h : Bad x r s) : ∃ y ∈ box x r, fault y s := by
  by_contra! hn
  simp only [box_mem,fault,not_or] at hn
  apply h (winner s x)
  intro y hy
  have he : winner s x = winner s y := by
    refine propagate (P := fun z => winner s x = winner s z) rfl ?_ hy
    intro z v hz _
    rw [winner_same (hn z hz).1 (hn z hz).2 (by simp : rho z (z+dir v) ≤ 10)]
  rw [he]
  exact winner_pass (hn _ hy).1 y (by simp)

theorem sum_bad (ψ : Wave (Site n)) (r : ℕ) :
    ∑ x, weight ψ (Bad x r) ≤ (2*(r:ℝ)+1)^2 * (defect ψ + jumps ψ) := by
  calc
    _ ≤ ∑ x, ∑ y ∈ box x r, weight ψ (fault y) := by
      exact sum_le_sum fun _ _ => weight_cover ψ fun _ h => h.witness
    _ ≤ (2*(r:ℝ)+1)^2 * ∑ y, weight ψ (fault y) :=
      sum_box_le r (fun _ => weight_pos _ _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [defect,jumps,← sum_add_distrib]
      exact sum_le_sum fun _ _ => weight_or _ _ _

def window (x : Face n) (r : ℕ) : Finset (Vertex n) := box x r ×ˢ univ
def support (x : Face n) (r : ℕ) : Finset (Site n) := box x r ×ˢ univ

@[simp] theorem window_mem {v : Vertex n} : v ∈ window x r ↔ rho x v.1 ≤ r := by simp [window]

@[simp] theorem support_mem {e : Site n} : e ∈ support x r ↔ rho x e.1 ≤ r := by simp [support]

theorem window_bound (x : Face n) (r : ℕ) : (window x r).card ≤ (2*r+1)^2 * 2 := by
  rw [window,card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 (box_bound _ _)

theorem support_bound (x : Face n) (r : ℕ) : (support x r).card ≤ (2*r+1)^2 * 3 := by
  rw [support,card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right 3 (box_bound _ _)

theorem window_supported (x : Face n) (r : ℕ) : Supported (support x (r+1)) (window x r) :=
  fun v hv i => support_mem.mpr (near (window_mem.mp hv) (rho_cell v i))

theorem sum_energy (ψ : Wave (Site n)) (r : ℕ) :
    ∑ x, energy ψ (window x r) ≤ (2*(r:ℝ)+1)^2 * rayleigh (F n) ψ := by
  have h := sum_box_le r (f := fun y => ∑ b, ‖incidence (y,b) ψ‖^2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  simpa only [energy,window,sum_product,F_form,Fintype.sum_prod_type] using h

theorem sum_station (ψ : Wave (Site n)) (j : ℕ) (a b : Color) (i : Fin 3) :
    ∑ x, ‖incidence (station (probeAt x a j) a b i) ψ‖^2 ≤ 49 * rayleigh (F n) ψ := by
  calc
    _ ≤ ∑ x, energy ψ (window (axial x (16*j)) 3) := by
      apply sum_le_sum
      intro x _
      have hm : station (probeAt x a j) a b i ∈ window (axial x (16*j)) 3 :=
        window_mem.mpr (near (probe_step x a j) (station_near _ _ _ _))
      exact single_le_sum (f := fun v => ‖incidence v ψ‖^2) (fun _ _ => sq_nonneg _) hm
    _ = ∑ x, energy ψ (window x 3) :=
      sum_translate (fun y => energy ψ (window y 3)) ((↑(16*j) : Coord n),0)
    _ ≤ _ := by convert sum_energy ψ 3 using 2; norm_num

end Kagome.Gap

namespace Kagome.Gap

/-! Explicit exponential tails. Polynomial counting factors are
absorbed while preserving enough decay to sum over all radii. -/

theorem half_life {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m)
    (h : (m:ℝ)*x ≤ m-1) : x^m ≤ 1/2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hg : x*(1+(m:ℝ)⁻¹) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,add_mul,one_mul,inv_mul_cancel₀ hp.ne']
    have hx' : x ≤ 1 := by apply le_of_mul_le_mul_left _ hp; linarith only [h]
    linarith
  have hb := one_add_mul_le_pow (show -2 ≤ (m:ℝ)⁻¹ by
    have := inv_pos.mpr hp; linarith) m
  rw [mul_inv_cancel₀ hp.ne'] at hb
  have he : x^m*(1+(m:ℝ)⁻¹)^m ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by positivity) hg
  linarith only [he,mul_le_mul_of_nonneg_left hb (pow_nonneg hx m)]

theorem decay_sum {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) (m : ℕ) :
    ∑ j ∈ range m, x^j ≤ (1-x)⁻¹ := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hh)
  rw [geom_sum_mul_neg,inv_mul_cancel₀ (sub_pos.mpr hh).ne']
  exact sub_le_self _ (pow_nonneg hx _)

theorem decay_total {x : ℝ} (hx : 0 ≤ x) (hh : x < 1) (a b : ℕ) :
    ∑ j ∈ Icc a b, x^j ≤ x^a * (1-x)⁻¹ := by
  rw [show Icc a b = Ico a (b+1) by ext; simp,sum_Ico_eq_sum_range]
  simp only [pow_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (decay_sum hx hh _) (pow_nonneg hx _)

def beta : ℝ := 511/512
def slow : ℝ := 1023/1024

theorem beta_pos : 0 < beta := by norm_num [beta]
theorem beta_lt : beta < 1 := by norm_num [beta]
theorem slow_pos : 0 < slow := by norm_num [slow]
theorem slow_lt : slow < 1 := by norm_num [slow]

theorem alpha_decay (t : ℕ) : alpha ^ rounds t ≤ 2 * beta ^ t := by
  have ha : alpha ≤ beta^16 := by norm_num [alpha,beta]
  have hb : 1/2 ≤ beta^32 := by norm_num [beta]
  have hl : t ≤ 16 * rounds t + 32 := by unfold rounds; omega
  have h := pow_le_pow_of_le_one beta_pos.le beta_lt.le hl
  rw [pow_add,pow_mul] at h
  have hc := mul_le_mul (pow_le_pow_left₀ alpha_pos.le ha (rounds t)) hb
    (by norm_num) (by have := beta_pos; positivity)
  linarith only [hc,h]

theorem slow_step {z : ℝ} (hz : 8192 ≤ z) : beta*(z+2)^2 ≤ slow*z^2 := by
  unfold beta slow
  nlinarith [sq_nonneg (z-8192)]

def factor (t : ℕ) : ℝ := (2*((t+reach:ℕ):ℝ)+1)^2

theorem factor_le (t : ℕ) : beta^t * factor t ≤ slow^t * 2^250 := by
  induction t with
  | zero => norm_num [factor,reach,M]
  | succ t ih =>
    have hz : (8192:ℝ) ≤ 2*((t+reach:ℕ):ℝ)+1 := by
      exact_mod_cast (show 8192 ≤ 2*(t+reach)+1 from by unfold reach M; omega)
    have h : beta * factor (t+1) ≤ slow * factor t := by
      unfold factor
      convert slow_step hz using 3
      push_cast
      ring
    rw [pow_succ,pow_succ',mul_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg beta_pos.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih slow_pos.le

theorem slow_initial : slow ^ (radius / 2) ≤ ((2:ℝ)^512)⁻¹ := by
  have h : slow^1024 ≤ 1/2 :=
    half_life slow_pos.le (by decide) (by norm_num [slow])
  rw [show radius/2 = 1024*512 by decide,pow_mul,← inv_pow,← one_div]
  exact pow_le_pow_left₀ (pow_nonneg slow_pos.le _) h _

theorem main_tail (n : ℕ) :
    ∑ t ∈ radii n, alpha^(rounds t) * factor t ≤ ((2:ℝ)^220)⁻¹ := by
  calc
    _ ≤ ∑ t ∈ radii n, (2*2^250) * slow^t := by
      apply sum_le_sum
      intro t _
      have hp : 0 ≤ factor t := sq_nonneg _
      have he := mul_le_mul_of_nonneg_right (alpha_decay t) hp
      linarith only [factor_le t,he]
    _ ≤ 2*2^250 * (((2:ℝ)^512)⁻¹ * (1-slow)⁻¹) := by
      rw [← mul_sum,radii]
      exact mul_le_mul_of_nonneg_left ((decay_total slow_pos.le slow_lt _ _).trans
        (mul_le_mul_of_nonneg_right slow_initial (inv_nonneg.mpr (sub_nonneg.mpr slow_lt.le))))
        (by positivity)
    _ ≤ _ := by
      rw [show (1-slow)⁻¹ = (2:ℝ)^10 by norm_num [slow]]
      have hh : (2:ℝ)^(250+1+10+220) ≤ 2^512 :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      rw [pow_add, pow_add _ (250+1),pow_succ] at hh
      field_simp
      linarith only [hh]

end Kagome.Gap

namespace Kagome.Gap

/-! Disjoint error accounting at a fixed probe, followed by an
absolutely bounded sum over the probe index. -/

variable {n t : ℕ} {a b : Color}

def activeRadii (n j : ℕ) := (radii n).filter fun t => j < rounds t

def paid (x : Face n) (a b : Color) (j : ℕ) (ψ : Wave (Site n)) :=
  ∑ t ∈ activeRadii n j, probeCost (probeAt x a j) a b ψ (RingTest x a b t (j+1))

theorem paid_le (x : Face n) (a b : Color) (j : ℕ) (ψ : Wave (Site n)) :
    paid x a b j ψ ≤ ∑ i, ‖incidence (station (probeAt x a j) a b i) ψ‖^2 := by
  rw [paid]
  unfold probeCost
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply weight_disjoint _ (E := fun t => RingTest x a b t (j+1))
  exact fun _ ht _ hu _ h g => h.disjoint g (mem_filter.mp ht).2 (mem_filter.mp hu).2

theorem paid_total (a b : Color) (j : ℕ) (ψ : Wave (Site n)) :
    ∑ x, paid x a b j ψ ≤ 147 * rayleigh (F n) ψ := by
  refine (sum_le_sum (s := univ) (fun x _ => paid_le x a b j ψ)).trans ?_
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => sum_station ψ j a b i
  norm_num [sum_const] at h
  linarith only [h]

theorem tail_swap (x : Face n) (a b : Color) (ψ : Wave (Site n)) :
    ∑ t ∈ radii n, tailError x a b t ψ =
      ∑ j ∈ range (side n), alpha^j * paid x a b j ψ := by
  unfold paid activeRadii
  simp only [mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm (s := range (side n))]
  apply sum_congr rfl
  intro t ht
  have hh : rounds t ≤ side n := by
    rw [radii,mem_Icc] at ht
    unfold rounds;omega
  have he : (range (side n)).filter (fun j => j < rounds t) = range (rounds t) := by
    ext i
    simp [and_iff_right_of_imp (show i < rounds t → i < side n from fun h => h.trans_le hh)]
  rw [← sum_filter,he]
  rfl

theorem error_total (a b : Color) (ψ : Wave (Site n)) :
    ∑ x, ∑ t ∈ radii n, tailError x a b t ψ ≤ 2793 * rayleigh (F n) ψ := by
  simp only [tail_swap]
  rw [sum_comm]
  have hh : ∑ j ∈ range (side n), alpha^j ≤ 19 := by
    refine (decay_sum alpha_pos.le alpha_lt _).trans ?_
    norm_num [alpha]
  calc
    _ ≤ ∑ j ∈ range (side n), alpha^j * (147 * rayleigh (F n) ψ) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (paid_total _ _ _ _) (pow_nonneg alpha_pos.le _)
    _ ≤ _ := by
      rw [← sum_mul]
      have he := mul_le_mul_of_nonneg_right hh (F_nonneg ψ)
      linarith only [he]

theorem principal_total (ψ : Wave (Site n)) :
    ∑ x, ∑ t ∈ radii n, alpha^(rounds t) * weight ψ (Bad x (t+reach)) ≤
      ((2:ℝ)^220)⁻¹ * (defect ψ + jumps ψ) := by
  rw [sum_comm]
  have h := add_nonneg (defect_pos ψ) (jumps_pos ψ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (main_tail n) h)
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_bad _ _) (pow_nonneg alpha_pos.le _)

theorem pair_total (hn : a ≠ b) (ψ : Wave (Site n)) :
    ∑ x, ∑ t ∈ radii n, weight ψ (RingTest x a b t 0) ≤
      ((2:ℝ)^220)⁻¹ * (defect ψ + jumps ψ) + 2793 * rayleigh (F n) ψ := by
  refine le_trans ?_ (add_le_add (principal_total ψ) (error_total a b ψ))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ ht => ring_weight _ hn ht ψ

def pairs := (univ : Finset (Color × Color)).filter fun p => p.1 ≠ p.2

theorem sum_jumps (ψ : Wave (Site n)) :
    jumps ψ ≤ ((2:ℝ)^100)⁻¹ * defect ψ + 2^30 * rayleigh (F n) ψ := by
  have hc : pairs.card ≤ 9 := (card_le_univ _).trans_eq (by simp [Color,ZMod.card])
  have hu (x : Face n) : weight ψ (Jump x) ≤ ∑ p ∈ pairs,
      ∑ t ∈ radii n, weight ψ (RingTest x p.1 p.2 t 0) := by
    rw [← sum_product']
    refine weight_cover ψ (Y := Jump x) (u := pairs ×ˢ radii n)
      (E := fun i => RingTest x i.1.1 i.1.2 i.2 0) ?_
    rintro s ⟨a,b,hne,t,ht,hs⟩
    exact ⟨((a,b),t),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hne⟩,ht⟩,hs⟩
  have hh := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_comm (t := pairs)] at hh
  have he := hh.trans (sum_le_sum fun p hp => pair_total (mem_filter.mp hp).2 ψ)
  rw [sum_const,nsmul_eq_mul] at he
  have hd := defect_pos ψ
  have hj := jumps_pos ψ
  have hf := F_nonneg ψ
  have hr := he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (pairs.card:ℝ) ≤ 9)
    (by positivity))
  change jumps ψ ≤ _ at hr
  linarith only [hd,hj,hf,hr]

end Kagome.Gap

namespace Kagome.Fold

open Gap

/-! Two-colour ambiguity in growing windows. The energy cost of
all trials is summable, while the remaining mass decays exponentially
with the number of trials. -/

variable {n j r : ℕ} {a b : Color} {x : Face n} {s : Finset (Site n)}

def Confused (x : Face n) (r : ℕ) (s : Finset (Site n)) :=
  ∃ a b : Color, a ≠ b ∧ Good s a x r ∧ Good s b x r

theorem tests_total (a b : Color) (j r : ℕ) (ψ : Wave (Site n)) :
    ∑ x, probeCost (probeAt x a j) a b ψ (tailTests x a b r (j+1)) ≤
      147 * rayleigh (F n) ψ := by
  unfold probeCost
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => sum_station ψ j a b i
  norm_num [sum_const] at h
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun x _ =>
    weight_le (incidence (station (probeAt x a j) a b i) ψ) _) ?_
  linarith only [h]

theorem one_pair (hn : a ≠ b) (hj : 16*j ≤ side n / 2) (ψ : Wave (Site n)) :
    ∑ x, weight ψ (tailTests x a b j 0) ≤
      (side n:ℝ)^2 * (alpha^j * ‖ψ‖^2) + 2793 * rayleigh (F n) ψ := by
  have ht (x : Face n) := probes (m := j) x hn ψ (tailTests x a b j)
    (fun k hk _ h => ⟨h _ le_rfl hk,fun p hp => h p (by omega)⟩)
    (fun _ _ => tail_independent x a b hj)
  refine (sum_le_sum (fun x _ => ht x)).trans ?_
  rw [sum_add_distrib,sum_comm (t := range j)]
  apply add_le_add
  · refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (weight_le _ _)
      (pow_nonneg alpha_pos.le j)).trans_eq ?_
    rw [sum_const,card_univ,card_face,nsmul_eq_mul,Nat.cast_pow]
  have hg : ∑ k ∈ range j, alpha^k ≤ 19 :=
    (decay_sum alpha_pos.le alpha_lt _).trans (by norm_num [alpha])
  simp only [← mul_sum]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (tests_total a b k j ψ) (pow_nonneg alpha_pos.le k)).trans ?_
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hg (F_nonneg ψ)]

theorem confused_total (hj : 16*j ≤ side n / 2) (hr : 16*j+3 ≤ r)
    (hd : (side n:ℝ)^2 * alpha^j ≤ 1) (ψ : Wave (Site n)) :
    ∑ x, weight ψ (Confused x r) ≤ 9 * (‖ψ‖^2 + 2793 * rayleigh (F n) ψ) := by
  have ht (x : Face n) :
      weight ψ (Confused x r) ≤ ∑ p ∈ Gap.pairs, weight ψ (tailTests x p.1 p.2 j 0) := by
    refine weight_cover ψ (Y := Confused x r) (u := Gap.pairs)
      (E := fun p => tailTests x p.1 p.2 j 0) ?_
    rintro s ⟨a,b,hne,ha,hb⟩
    refine ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hne⟩,?_⟩
    intro k _ hk
    exact probe_of_good ha hb (probe_color x a k) (by
      change rho x (probeAt x a k) + 2 ≤ r
      have := probe_upper x a k
      omega)
  have hc : Gap.pairs.card ≤ 9 := (card_le_univ _).trans_eq (by simp [Color,ZMod.card])
  refine (sum_le_sum (s := univ) (fun x _ => ht x)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun p hp => one_pair (mem_filter.mp hp).2 hj ψ).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc ((side n:ℝ)^2)]
  have hf := F_nonneg ψ
  have hp := alpha_pos
  exact mul_le_mul (by exact_mod_cast hc)
    (add_le_add (mul_le_of_le_one_left (sq_nonneg _) hd) le_rfl) (by positivity) (by norm_num)

end Kagome.Fold
