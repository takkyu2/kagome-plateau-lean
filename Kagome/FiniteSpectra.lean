module

public import Kagome.Magnons
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-dimensional spectral estimates

Use integrality on the support of a local term to separate its nonzero
eigenvalues from zero. Develop the projection estimates used for passing
from exact constraints to quadratic-form inequalities.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! Uniform lower bounds for nonzero eigenvalues of integral
Hermitian matrices. Account for the full zero eigenspace before
taking the constant coefficient. -/

open Polynomial Matrix

variable {I : Type} [Fintype I] {z : ℂ} {A : Matrix I I ℂ} {B : ℝ}

def integral (A : Matrix I I ℂ) : Prop := ∀ i j, ∃ a : ℤ, A i j = a

theorem integral.coeff (h : integral A) [DecidableEq I] (k : ℕ) :
    ∃ a : ℤ, A.charpoly.coeff k = a := by
  choose f hf using h
  let M : Matrix I I ℤ := Matrix.of f
  have he : A = M.map (Int.castRingHom ℂ) := by ext i j; exact hf i j
  exact ⟨M.charpoly.coeff k,by rw [he,charpoly_map,coeff_map]; rfl⟩

theorem nonzero_product {a : I → ℂ} {p : ℂ[X]}
    (h : ∀ k, ∃ b : ℤ, p.coeff k = b)
    (hf : p = ∏ i, (X - C (a i))) :
    1 ≤ ∏ i ∈ univ.filter (fun i => a i ≠ 0), ‖a i‖ := by
  let t := univ.filter fun i => a i = 0
  let u := univ.filter fun i => a i ≠ 0
  have ht : (∏ i ∈ t, (X - C (a i))) = X ^ t.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
  have he : p = X ^ t.card * ∏ i ∈ u, (X - C (a i)) := by
    rw [hf,← ht]
    exact (prod_filter_mul_prod_filter_not _ (fun i => a i = 0) _).symm
  obtain ⟨b,hb⟩ := h (0 + t.card)
  rw [he,coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_prod] at hb
  simp only [eval_sub,eval_X,eval_C,zero_sub] at hb
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at hb
    exact (prod_ne_zero_iff.mpr (fun i hi => neg_ne_zero.mpr (mem_filter.mp hi).2)) hb
  have hu := congrArg (fun w : ℂ => ‖w‖) hb
  simp only [norm_prod,norm_neg,Complex.norm_intCast] at hu
  change 1 ≤ ∏ i ∈ u, ‖a i‖
  rw [hu]
  exact_mod_cast Int.one_le_abs hn

theorem eigen_bound {v : I → ℂ} (h : A *ᵥ v = z • v) (hv : v ≠ 0)
    (hb : ∀ i j, ‖A i j‖ ≤ B) : ‖z‖ ≤ Fintype.card I * B := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖v i‖) ⟨j,mem_univ _⟩
  have hp := (norm_pos_iff.mpr (show v j ≠ 0 from hj)).trans_le (hi _ (mem_univ j))
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul,← smul_eq_mul,← Pi.smul_apply,← h,mulVec,dotProduct]
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, B * ‖v i‖ := sum_le_sum fun l hl => by
      rw [norm_mul]
      exact mul_le_mul (hb _ _) (hi l hl) (norm_nonneg _) ((norm_nonneg _).trans (hb i l))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

variable [DecidableEq I]

theorem eig_isRoot {v : I → ℂ} (h : A *ᵥ v = z • v) (hv : v ≠ 0) :
    A.charpoly.IsRoot z := by
  rw [← charpoly_mulVecLin,← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.mpr h,hv⟩

theorem matrix_bound (ha : A.IsHermitian) (hint : integral A)
    (hb : ∀ i j, ‖A i j‖ ≤ B) (hz : z ≠ 0) (h : A.charpoly.IsRoot z) :
    1 ≤ ‖z‖ * (1 + Fintype.card I * B) ^ Fintype.card I := by
  let a (i : I) : ℂ := ha.eigenvalues i
  have hf : A.charpoly = ∏ i, (X - C (a i)) := ha.charpoly_eq
  have hh := nonzero_product hint.coeff hf
  rw [hf,IsRoot.def,eval_prod,prod_eq_zero_iff] at h
  obtain ⟨j,hj,he⟩ := h
  have hjz : z = a j := by simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using he
  let u := univ.filter fun i => a i ≠ 0
  have hj' : j ∈ u := mem_filter.mpr ⟨hj,hjz ▸ hz⟩
  have hupper (i : I) : ‖a i‖ ≤ Fintype.card I * B := by
    have ht : A *ᵥ ⇑(ha.eigenvectorBasis i) = a i • ⇑(ha.eigenvectorBasis i) := by
      rw [ha.mulVec_eigenvectorBasis]
      ext l
      simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,a]
    apply eigen_bound ht _ hb
    intro h₀
    exact ha.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun x => congrFun h₀ x)
  have hp : 1 ≤ 1 + (Fintype.card I : ℝ)*B := le_add_of_nonneg_right
    ((norm_nonneg _).trans (hupper j))
  rw [← mul_prod_erase u _ hj',← hjz] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _ ∈ u.erase j, (1 + (Fintype.card I : ℝ)*B) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        (hupper i).trans (le_add_of_nonneg_left zero_le_one))
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hp (card_le_univ _)

end Kagome.Gap

namespace Kagome.Gap

/-! Bound nonzero energies of a local sum by freezing the exterior
occupations of one nonzero amplitude of an eigenvector. -/

open Matrix

variable {X : Type} [DecidableEq X] [Fintype X] {H G : Op X} {t : Finset X} {B C : ℝ}

structure Local (t : Finset X) (B : ℝ) (H : Op X) : Prop where
  entries : ∀ s r, ∃ a : ℤ, H (ket r) s = a
  height : ∀ s r, ‖H (ket r) s‖ ≤ B
  same : ∀ s r, H (ket r) s ≠ 0 → s \ t = r \ t

omit [Fintype X] in
theorem Local.add (h : Local t B H) (g : Local t C G) : Local t (B+C) (H+G) := by
  constructor
  · intro s r
    obtain ⟨a,ha⟩ := h.entries s r
    obtain ⟨b,hb⟩ := g.entries s r
    exact ⟨a+b,by simp [ha,hb]⟩
  · intro s r
    rw [LinearMap.add_apply,PiLp.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (h.height s r) (g.height s r))
  · intro s r he
    by_contra hg
    exact he (by simp [not_not.mp (mt (h.same s r) hg),not_not.mp (mt (g.same s r) hg)])

omit [Fintype X] in
theorem Local.sum {I : Type} {f : I → Op X} {u : Finset I}
    (h : ∀ i ∈ u, Local t B (f i)) : Local t (u.card * B) (∑ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty]
    exact ⟨fun _ _ => ⟨0,by simp⟩,by simp,by simp⟩
  | @insert i u hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def block (t s : Finset X) := univ.filter fun r => r \ t = s \ t

theorem block_card (t s : Finset X) : Fintype.card ↥(block t s) ≤ 2 ^ t.card := by
  rw [Fintype.card_coe,← card_powerset]
  refine card_le_card_of_injOn (fun r => r ∩ t)
    (fun r _ => mem_powerset.mpr inter_subset_right) ?_
  intro r hr q hq he
  change r ∩ t = q ∩ t at he
  have h := (mem_filter.mp hr).2.trans (mem_filter.mp hq).2.symm
  ext x
  by_cases hx : x ∈ t
  · simpa [hx] using (show x ∈ r ∩ t ↔ x ∈ q ∩ t from by rw [he])
  · simpa [hx] using (show x ∈ r \ t ↔ x ∈ q \ t from by rw [h])

def submatrix (H : Op X) (t s : Finset X) : Matrix ↥(block t s) ↥(block t s) ℂ :=
  Matrix.of fun i j => H (ket j.val) i.val

theorem submatrix_symm (h : H.IsSymmetric) (t s : Finset X) :
    (submatrix H t s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (H (ket i.val) j.val) = H (ket j.val) i.val
  rw [← ket_inner,← ket_inner i.val (H _),inner_conj_symm,h _ _]

theorem ket_sum (ψ : Wave X) : ∑ s, ψ s • ket s = ψ := by
  apply PiLp.ext
  intro s
  rw [wave_sum]
  simp [PiLp.smul_apply]

theorem action_formula (H : Op X) (ψ : Wave X) (s : Finset X) :
    H ψ s = ∑ r, H (ket r) s * ψ r := by
  calc
    _ = H (∑ r, ψ r • ket r) s := by rw [ket_sum]
    _ = _ := by rw [map_sum,wave_sum]; simp [mul_comm]

theorem Local.eigen (h : Local t B H) {ψ : Wave X} {z : ℂ}
    (he : H ψ = z • ψ) {s : Finset X} (hs : ψ s ≠ 0) :
    (submatrix H t s).charpoly.IsRoot z := by
  let v (r : ↥(block t s)) := ψ r.val
  apply eig_isRoot (v := v)
  · funext r
    rw [Pi.smul_apply]
    change (∑ q : ↥(block t s), H (ket q.val) r.val * ψ q.val) = (z • ψ) r.val
    rw [← he,action_formula,sum_coe_sort (f := fun q => H (ket q) r.val * ψ q)]
    refine sum_subset (subset_univ _) ?_
    intro q _ hq
    have hz : H (ket q) r.val = 0 := by
      by_contra hn
      exact hq (mem_filter.mpr ⟨mem_univ _,(h.same _ _ hn).symm.trans (mem_filter.mp r.property).2⟩)
    rw [hz,zero_mul]
  · exact fun g => hs (congrFun g ⟨s,by simp [block]⟩)

theorem Local.bound (h : Local t B H) (ha : H.IsSymmetric) {ψ : Wave X} {z : ℂ}
    (he : H ψ = z • ψ) (hn : ψ ≠ 0) (hz : z ≠ 0) :
    1 ≤ ‖z‖ * (1 + (2:ℝ)^t.card * B) ^ (2^t.card : ℕ) := by
  obtain ⟨s,hs⟩ : ∃ s, ψ s ≠ 0 := by
    by_contra! hh
    exact hn (PiLp.ext hh)
  have hb := (norm_nonneg _).trans (h.height s s)
  have hm := matrix_bound (submatrix_symm ha t s)
    (fun i j => h.entries _ _) (fun i j => h.height _ _) hz (h.eigen he hs)
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hc := block_card t s
  have hR : (Fintype.card ↥(block t s) : ℝ) ≤ 2^t.card := by exact_mod_cast hc
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_right
    (mul_le_mul_of_nonneg_right hR hb) 1) _).trans ?_
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hc

end Kagome.Gap

namespace Kagome.Gap

/-! The huge constants remain symbolic. The outermost power is
written as a real power, avoiding reduction of iterated natural exponents. -/

theorem exp_bound {m q : ℕ} (h : 261 ≤ q) (ht : m ≤ q) {B : ℝ}
    (hb : 0 ≤ B) (hc : B ≤ 2^260) :
    (1 + (2:ℝ)^m * B) ^ (2^m : ℕ) ≤ (2:ℝ) ^ ((2:ℝ)^(3*q)) := by
  have hd : 1 + (2:ℝ)^m * B ≤ 2^(2*q) := by
    have ht' : (2:ℝ)^m ≤ 2^q := pow_le_pow_right₀ (by norm_num) ht
    have hhigh : 1 ≤ (2:ℝ)^q * 2^260 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (2:ℝ)^q * 2^260 + 2^q * 2^260 :=
        add_le_add hhigh (mul_le_mul ht' hc hb (by positivity))
      _ = 2^(q+260+1) := by rw [pow_succ _ (q+260),pow_add _ q 260,mul_two]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (2*q) * 2^m ≤ 2^(3*q) := by
    rw [show 3*q = 2*q+q by omega,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) ht)
  refine (pow_le_pow_left₀ (by positivity) hd _).trans ?_
  rw [← pow_mul,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast he)

theorem exp_cap {m : ℕ} (ht : m ≤ 2^252) {B : ℝ} (hb : 0 ≤ B) (hc : B ≤ 2^260) :
    (1 + (2:ℝ)^m * B) ^ (2^m : ℕ) ≤ K₀ := by
  refine (exp_bound (q := 2^252) (by norm_num) ht hb hc).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_pow_right₀ (by norm_num)
    (show 3*2^252 ≤ (2:ℕ)^256 by norm_num))

theorem K₀_large : (2:ℝ)^4096 ≤ K₀ := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact le_trans (b := (2:ℝ)^12) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem K₀_one : 1 ≤ K₀ := (one_le_pow₀ (by norm_num)).trans K₀_large

theorem K₀_pos : 0 < K₀ := zero_lt_one.trans_le K₀_one

theorem K_one : 1 ≤ K := one_le_pow₀ K₀_one

theorem K_pos : 0 < K := zero_lt_one.trans_le K_one

theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem eta_one : eta ≤ 1 := by unfold eta; norm_num

theorem Local.minimum {X : Type} [Fintype X] [DecidableEq X] {t : Finset X} {B : ℝ}
    {H : Op X} (h : Local t B H) (ha : H.IsSymmetric)
    (ht : t.card ≤ 2^252) (hb : B ≤ 2^260)
    {ψ : Wave X} {z : ℝ} (he : H ψ = (z : ℂ) • ψ) (hn : ψ ≠ 0) (hz : 0 < z) :
    1 ≤ K₀*z := by
  have g := h.bound ha he hn (by exact_mod_cast hz.ne')
  rw [Complex.norm_real,Real.norm_of_nonneg hz.le,mul_comm z] at g
  exact g.trans (mul_le_mul_of_nonneg_right
    (exp_cap ht ((norm_nonneg _).trans (h.height ∅ ∅)) hb) hz.le)

end Kagome.Gap

namespace Kagome.Gap

/-! A finite-dimensional gap criterion with the full kernel removed. -/

variable {X : Type} [Fintype X] {H : Op X} {ψ φ : Wave X} {a b z : ℝ}

theorem amplitude (x y : Wave X) :
    inner ℂ x y * inner ℂ y x = (‖inner ℂ y x‖ : ℂ)^2 := by
  rw [← inner_conj_symm,mul_comm,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

theorem basis_form (hs : H.IsSymmetric) {I : Type} [Fintype I] (e : OrthonormalBasis I ℂ (Wave X))
    (f : I → ℝ) (he : ∀ i, H (e i) = (f i : ℂ) • e i) (ψ : Wave X) :
    rayleigh H ψ = ∑ i, f i * ‖inner ℂ (e i) ψ‖ ^ 2 := by
  rw [rayleigh,← e.sum_inner_mul_inner,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  have hh : inner ℂ (e i) (H ψ) = (f i : ℂ) * inner ℂ (e i) ψ := by
    rw [← hs,he,inner_smul_left,Complex.conj_ofReal]
  rw [hh,mul_left_comm,amplitude]
  simp [sq]

theorem basis_mass {I : Type} [Fintype I] (e : OrthonormalBasis I ℂ (Wave X)) (ψ : Wave X) :
    ‖ψ‖ ^ 2 = ∑ i, ‖inner ℂ (e i) ψ‖ ^ 2 := by
  simpa only [ray_one,one_mul] using
    basis_form (H := 1) (fun _ _ => rfl) e (fun _ => 1) (fun _ => by simp) ψ

theorem spectral (hs : H.IsSymmetric) (ψ : Wave X)
    (h : ∀ (z : ℝ) (φ : Wave X), H φ = (z : ℂ) • φ → φ ≠ 0 →
      inner ℂ φ ψ ≠ 0 → a ≤ b*z) : a * ‖ψ‖^2 ≤ b * rayleigh H ψ := by
  let e := hs.eigenvectorBasis rfl
  let f := hs.eigenvalues rfl
  have he (i) : H (e i) = (f i : ℂ) • e i := hs.apply_eigenvectorBasis rfl i
  rw [basis_form hs e f he,basis_mass e,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  by_cases hz : inner ℂ (e i) ψ = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (h _ _ (he i) (e.orthonormal.ne_zero i) hz)
    (sq_nonneg _)

theorem eigen_nonneg (hp : ∀ ψ, 0 ≤ rayleigh H ψ)
    (he : H φ = (z : ℂ) • φ) (hn : φ ≠ 0) : 0 ≤ z := by
  have ht := hp φ
  rw [ray_eigen (H := H) (E := z) (Module.End.mem_eigenspace_iff.mpr he)] at ht
  exact nonneg_of_mul_nonneg_left ht (sq_pos_of_pos (norm_pos_iff.mpr hn))

def proj (U : Submodule ℂ (Wave X)) : Op X := U.starProjection.toLinearMap

theorem proj_mem (U : Submodule ℂ (Wave X)) (ψ : Wave X) : proj U ψ ∈ U :=
  U.starProjection_apply_mem _

theorem proj_self {U : Submodule ℂ (Wave X)} (h : ψ ∈ U) : proj U ψ = ψ :=
  Submodule.starProjection_eq_self_iff.mpr h

theorem proj_compl (U : Submodule ℂ (Wave X)) (ψ : Wave X) :
    proj Uᗮ ψ = ψ - proj U ψ := Submodule.starProjection_orthogonal_val _

theorem proj_norm (U : Submodule ℂ (Wave X)) (ψ : Wave X) :
    ‖proj U ψ‖ ≤ ‖ψ‖ := Submodule.norm_starProjection_apply_le U _

theorem proj_symm (U : Submodule ℂ (Wave X)) : (proj U).IsSymmetric :=
  fun x y => Submodule.inner_starProjection_left_eq_right U x y

theorem ray_proj (U : Submodule ℂ (Wave X)) (ψ : Wave X) :
    rayleigh (proj U) ψ = ‖proj U ψ‖^2 := by
  rw [rayleigh,← proj_self (proj_mem U ψ),← proj_symm U ψ,inner_self_eq_norm_sq_to_K]
  simp [proj_self (proj_mem U ψ),sq]

theorem ray_compl (hs : H.IsSymmetric) (ψ : Wave X) :
    rayleigh H (proj (LinearMap.ker H)ᗮ ψ) = rayleigh H ψ := by
  have hz := LinearMap.mem_ker.mp (proj_mem (LinearMap.ker H) ψ)
  rw [proj_compl,rayleigh,map_sub,hz,sub_zero,inner_sub_left,← hs (proj _ ψ) ψ,hz,inner_zero_left,sub_zero]
  rfl

theorem spectral_local [DecidableEq X] {t : Finset X} {B : ℝ}
    (h : Local t B H) (ha : H.IsSymmetric) (hp : ∀ ψ, 0 ≤ rayleigh H ψ)
    (ht : t.card ≤ 2^252) (hb : B ≤ 2^260) (ho : ψ ∈ (LinearMap.ker H)ᗮ) :
    ‖ψ‖^2 ≤ K₀ * rayleigh H ψ := by
  rw [← one_mul (‖ψ‖^2)]
  apply spectral ha
  intro z φ he hn hi
  apply h.minimum ha ht hb he hn
  refine (eigen_nonneg hp he hn).lt_of_ne ?_
  intro hz
  subst z
  exact hi ((Submodule.mem_orthogonal _ _).mp ho φ (LinearMap.mem_ker.mpr (by simpa using he)))

theorem Local.dominate [DecidableEq X] {t : Finset X} {B : ℝ}
    (h : Local t B H) (ha : H.IsSymmetric) (hp : ∀ ψ, 0 ≤ rayleigh H ψ)
    (ht : t.card ≤ 2^252) (hb : B ≤ 2^260) {A : Op X}
    (hc : ∀ u, ‖A u‖ ≤ ‖u‖) (hk : ∀ u, H u = 0 → A u = 0) (ψ : Wave X) :
    ‖A ψ‖^2 ≤ K₀ * rayleigh H ψ := by
  let U := LinearMap.ker H
  have he : A (proj Uᗮ ψ) = A ψ := by
    rw [proj_compl,map_sub,hk _ (LinearMap.mem_ker.mp (proj_mem U ψ)),sub_zero]
  have hh := spectral_local h ha hp ht hb (proj_mem Uᗮ ψ)
  rw [ray_compl ha] at hh
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hc _) _).trans hh

end Kagome.Gap

namespace Kagome.Gap

/-! Diagonal events and unnormalised measurement weights. -/

abbrev Event (X : Type) := Finset X → Prop

variable {X I : Type} [Fintype X] {ψ : Wave X} {Y Z : Event X}

def select (Y : Event X) : Op X where
  toFun ψ := WithLp.toLp 2 fun s => if Y s then ψ s else 0
  map_add' := by intros; apply PiLp.ext; intro s; simp; split <;> simp
  map_smul' := by intros; apply PiLp.ext; intro s; simp

omit [Fintype X] in
theorem select_apply (Y : Event X) (ψ : Wave X) (s : Finset X) :
    select Y ψ s = if Y s then ψ s else 0 := rfl

def weight (ψ : Wave X) (Y : Event X) : ℝ := ∑ s, if Y s then ‖ψ s‖^2 else 0

theorem weight_filter (ψ : Wave X) (Y : Event X) :
    weight ψ Y = ∑ s ∈ univ.filter Y, ‖ψ s‖^2 := (sum_filter _ _).symm

theorem weight_pos (ψ : Wave X) (Y : Event X) : 0 ≤ weight ψ Y := by
  rw [weight_filter]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem weight_mono (ψ : Wave X) (h : ∀ s, Y s → Z s) : weight ψ Y ≤ weight ψ Z := by
  rw [weight_filter,weight_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun s hs =>
    mem_filter.mpr ⟨mem_univ _,h s (mem_filter.mp hs).2⟩) (fun _ _ _ => sq_nonneg _)

theorem wave_mass (ψ : Wave X) : ‖ψ‖^2 = ∑ s, ‖ψ s‖^2 := by
  rw [← @ray_one X _ ψ,rayleigh,one_apply_eq_self,PiLp.inner_apply,Complex.re_sum]
  simp [inner_self_eq_norm_sq_to_K,sq]

theorem weight_all (ψ : Wave X) : weight ψ (fun _ => True) = ‖ψ‖^2 := by
  rw [wave_mass];simp [weight]

theorem weight_le (ψ : Wave X) (Y : Event X) : weight ψ Y ≤ ‖ψ‖^2 :=
  (weight_mono ψ (Z := fun _ => True) (fun _ _ => trivial)).trans_eq (weight_all ψ)

theorem select_mass (ψ : Wave X) (Y : Event X) : ‖select Y ψ‖^2 = weight ψ Y := by
  rw [wave_mass]
  apply sum_congr rfl
  intro s _
  rw [select_apply]
  split <;> simp

theorem select_contract (Y : Event X) (ψ : Wave X) : ‖select Y ψ‖ ≤ ‖ψ‖ := by
  have h := weight_le ψ Y
  rw [← select_mass] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem select_symm (Y : Event X) : (select Y).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro s _
  rw [select_apply,select_apply]
  split <;> simp

theorem ray_select (ψ : Wave X) (Y : Event X) : rayleigh (select Y) ψ = weight ψ Y := by
  rw [rayleigh,PiLp.inner_apply,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  rw [select_apply]
  split <;> simp [inner_self_eq_norm_sq_to_K,sq]

theorem weight_zero : weight ψ Y = 0 ↔ ∀ s, ψ s ≠ 0 → ¬ Y s := by
  rw [weight_filter,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [mem_filter,mem_univ,true_and,sq_eq_zero_iff,norm_eq_zero]
  exact forall_congr' fun _ => not_imp_not.symm

theorem weight_select (ψ : Wave X) (Y Z : Event X) :
    weight (select Z ψ) Y = weight ψ (fun s => Y s ∧ Z s) := by
  unfold weight
  apply sum_congr rfl
  intro s _
  by_cases h : Y s <;> by_cases g : Z s <;> simp [select_apply,h,g]

theorem weight_cover {u : Finset I} (ψ : Wave X) {E : I → Event X}
    (h : ∀ s, Y s → ∃ i ∈ u, E i s) : weight ψ Y ≤ ∑ i ∈ u, weight ψ (E i) := by
  unfold weight
  rw [sum_comm (s := u)]
  apply sum_le_sum
  intro s _
  have hp (i : I) (_ : i ∈ u) : 0 ≤ if E i s then ‖ψ s‖^2 else 0 := by split <;> positivity
  split
  next hY =>
    obtain ⟨i,hi,he⟩ := h s hY
    exact (ite_eq_left he).symm.trans_le (single_le_sum hp hi)
  · exact sum_nonneg hp

theorem weight_or (ψ : Wave X) (Y Z : Event X) :
    weight ψ (fun s => Y s ∨ Z s) ≤ weight ψ Y + weight ψ Z := by
  unfold weight
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases h : Y s <;> by_cases g : Z s <;> simp [h,g]

theorem weight_disjoint {u : Finset I} (ψ : Wave X) {E : I → Event X}
    (h : ∀ i ∈ u, ∀ j ∈ u, ∀ s, E i s → E j s → i = j) :
    ∑ i ∈ u, weight ψ (E i) ≤ ‖ψ‖^2 := by
  unfold weight
  rw [sum_comm,wave_mass]
  apply sum_le_sum
  intro s _
  by_cases he : ∃ i ∈ u, E i s
  · obtain ⟨i,hi,hY⟩ := he
    rw [sum_eq_single_of_mem i hi,ite_eq_left hY]
    intro j hj hn
    exact ite_eq_right fun g => hn (h j hj i hi s g hY)
  · push Not at he
    simp [sum_eq_zero (s := u) (f := fun i => if E i s then ‖ψ s‖^2 else 0)
      (fun i hi => ite_eq_right (he i hi))]

end Kagome.Gap

namespace Kagome.Gap

/-! A local penalty is a diagonal test plus any selected set of
incidence squares. All its matrix elements are bounded integers. -/

variable {X : Type} [DecidableEq X] [Fintype X] {i j : X} {t : Finset X}
  {n : ℕ} {u : Finset (Vertex n)} {Y : Event (Site n)}

omit [Fintype X] in
theorem Local.diagonal (t : Finset X) (Y : Event X) : Local t 1 (select Y) := by
  constructor
  · intro s r
    rw [select_apply,ket_apply]
    split
    · split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
  · intro s r
    rw [select_apply,ket_apply]
    split_ifs <;> simp
  · intro s r h
    by_cases g : s = r
    · rw [g]
    · simp [select_apply,g] at h

theorem hop_value (i j : X) (s r : Finset X) :
    (cre i * ann j) (ket r) s = 0 ∨ (cre i * ann j) (ket r) s = 1 := by
  rw [mul_apply_eq_comp,cre_apply,ann_apply,ket_apply]
  split_ifs <;> simp

theorem Local.hop (hi : i ∈ t) (hj : j ∈ t) : Local t 1 (cre i * ann j) := by
  constructor
  · intro s r
    rcases hop_value i j s r with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  · intro s r
    rcases hop_value i j s r with h|h <;> rw [h] <;> simp
  · intro s r h
    rw [mul_apply_eq_comp,cre_apply,ann_apply,ket_apply] at h
    split at h <;> [skip; contradiction]
    split at h <;> [contradiction; skip]
    split at h <;> [skip; contradiction]
    next he =>
      rw [← he]
      ext x
      by_cases hx : x ∈ t
      · simp [hx]
      · have hx₁ : x ≠ i := fun e => hx (e ▸ hi)
        have hx₂ : x ≠ j := fun e => hx (e ▸ hj)
        simp [hx₁,hx₂]

def Supported (w : Finset (Site n)) (u : Finset (Vertex n)) :=
  ∀ v ∈ u, ∀ i, tri v i ∈ w

theorem Local.vertex {v : Vertex n} {w : Finset (Site n)} (h : ∀ i, tri v i ∈ w) :
    Local w 9 (Fv v) := by
  have g : Fv v = ∑ i, ∑ j, cre (tri v i) * ann (tri v j) := by
    rw [Fv_eq,incidence,map_sum,Finset.sum_mul]
    simp only [cre,Finset.mul_sum]
  rw [g]
  have r := Local.sum (u := (univ : Finset (Fin 3))) (fun i _ =>
    Local.sum (u := (univ : Finset (Fin 3))) fun j _ => Local.hop (h i) (h j))
  norm_num at r
  exact r

def penalty (Y : Event (Site n)) (u : Finset (Vertex n)) := select Y + ∑ v ∈ u, Fv v

def energy (ψ : Wave (Site n)) (u : Finset (Vertex n)) := ∑ v ∈ u, ‖incidence v ψ‖^2

theorem energy_nonneg (ψ : Wave (Site n)) (u : Finset (Vertex n)) : 0 ≤ energy ψ u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem penalty_local {w : Finset (Site n)} (hw : Supported w u) :
    Local w (1 + u.card * 9) (penalty Y u) :=
  (Local.diagonal w Y).add (Local.sum fun v hv => Local.vertex (hw v hv))

theorem penalty_symm (Y : Event (Site n)) (u : Finset (Vertex n)) :
    (penalty Y u).IsSymmetric := by
  refine (select_symm Y).add (symm_sum ?_)
  intro v x y
  rw [Fv_eq,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

theorem ray_penalty (Y : Event (Site n)) (u : Finset (Vertex n)) (ψ : Wave (Site n)) :
    rayleigh (penalty Y u) ψ = weight ψ Y + energy ψ u := by
  simp only [penalty,ray_add,ray_select,ray_sum,Fv_form,energy]

theorem penalty_nonneg (ψ : Wave (Site n)) : 0 ≤ rayleigh (penalty Y u) ψ := by
  rw [ray_penalty]
  exact add_nonneg (weight_pos _ _) (energy_nonneg _ _)

theorem penalty_ker {ψ : Wave (Site n)} (h : penalty Y u ψ = 0) :
    (∀ s, ψ s ≠ 0 → ¬ Y s) ∧ ∀ v ∈ u, incidence v ψ = 0 := by
  have he : weight ψ Y + energy ψ u = 0 := by
    rw [← ray_penalty,rayleigh,h]; simp
  have h₁ := weight_pos ψ Y
  have h₂ := energy_nonneg ψ u
  refine ⟨weight_zero.mp (by linarith),?_⟩
  have ht : energy ψ u = 0 := by linarith
  rw [energy,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at ht
  simpa using ht

theorem compare_local {w : Finset (Site n)} (hw : Supported w u)
    (ht : w.card ≤ 2^252) (hu : u.card ≤ 2^252) {A : Op (Site n)}
    (hc : ∀ φ, ‖A φ‖ ≤ ‖φ‖)
    (hk : ∀ φ : Wave (Site n), (∀ s, φ s ≠ 0 → ¬ Y s) → (∀ v ∈ u, incidence v φ = 0) → A φ = 0)
    (ψ : Wave (Site n)) :
    ‖A ψ‖^2 ≤ K₀ * (weight ψ Y + energy ψ u) := by
  rw [← ray_penalty]
  refine (penalty_local hw).dominate (penalty_symm Y _) penalty_nonneg ht ?_ hc
    (fun φ h => hk φ (penalty_ker h).1 (penalty_ker h).2) ψ
  exact_mod_cast (show 1 + u.card*9 ≤ 2^260 by omega)

end Kagome.Gap

namespace Kagome.Gap

/-! Locality of orthogonal projections. A reducing subspace has a
commuting projection. Commutation with number projections also gives
a pointwise support statement for the occupation basis. -/

abbrev Space (X : Type) := Submodule ℂ (Wave X)

variable {X : Type} [Fintype X] {U V : Space X} {A B : Op X} {ψ : Wave X}

def Stable (A : Op X) (U : Space X) := ∀ ⦃ψ⦄, ψ ∈ U → A ψ ∈ U

omit [Fintype X] in
theorem stable_sum {I : Type} {S : I → Space X} (h : ∀ i, Stable A (S i)) :
    Stable A (⨆ i, S i) := by
  intro ψ hψ
  exact Submodule.iSup_induction S (motive := fun u => A u ∈ ⨆ i, S i) hψ
    (fun i _ hi => le_iSup S i (h i hi)) (by simp)
    (fun _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)

theorem proj_zero (h : ψ ∈ Uᗮ) : proj U ψ = 0 := by
  have hh := proj_self h
  rw [proj_compl] at hh
  exact sub_eq_self.mp hh

theorem Stable.orth (h : Stable B U)
    (he : ∀ x y, inner ℂ (B x) y = inner ℂ x (A y)) : Stable A Uᗮ := by
  intro u hu
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [← he]
  exact (Submodule.mem_orthogonal _ _).mp hu _ (h hv)

theorem Stable.comm (h : Stable A U) (ho : Stable A Uᗮ) :
    Commute A (proj U) := by
  apply LinearMap.ext
  intro ψ
  have hz := proj_zero (ho (proj_mem Uᗮ ψ))
  rw [proj_compl,map_sub,map_sub,proj_self (h (proj_mem U ψ)),sub_eq_zero] at hz
  exact hz.symm

theorem Stable.symm_comm (h : Stable A U) (hs : A.IsSymmetric) :
    Commute A (proj U) := h.comm (h.orth hs)

omit [Fintype X] in
theorem swap (h : Commute A B) (u : Wave X) : A (B u) = B (A u) :=
  LinearMap.congr_fun h.eq u

theorem comm_stable (h : Commute A (proj U)) : Stable A U := by
  intro ψ hp
  rw [← proj_self hp,swap h]
  exact proj_mem _ _

variable [DecidableEq X] {e f : X} {s : Finset X}

def FreeAt (A : Op X) (e : X) := Commute A (ann e) ∧ Commute A (cre e)

theorem FreeAt.occ (h : FreeAt A e) : Commute A (Kagome.occ e) := h.2.mul_right h.1

theorem FreeAt.adjoint (h : FreeAt A e) : FreeAt (LinearMap.adjoint A) e := by
  have hh {B : Op X} (hc : Commute A B) :
      Commute (LinearMap.adjoint A) (LinearMap.adjoint B) := by
    have hg := congrArg (fun T : Op X => LinearMap.adjoint T)
      (show B.comp A = A.comp B from hc.symm.eq)
    rw [LinearMap.adjoint_comp,LinearMap.adjoint_comp] at hg
    exact hg
  exact ⟨by simpa only [cre,LinearMap.adjoint_adjoint] using hh h.2,hh h.1⟩

theorem free_ann (h : e ≠ f) : FreeAt (ann e) f := ⟨ann_comm _ _,ann_cre h⟩

theorem free_cre (h : e ≠ f) : FreeAt (cre e) f := (free_ann h).adjoint

theorem free_proj (he : Stable (ann e) U) (hc : Stable (cre e) U) : FreeAt (proj U) e :=
  ⟨(he.comm (hc.orth (fun _ _ => LinearMap.adjoint_inner_left _ _ _))).symm,
   (hc.comm (he.orth (fun _ _ => (LinearMap.adjoint_inner_right _ _ _).symm))).symm⟩

theorem occ_ket (e : X) (s : Finset X) : occ e (ket s) = if e ∈ s then ket s else 0 := by
  apply PiLp.ext
  intro r
  by_cases he : e ∈ s <;> by_cases hr : r = s <;> simp [hr,he,occ_apply]

theorem lift_support (h : A ψ s ≠ 0) :
    ∃ r, ψ r ≠ 0 ∧ ∀ e, Commute A (occ e) → (e ∈ r ↔ e ∈ s) := by
  rw [action_formula] at h
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero h
  have hh := left_ne_zero_of_mul hr
  refine ⟨r,right_ne_zero_of_mul hr,?_⟩
  intro e he
  have hx := congrArg (fun u : Wave X => u s) (swap he (ket r))
  by_cases h₁ : e ∈ r <;> by_cases h₂ : e ∈ s <;>
    simp [occ_ket,occ_apply,h₁,h₂,hh,Ne.symm hh] at hx ⊢

end Kagome.Gap

namespace Kagome

/-! Local spin algebra on the full down-spin basis. -/

variable {X : Type} [Fintype X] [DecidableEq X] {e f : X}

theorem flip_back (e : X) : ann e * cre e = 1 - occ e := by
  ext ψ s
  by_cases he : e ∈ s <;> simp [ann_apply,cre_apply,occ_apply,he]

theorem cre_sq (e : X) : cre e * cre e = 0 := by
  ext ψ s
  simp [cre_apply]

theorem y_formula (e : X) : sy e = (-Complex.I/2) • (ann e - cre e) := by
  rw [sy,mul_inv,Complex.inv_I,div_eq_mul_inv]

theorem pauli_square (e : X) :
    sx e * sx e = (4:ℂ)⁻¹ • (1 : Op X) ∧
    sy e * sy e = (4:ℂ)⁻¹ • (1 : Op X) ∧
    sz e * sz e = (4:ℂ)⁻¹ • (1 : Op X) := by
  have ho : occ e * occ e = occ e := by
    ext ψ s
    by_cases h : e ∈ s <;> simp [occ_apply,h]
  have hi : -Complex.I / 2 * (-Complex.I / 2) = -(4:ℂ)⁻¹ := by
    rw [div_mul_div_comm,neg_mul_neg,Complex.I_mul_I]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [sx,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [mul_add,add_mul,ann_sq,cre_sq,flip_back,← show occ e = cre e * ann e from rfl]
    module
  · rw [y_formula,smul_mul_assoc,mul_smul_comm,smul_smul,hi]
    simp only [mul_sub,sub_mul,ann_sq,cre_sq,flip_back,← show occ e = cre e * ann e from rfl]
    module
  · simp only [sz,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,ho]
    module

theorem pauli_bracket (e : X) :
    sx e * sy e - sy e * sx e = Complex.I • sz e ∧
    sy e * sz e - sz e * sy e = Complex.I • sx e ∧
    sz e * sx e - sx e * sz e = Complex.I • sy e := by
  have ha : ann e * occ e = ann e := by
    rw [occ,← mul_assoc,flip_back,sub_mul,one_mul,occ,mul_assoc,ann_sq,mul_zero,sub_zero]
  have hb : occ e * ann e = 0 := by rw [occ,mul_assoc,ann_sq,mul_zero]
  have hc : occ e * cre e = cre e := by
    rw [occ,mul_assoc,flip_back,mul_sub,mul_one,occ,← mul_assoc,cre_sq,zero_mul,sub_zero]
  have hd : cre e * occ e = 0 := by rw [occ,← mul_assoc,cre_sq,zero_mul]
  have hi : Complex.I * (-Complex.I/2) = (2:ℂ)⁻¹ := by
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_div]
  rw [y_formula,smul_smul,hi]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [sz,sx,smul_mul_assoc,mul_smul_comm,mul_sub,sub_mul,add_mul,mul_add,
      ann_sq,cre_sq,flip_back,one_mul,mul_one,ha,hb,hc,hd,← show occ e = cre e * ann e from rfl] <;>
    module

theorem spin_symm (e : X) :
    (sx e).IsSymmetric ∧ (sy e).IsSymmetric ∧ (sz e).IsSymmetric := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [sx,cre,LinearMap.smul_apply,LinearMap.add_apply,inner_smul_left,inner_smul_right,
      inner_add_right,inner_add_left,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right,
      map_inv₀,map_ofNat,add_comm]
  · intro x y
    simp only [y_formula,cre,LinearMap.smul_apply,LinearMap.sub_apply,inner_smul_left,
      inner_smul_right,inner_sub_right,inner_sub_left,LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right,map_neg,map_div₀,map_ofNat,Complex.conj_I]
    ring
  · have h₁ : LinearMap.IsSymmetric (1 : Op X) := fun _ _ => rfl
    exact (h₁.smul (by rw [map_inv₀,map_ofNat])).sub (LinearMap.isSymmetric_adjoint_mul_self _)

theorem comm_at {A B : Op X} (hf : Gap.FreeAt A f) (hb : B ∈ ({sx f, sy f, sz f} : Set (Op X))) :
    Commute A B := by
  rcases hb with rfl|rfl|hb
  · exact (hf.1.add_right hf.2).smul_right _
  · exact (hf.1.sub_right hf.2).smul_right _
  rw [Set.mem_singleton_iff.mp hb]
  exact ((Commute.one_right _).smul_right _).sub_right hf.occ

theorem spin_commute (he : e ≠ f) (A B : Op X)
    (ha : A ∈ ({sx e,sy e,sz e} : Set (Op X))) (hb : B ∈ ({sx f,sy f,sz f} : Set (Op X))) :
    Commute A B :=
  comm_at ⟨(comm_at (Gap.free_ann he.symm) ha).symm,(comm_at (Gap.free_cre he.symm) ha).symm⟩ hb

theorem full_dimension (n : ℕ) : Module.finrank ℂ (Wave (Site n)) = 2 ^ vol n := by
  rw [finrank_euclideanSpace,Fintype.card_finset,card_site]

theorem coordination {n : ℕ} (e : Site n) :
    (univ.filter fun p : Vertex n × Fin 3 =>
      tri p.1 p.2 = e ∨ tri p.1 (p.2+1) = e).card = 4 := by
  let t (f : Site n) := if f = e then (1 : ℕ) else 0
  have hh (v : Vertex n) (i : Fin 3) :
      (if tri v i = e ∨ tri v (i+1) = e then (1:ℕ) else 0) =
        t (tri v i) + t (tri v (i+1)) := by
    have hn := diff_sites v i
    unfold t
    by_cases h : tri v i = e
    · rw [h] at hn ⊢
      simp [hn.symm]
    simp [h]
  have hsum (v : Vertex n) :
      ∑ i : Fin 3, t (tri v (i+1)) = ∑ i, t (tri v i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin 3)) (fun i => t (tri v i))
  rw [card_filter,Fintype.sum_prod_type]
  simp_rw [hh,sum_add_distrib,hsum,sum_tri]
  simp [t]

end Kagome
