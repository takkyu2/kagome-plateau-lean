module

public import Kagome.Thresholds

/-!
# The bottom of the neutral sector

A family of ring variations gives a nonzero vector orthogonal to all
three crystals with Rayleigh quotient one half relative to the crystal
energy. Compare the lowest neutral eigenvalue with the charged bounds.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Neutral

open Gap Fold

/-! A diagonal variation in a single crystal, leaving the particle
number and the no-adjacent-pair constraint intact. -/

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

def diagonal (d : X → ℂ) : Op X := ∑ e, d e • occ e

theorem diagonal_apply (d : X → ℂ) (u : Wave X) (s : Finset X) :
    diagonal d u s = (∑ e ∈ s, d e) * u s := by
  simp only [diagonal,LinearMap.sum_apply,wave_sum,LinearMap.smul_apply,PiLp.smul_apply,
    smul_eq_mul,occ_apply,mul_ite,mul_zero]
  rw [sum_ite_mem _ _ (fun e => d e * u s),univ_inter,sum_mul]

theorem diagonal_occ (d : X → ℂ) (e : X) : Commute (diagonal d) (occ e) :=
  Commute.sum_left _ _ _ fun f _ => (show Commute (occ f) (occ e) from occ_comm _ _).smul_left _

theorem diagonal_ann (d : X → ℂ) (e : X) (u : Wave X) :
    ann e (diagonal d u) = diagonal d (ann e u) + d e • ann e u := by
  apply PiLp.ext
  intro s
  by_cases h : e ∈ s
  · simp [diagonal_apply,h]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,diagonal_apply,ann_out h,
    sum_insert h]
  ring

theorem diagonal_ann_pair (d : X → ℂ) (e f : X) (u : Wave X) (h : ann e u + ann f u = 0) :
    ann e (diagonal d u) + ann f (diagonal d u) = (d e - d f) • ann e u := by
  rw [diagonal_ann,diagonal_ann,eq_neg_of_add_eq_zero_right h,map_neg,smul_neg,sub_smul]
  abel

def vary (d : Site n → ℂ) := diagonal d (crystal n 0)

theorem varied_number (d : Site n → ℂ) :
    number _ (vary d) = (filled n:ℂ) • vary d := by
  have hh : Commute (diagonal d) (number _) :=
    Commute.sum_right _ _ _ fun e _ => diagonal_occ d e
  rw [vary,← swap hh,crystal_eq,tile_number,card_palette,map_smul]

theorem varied_pair (d : Site n → ℂ) (v : Vertex n) : Wv v (vary d) = 0 := by
  have hc (e f : Site n) : Commute (diagonal d) (together e f) :=
    (diagonal_occ d e).mul_right (diagonal_occ d f)
  have hw : Commute (diagonal d) (Wv v) :=
    ((hc _ _).add_right (hc _ _)).add_right (hc _ _)
  have he : Wv v (crystal n 0) = 0 := by
    apply localW_zero (diff_sites v 0) (diff_sites v 1) (Ne.symm (diff_sites v 2))
    change rayleigh (Fv v) (crystal n 0) = 0
    rw [Fv_form,crystal_eq,incidence_tile,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [vary,← swap hw,he,map_zero]

theorem vacant {e : Site n} (hc : color e.1 = 1) : ann e (crystal n 0) = 0 := by
  rw [crystal_eq,ann_tile,ite_eq_right]
  simp [touches,hc,show (1:Color)+1 ≠ 0 by decide]

theorem paired {v : Vertex n} {i : Fin 3} (hi : color (tri v i).1 = 0) :
    ann (tri v i) (crystal n 0) + ann (tri v (i+2)) (crystal n 0) = 0 := by
  have he : incidence v (crystal n 0) = 0 := by rw [crystal_eq,incidence_tile]
  rwa [turn v i,vacant (e := tri v (i+1)) (by rw [tri_next,hi,zero_add]),add_zero] at he

theorem occupied {e : Site n} (hc : color e.1 = 0) : ann e (crystal n 0) ≠ 0 := by
  have he : owner 0 e = e.1 := ite_eq_left hc
  rw [crystal_eq,ann_tile,ite_eq_left ⟨Or.inl hc,mem_palette.mpr (he ▸ hc)⟩]
  exact smul_ne_zero (by split <;> simp) (tile_ne (erase_subset _ _))

theorem varied_incidence (d : Site n → ℂ) {v : Vertex n} {i : Fin 3}
    (hi : color (tri v i).1 = 0) :
    incidence v (vary d) = (d (tri v i) - d (tri v (i+2))) • ann (tri v i) (crystal n 0) := by
  have he := vacant (e := tri v (i+1)) (by rw [tri_next,hi,zero_add])
  rw [turn v i,vary,diagonal_ann_pair _ _ _ _ (paired hi),diagonal_ann,he,map_zero,
    smul_zero,add_zero,add_zero]

theorem varied_empty (d : Site n → ℂ) {e : Site n} (hc : color e.1 = 1) :
    ann e (vary d) = 0 := by
  rw [vary,diagonal_ann,vacant hc,map_zero,smul_zero,add_zero]

end Kagome.Neutral

namespace Kagome.Neutral

open Gap Fold

/-! The ring mode with equal amplitudes on opposite edges. The
three direction amplitudes sum to zero. A different weight may be
assigned to every occupied ring. -/

variable {n : ℕ}

def amplitude (i : Fin 3) : ℂ := if i = 0 then 1 else if i = 1 then 0 else -1

def coeff (w : Face n → ℂ) (e : Site n) : ℂ :=
  if color e.1 = 0 then w e.1 * amplitude e.2 else -w (tip e) * amplitude e.2

def prev (b : Bool) (i : Fin 3) := if b then i+1 else i+2

def share (w : Face n → ℂ) (b : Bool) (e : Site n) : ℂ :=
  if color e.1 = 0 then w e.1 * (amplitude e.2 + amplitude (prev b e.2))
  else -w (tip e) * (amplitude e.2 + amplitude (prev (!b) e.2))

theorem add_share (w : Face n → ℂ) (e : Site n) :
    share w true e + share w false e = coeff w e := by
  have he : amplitude e.2 + amplitude (e.2+1) + amplitude (e.2+2) = 0 := by
    generalize e.2 = i
    fin_cases i <;> norm_num [amplitude,Fin.reduceFinMk]
  unfold share coeff prev
  split <;> simp only [Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] <;>
    rw [eq_neg_of_add_eq_zero_right he] <;> ring

theorem share_pair (w : Face n → ℂ) {v : Vertex n} {i : Fin 3} (hi : color (tri v i).1 = 0) :
    share w v.2 (tri v i) = coeff w (tri v i) - coeff w (tri v (i+2)) ∧
    share w v.2 (tri v (i+2)) = -share w v.2 (tri v i) := by
  have ht : tip (tri v (i+2)) = (tri v i).1 := by
    rw [tri_tip,show i+2+1=i from (by decide : ∀ j : Fin 3, j+2+1=j) i]
  have hn : color (tri v (i+2)).1 ≠ 0 := by
    have hh := color_ne (tri v (i+2))
    rwa [ht,hi,ne_comm] at hh
  have hj : prev v.2 (tri v i).2 = (tri v (i+2)).2 ∧
      prev (!v.2) (tri v (i+2)).2 = (tri v i).2 := by
    simp only [tri_order]
    exact (show ∀ b i, prev b (order b i) = order b (i+2) ∧
      prev (!b) (order b (i+2)) = order b i by decide) _ _
  simp only [share,coeff,hi,ite_true,ite_eq_right hn,ht,hj.1,hj.2]
  constructor <;> ring

def piece (w : Face n → ℂ) (b : Bool) (e : Site n) :=
  inner ℂ (ann e (vary (coeff w))) (share w b e • ann e (crystal n 0))

theorem triangle (w : Face n → ℂ) (v : Vertex n) :
    inner ℂ (incidence v (vary (coeff w))) (incidence v (vary (coeff w))) =
      ∑ i, piece w v.2 (tri v i) := by
  obtain ⟨i,hi⟩ := tri_color v 0
  obtain ⟨h₁,h₂⟩ := share_pair w hi
  have he := varied_empty (coeff w) (e := tri v (i+1)) (by rw [tri_next,hi,zero_add])
  have hp := eq_neg_of_add_eq_zero_right (paired hi)
  conv_lhs => rhs; rw [varied_incidence _ hi,← h₁]
  rw [turn v i,he,add_zero,inner_add_left]
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => piece w v.2 (tri v j)), Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft,add_zero,piece,he,inner_zero_left,h₂,hp,neg_smul,smul_neg,neg_neg]

theorem ring_incidence (w : Face n → ℂ) :
    rayleigh (F n) (vary (coeff w)) = ‖vary (coeff w)‖^2 := by
  let u := vary (coeff w)
  have hb (b : Bool) :
      ∑ x : Face n, ∑ i, piece w b (tri (x,b) i) = ∑ e, piece w b e := by
    have h := Equiv.sum_comp (Equiv.ofBijective _ (tri_bij (n := n) b)) (piece w b)
    rw [Fintype.sum_prod_type] at h
    exact h
  have ht (e : Site n) : piece w true e + piece w false e =
      inner ℂ u (coeff w e • occ e (crystal n 0)) := by
    rw [piece,piece,← inner_add_right,← add_smul,add_share,inner_smul_right,inner_smul_right,
      occ,cre,mul_apply_eq_comp,LinearMap.adjoint_inner_right]
  have hs : (∑ v, ∑ i, piece w v.2 (tri v i)) = inner ℂ u u := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,sum_add_distrib,hb]
    rw [← sum_add_distrib]
    conv_rhs => rhs; unfold u vary diagonal; rw [LinearMap.sum_apply]
    simp only [ht,inner_sum,LinearMap.smul_apply]
  have hh := congrArg Complex.re hs
  simp only [← triangle,Complex.re_sum,inner_self_eq_norm_sq_to_K] at hh
  rw [F_form]
  simpa [u,sq] using hh

theorem ring_cost (w : Face n → ℂ) (Δ : ℝ) :
    rayleigh (cost n Δ) (vary (coeff w)) = 1/2 * ‖vary (coeff w)‖^2 := by
  rw [ray_cost,ring_incidence]
  have hw : W n (vary (coeff w)) = 0 := by
    simp [W,LinearMap.sum_apply,varied_pair]
  simp [rayleigh,hw]

theorem ring_nonzero (w : Face n → ℂ) (x : Face n) (hx : color x = 0) (hw : w x ≠ 0) :
    vary (coeff w) ≠ 0 := by
  let v : Vertex n := (x,true)
  have hi : color (tri v 0).1 = 0 := hx
  have hh : share w v.2 (tri v 0) = w x := by
    simp [share,v,tri,hx,prev,amplitude]
  have he := varied_incidence (coeff w) hi
  rw [← (share_pair w hi).1,hh] at he
  intro hz
  rw [hz,map_zero] at he
  exact smul_ne_zero hw (occupied hi) he.symm

end Kagome.Neutral

namespace Kagome.Neutral

open Gap Fold

/-! There are more independent rings than crystal directions, so
a nonzero linear combination can be chosen normal to all three. -/

variable {n : ℕ}

abbrev Weights (n : ℕ) := ↥(palette n 0) → ℂ

def extend (w : Weights n) (x : Face n) : ℂ :=
  if h : x ∈ palette n 0 then w ⟨x,h⟩ else 0

def realize (n : ℕ) : Weights n →ₗ[ℂ] Wave (Site n) where
  toFun w := vary (coeff (extend w))
  map_add' w t := by
    have he (x : Face n) : extend (w+t) x = extend w x + extend t x := by
      unfold extend
      split <;> simp
    have hc (e : Site n) : coeff (extend (w+t)) e = coeff (extend w) e + coeff (extend t) e := by
      simp only [coeff,he]
      split <;> ring
    simp [vary,diagonal,hc,add_smul,sum_add_distrib]
  map_smul' z w := by
    have he (x : Face n) : extend (z • w) x = z * extend w x := by
      unfold extend
      split <;> simp
    have hc (e : Site n) : coeff (extend (z • w)) e = z * coeff (extend w) e := by
      simp only [coeff,he]
      split <;> ring
    simp only [vary,diagonal,hc,mul_smul,← Finset.smul_sum,LinearMap.smul_apply,
      RingHom.id_apply]

theorem realized_nonzero {w : Weights n} (hw : w ≠ 0) : realize n w ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hw
  apply ring_nonzero (extend w) x.val (mem_palette.mp x.property)
  simpa [extend,x.property] using hx

theorem trial (n : ℕ) (Δ : ℝ) :
    ∃ u : Wave (Site n), u ≠ 0 ∧ u ∈ (crystals n)ᗮ ∧ number _ u = (filled n:ℂ) • u ∧
      rayleigh (cost n Δ) u = 1/2 * ‖u‖^2 := by
  let R := ((proj (crystals n)).comp (realize n)).codRestrict (crystals n)
    (fun x => proj_mem _ _)
  have hr : LinearMap.ker R ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [dim_crystals,Module.finrank_pi,Fintype.card_coe,card_palette]
    have := filled_lb n
    omega
  obtain ⟨w,hw,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  refine ⟨realize n w,realized_nonzero hne,?_,varied_number _,ring_cost _ _⟩
  have he : proj (crystals n) (realize n w) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
  have ht := proj_mem (crystals n)ᗮ (realize n w)
  rwa [proj_compl,he,sub_zero] at ht

end Kagome.Neutral

namespace Kagome.Neutral

open Gap Fold

/-! The neutral minimum is a genuine excitation energy and has
bounds independent of the volume and field. -/

variable {n : ℕ} {Δ h z : ℝ} {u : Wave (Site n)}

def space (n : ℕ) := (crystals n)ᗮ ⊓ Module.End.eigenspace (number _) (filled n:ℂ)

theorem mem_space : u ∈ space n ↔ u ∈ (crystals n)ᗮ ∧ number _ u = (filled n:ℂ) • u := by
  rw [space,Submodule.mem_inf,Module.End.mem_eigenspace_iff]

theorem stable_space (n : ℕ) (Δ : ℝ) : Stable (cost n Δ) (space n) := by
  have hc : Stable (cost n Δ) (crystals n) := by
    intro ψ hψ
    rw [cost_zero Δ (crystal_kernel hψ)]
    exact Submodule.zero_mem _
  intro ψ hψ
  obtain ⟨ho,hn⟩ := mem_space.mp hψ
  refine mem_space.mpr ⟨hc.orth (cost_symmetric n Δ) ho,?_⟩
  have hh := sector_number (filled n) (cost n Δ ψ)
  rwa [swap (cost_sector _ _ _),sector_eq,Jet.fixed_component hn] at hh

theorem neutral_energy (hu : u ∈ space n) (Δ h : ℝ) :
    rayleigh (ham n Δ h) u = line n Δ h * ‖u‖^2 + rayleigh (cost n Δ) u := by
  rw [sector_field (mem_space.mp hu).2,sub_self,mul_zero,zero_mul,sub_zero]

theorem neutral_level (hu : u ∈ space n) (he : u ∈ Level (cost n Δ) z) (h : ℝ) :
    u ∈ Level (ham n Δ h) (line n Δ h + z) := by
  rw [Level,Module.End.mem_eigenspace_iff,ham_expand,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,LinearMap.smul_apply,
    (mem_space.mp hu).2,Module.End.mem_eigenspace_iff.mp he,smul_smul,line]
  push_cast
  module

theorem minimum (n : ℕ) (hΔ : -(1/2) < Δ) :
    ∃ z : ℝ, neutralGap Δ ≤ z ∧ z ≤ 1/2 ∧
      (∀ h : ℝ, ∀ ψ ∈ space n, (line n Δ h + z) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ) ∧
      ∃ ψ ∈ space n, ψ ≠ 0 ∧ ∀ h : ℝ, ψ ∈ Level (ham n Δ h) (line n Δ h + z) := by
  obtain ⟨u,hp,ho,hn,hc⟩ := trial n Δ
  have hu := mem_space.mpr ⟨ho,hn⟩
  have hh := cost_symmetric n Δ
  obtain ⟨z,hz,ψ,hψ,hs,he⟩ := restricted_min hh ((stable_space n Δ).symm_comm hh) hp hu
  refine ⟨z,?_,?_,?_,ψ,hs,hψ,neutral_level hs he⟩
  · have ht := (estimates n).neutral hΔ (mem_space.mp hs).1 (mem_space.mp hs).2
    rw [ray_eigen he] at ht
    exact le_of_mul_le_mul_right ht (sq_pos_of_pos (norm_pos_iff.mpr hψ))
  · exact le_of_mul_le_mul_right ((hz u hu).trans_eq hc) (sq_pos_of_pos (norm_pos_iff.mpr hp))
  · intro h φ hφ
    rw [neutral_energy hφ,add_mul]
    exact add_le_add le_rfl (hz φ hφ)

theorem spectrum (n : ℕ) (hΔ : -(1/2) < Δ) :
    ∃ z : ℝ, neutralGap Δ ≤ z ∧ z ≤ 1/2 ∧
      (∀ h : ℝ, ∀ ψ ∈ (crystals n)ᗮ, number _ ψ = (filled n:ℂ) • ψ →
        (line n Δ h + z) * ‖ψ‖^2 ≤ rayleigh (ham n Δ h) ψ) ∧
      (∃ ψ : Wave (Site n), ψ ≠ 0 ∧ ψ ∈ (crystals n)ᗮ ∧ number _ ψ = (filled n:ℂ) • ψ ∧
        ∀ h : ℝ, ψ ∈ Level (ham n Δ h) (line n Δ h + z)) ∧
      (∀ h : ℝ, 0 < hs Δ - h → hs Δ - h ≤ finiteWidth n Δ / 2 →
        separation n Δ h = min (hs Δ - h) z) := by
  obtain ⟨t,ht,hu,hl,ψ,hψ,hp,he⟩ := minimum n hΔ
  obtain ⟨ho,hn⟩ := mem_space.mp hψ
  refine ⟨t,ht,hu,fun h φ ha hb => hl h φ (mem_space.mpr ⟨ha,hb⟩),⟨ψ,hp,ho,hn,he⟩,?_⟩
  intro h hm hc
  have hw : Witness n Δ h t := ⟨ψ,hp,ho,he h⟩
  obtain ⟨hb,hh⟩ := min_gap n hΔ h
  apply le_antisymm (le_min (separation_le n hΔ h) (hw.upper hb)) (hh.upper _)
  apply (crossing n hΔ).1.combine hΔ (le_min hm.le ((neutral_pos hΔ).le.trans ht))
    (min_le_left _ _) ((min_le_left _ _).trans (by linarith only [hc]))
  intro φ ha hg
  have hφ := mem_space.mpr ⟨ha,hg⟩
  have hx := hl h φ hφ
  rw [neutral_energy hφ,add_mul,add_le_add_iff_left] at hx
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hx

end Kagome.Neutral
