module

public import Kagome.ProjectionAngles

/-!
# A uniform spectral gap just below saturation

Combine the number and projection estimates and resolve by particle
number. The final section introduces the energy density measured from
the crystal line.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! Turn the two estimates into the full spectral inequality.
The neutral bound is field independent. -/

variable {n k : ℕ} {Δ h μ c : ℝ} {ψ : Wave (Site n)}

theorem open_field (hμ : 0 < μ) (ht : μ < g Δ / K) :
    0 < g Δ - μ*K ∧ 0 < gamma Δ μ := by
  have hp := sub_pos.mpr ((lt_div_iff₀ K_pos).mp ht)
  exact ⟨hp,mul_pos (inv_pos.mpr K_pos) (lt_min hp (mul_pos hμ eta_pos))⟩

theorem neutral_pos (hΔ : -(1/2) < Δ) : 0 < neutralGap Δ :=
  div_pos (mul_pos (g_pos hΔ) eta_pos) (mul_pos K_pos (add_pos K_pos eta_pos))

theorem Estimates.separate (e : Estimates n)
    (hm : 0 < hs Δ - h) (ht : hs Δ - h < g Δ / K) :
    ExcitationBound n Δ h (gamma Δ (hs Δ-h)) := by
  intro φ ho
  obtain ⟨d,hd,h₁,h₂⟩ := e _ ho
  let μ := hs Δ - h
  have hg := (open_field hm ht).2
  have h₃ : gamma Δ μ * K = min (g Δ - μ*K) (μ*eta) := by
    rw [gamma,mul_right_comm,inv_mul_cancel₀ K_pos.ne',one_mul]
  have h₄ : gamma Δ μ * ‖φ‖^2 ≤
      (g Δ - μ*K) * rayleigh (F n) φ + μ * eta * d := by
    refine (mul_le_mul_of_nonneg_left h₂ hg.le).trans ?_
    rw [← mul_assoc,h₃,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (F_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hd)
  unfold deficit at h₁
  unfold μ at h₄
  rw [ray_ham,line]
  linarith only [cost_lb Δ φ,h₄,mul_le_mul_of_nonneg_left h₁ hm.le]

theorem number_ray (hn : number _ ψ = (k : ℂ) • ψ) :
    rayleigh (number _) ψ = k * ‖ψ‖^2 := by
  apply ray_eigen
  rw [Level,Module.End.mem_eigenspace_iff,Complex.ofReal_natCast]
  exact hn

theorem Estimates.neutral (e : Estimates n) (hΔ : -(1/2) < Δ)
    (ho : ψ ∈ (crystals n)ᗮ) (hn : number _ ψ = (filled n : ℂ) • ψ) :
    neutralGap Δ * ‖ψ‖^2 ≤ rayleigh (cost n Δ) ψ := by
  obtain ⟨d,_,h₁,h₂⟩ := e ψ ho
  rw [deficit,number_ray hn,sub_self,zero_add] at h₁
  have h₃ : eta * ‖ψ‖^2 ≤ rayleigh (F n) ψ * (K * (K + eta)) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ K_pos.le,mul_le_mul_of_nonneg_left h₂ eta_pos.le]
  apply le_trans _ (cost_lb Δ ψ)
  rw [neutralGap,div_mul_eq_mul_div,div_le_iff₀ (mul_pos K_pos (add_pos K_pos eta_pos))]
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (g_pos hΔ).le

theorem orth_eigen {X : Type} [Fintype X] {H : Op X} (hs : H.IsSymmetric)
    {a b : ℝ} {φ u : Wave X} (hφ : φ ∈ Level H a) (hu : u ∈ Level H b)
    (he : a ≠ b) : inner ℂ φ u = 0 := by
  have h := hs φ u
  rw [Module.End.mem_eigenspace_iff.mp hφ,Module.End.mem_eigenspace_iff.mp hu,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  by_contra hn
  exact he (Complex.ofReal_injective (mul_right_cancel₀ hn h))

theorem number_orth (hn : number _ ψ = (k : ℂ) • ψ) (hk : filled n ≠ k) :
    ψ ∈ (crystals n)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  refine orth_eigen (number_symmetric _) (a := filled n) (b := k) ?_ ?_ (by exact_mod_cast hk)
  · rw [Level,Module.End.mem_eigenspace_iff,Complex.ofReal_natCast]
    exact crystal_number hφ
  · rw [Level,Module.End.mem_eigenspace_iff,Complex.ofReal_natCast]
    exact hn

theorem Estimates.add_cost (e : Estimates n) (hΔ : -(1/2) < Δ)
    (hn : number _ ψ = (k : ℂ) • ψ) (hk : filled n < k) :
    g Δ / K * ((k:ℝ) - filled n) * ‖ψ‖^2 ≤ rayleigh (cost n Δ) ψ := by
  obtain ⟨d,hd,h₁,_⟩ := e ψ (number_orth hn hk.ne)
  rw [deficit,number_ray hn,← sub_mul] at h₁
  have ha := (le_add_of_nonneg_right (mul_nonneg eta_pos.le hd)).trans h₁
  apply le_trans _ (cost_lb Δ ψ)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ K_pos,mul_assoc,mul_assoc]
  rw [mul_comm (rayleigh _ _) K]
  exact mul_le_mul_of_nonneg_left ha (g_pos hΔ).le

theorem ExcitationBound.lower (e : ExcitationBound n Δ h c) (hp : 0 < c) :
    Lower (ham n Δ h) (line n Δ h) := by
  intro φ
  rw [← one_mul (rayleigh _ _)]
  apply spectral (ham_symmetric _ _ _)
  intro z u hu hn _
  rw [one_mul]
  have he : u ∈ Level (ham n Δ h) z := Module.End.mem_eigenspace_iff.mpr hu
  by_contra! hz
  have ho : u ∈ (crystals n)ᗮ := by
    rw [Submodule.mem_orthogonal]
    exact fun x hx => orth_eigen (ham_symmetric _ _ _) (crystal_eigen n Δ h hx) he hz.ne'
  have hb := e u ho
  rw [ray_eigen he] at hb
  exact hz.not_ge ((le_add_of_nonneg_right hp.le).trans (le_of_mul_le_mul_right hb
    (sq_pos_of_pos (norm_pos_iff.mpr hn))))

theorem ExcitationBound.level (e : ExcitationBound n Δ h c) (hp : 0 < c) :
    Level (ham n Δ h) (line n Δ h) = crystals n := by
  refine le_antisymm ?_ (crystal_eigen _ _ _)
  intro φ hφ
  have he := (Level (ham n Δ h) (line n Δ h)).sub_mem hφ
    (crystal_eigen n Δ h (proj_mem (crystals n) φ))
  rw [← proj_compl] at he
  have hb := e _ (proj_mem (crystals n)ᗮ φ)
  rw [ray_eigen he] at hb
  have hz : proj (crystals n)ᗮ φ = 0 := by
    by_contra hn
    exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hp)
      (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hb
  rw [proj_compl,sub_eq_zero] at hz
  exact hz.symm ▸ proj_mem (crystals n) φ

end Kagome.Gap

namespace Kagome.Gap

/-! A uniform gap for the sum of patch projections. Its kernel is
contained in the crystal span. Comparison with the original incidence
operator then gives both field estimates at every size. -/

variable {n : ℕ} {ψ : Wave (Site n)}

namespace Mesh

variable (m : Mesh n)

theorem form (u : Wave (Site n)) : rayleigh m.B u = ∑ x, ‖m.Q x u‖^2 := by
  rw [rayleigh,B,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact sum_congr rfl fun _ _ => ray_proj _ _

theorem nonneg (u : Wave (Site n)) : 0 ≤ rayleigh m.B u := by
  rw [m.form]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem square (hl : Large n) (u : Wave (Site n)) :
    rayleigh m.B u ≤ 2 * ‖m.B u‖^2 := by
  rw [m.form,B,LinearMap.sum_apply]
  exact sum_bound (fun x => m.Q x u) (fun x => ‖m.Q x u‖^2)
    (fun _ => sq_nonneg _) (m.pair_bound hl u)

theorem kernel (hl : Large n) (h : m.B ψ = 0) : ψ ∈ crystals n := by
  have he : rayleigh m.B ψ = 0 := by simp [rayleigh,h]
  rw [m.form,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at he
  apply m.global hl
  intro x
  have hx : m.Q x ψ = 0 := by simpa using he x (mem_univ _)
  rw [Q,proj_compl,sub_eq_zero] at hx
  exact hx.symm ▸ proj_mem _ _

theorem gap (hl : Large n) (ho : ψ ∈ (crystals n)ᗮ) :
    ‖ψ‖^2 ≤ 2 * rayleigh m.B ψ := by
  have hs : m.B.IsSymmetric := symm_sum fun _ => proj_symm _
  rw [← one_mul (‖ψ‖^2)]
  apply spectral hs
  intro z u hu hn hi
  have hp : 0 < z := by
    refine (eigen_nonneg m.nonneg hu hn).lt_of_ne ?_
    intro h
    subst z
    exact hi ((Submodule.mem_orthogonal _ _).mp ho u (m.kernel hl (by simpa using hu)))
  have he : u ∈ Level m.B z := Module.End.mem_eigenspace_iff.mpr hu
  have hh := m.square hl u
  rw [ray_eigen he,hu,norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,mul_pow] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  linarith only [hh]

theorem compare (hl : Large n) (u : Wave (Site n)) :
    rayleigh m.B u ≤ K₀ * (defect u + (2*(radius:ℝ)+1)^2 * rayleigh (F n) u) := by
  rw [m.form]
  refine le_trans (sum_le_sum fun x _ => joint_error hl (m.bound x) u) ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_energy _ _)) K₀_pos.le

end Mesh

theorem large_neutral (hl : Large n) (ho : ψ ∈ (crystals n)ᗮ) :
    ‖ψ‖^2 ≤ K * (rayleigh (F n) ψ + defect ψ) := by
  obtain ⟨m⟩ := mesh_exists n
  have hh := (m.gap hl ho).trans
    (mul_le_mul_of_nonneg_left (m.compare hl ψ) (by norm_num))
  refine hh.trans ?_
  rw [K,sq K₀,mul_assoc K₀,mul_left_comm 2 K₀]
  apply mul_le_mul_of_nonneg_left _ K₀_pos.le
  have ht := mul_le_mul_of_nonneg_right (K₀_budget 50 (by decide))
    (add_nonneg (F_nonneg ψ) (defect_pos ψ))
  refine le_trans ?_ ht
  norm_num [radius]
  linarith only [defect_pos ψ,F_nonneg ψ]

theorem estimates (n : ℕ) : Estimates n := by
  by_cases hl : Large n
  · intro ψ ho
    exact ⟨_,defect_pos ψ,deficit_large hl ψ,large_neutral hl ho⟩
  · exact small_estimates hl

end Kagome.Gap

namespace Kagome.Fold

open Gap

/-! Sector projections commute with the full Hamiltonian. Thus lower
bounds in all sectors add without any cross terms. -/

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

def sector (X : Type) (k : ℕ) := select (X := X) (fun s => s.card = k)

omit [Fintype X] [DecidableEq X] in
theorem sector_eq (k : ℕ) (ψ : Wave X) : sector X k ψ = Jet.component k ψ := by
  apply PiLp.ext
  intro s
  by_cases h : s.card = k <;> simp [sector,select_apply,Jet.component_apply,h]

theorem sector_number (k : ℕ) (ψ : Wave X) :
    number X (sector X k ψ) = (k : ℂ) • sector X k ψ := by
  rw [sector_eq]
  exact Jet.component_number _ _

theorem sector_n (k : ℕ) (e f : X) : Commute (sector X k) (cre e * ann f) := by
  apply LinearMap.ext
  intro ψ
  apply PiLp.ext
  intro s
  simp only [mul_apply_eq_comp,sector,select_apply,cre_apply,ann_apply]
  by_cases he : e ∈ s
  · rw [ite_eq_left he,ite_eq_left he]
    by_cases hf : f ∈ s.erase e
    · simp [hf]
    have hs := card_pos.mpr ⟨e,he⟩
    rw [ite_eq_right hf,ite_eq_right hf,card_insert_of_notMem hf,
      card_erase_of_mem he,Nat.sub_add_cancel hs]
  · simp [he]

theorem sector_bond (k : ℕ) (Δ : ℝ) (e f : X) (he : e ≠ f) :
    Commute (sector X k) (bond Δ e f) := by
  rw [bond_expand Δ he]
  exact (((sector_n k e f).add_right (sector_n k f e)).smul_right _).add_right
    (((((Commute.one_right _).smul_right _).sub_right
      (((sector_n k e e).add_right (sector_n k f f)).smul_right _)).add_right
        ((sector_n k e e).mul_right (sector_n k f f))).smul_right _)

theorem sector_ham (n k : ℕ) (Δ h : ℝ) :
    Commute (sector (Site n) k) (ham n Δ h) := by
  unfold ham
  apply Commute.sub_right
  · exact Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun i _ =>
      sector_bond _ _ _ _ (diff_sites v i)
  · exact (Commute.sum_right _ _ _ fun e _ =>
      ((Commute.one_right _).smul_right _).sub_right (sector_n k e e)).smul_right _

omit [DecidableEq X] in
theorem sector_sum (ψ : Wave X) : ∑ k ∈ range (Fintype.card X + 1), sector X k ψ = ψ := by
  apply PiLp.ext
  intro s
  rw [wave_sum]
  simp only [sector,select_apply]
  exact sum_ite_eq_of_mem _ _ (fun _ => ψ s) (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))

omit [Fintype X] [DecidableEq X] in
theorem sector_idem (k : ℕ) (ψ : Wave X) : sector X k (sector X k ψ) = sector X k ψ := by
  apply PiLp.ext
  intro s
  by_cases h : s.card = k <;> simp [sector,select_apply,h]

omit [DecidableEq X] in
theorem sector_form (H : Op X) (hh : ∀ k, Commute (sector X k) H) (ψ : Wave X) :
    ∑ k ∈ range (Fintype.card X + 1), rayleigh H (sector X k ψ) = rayleigh H ψ := by
  have he (k : ℕ) : rayleigh H (sector X k ψ) = (inner ℂ (sector X k ψ) (H ψ)).re := by
    rw [rayleigh,← swap (hh k)]
    have hs : (sector X k).IsSymmetric := select_symm _
    rw [← hs,sector_idem]
  simp_rw [he]
  rw [← Complex.re_sum,← sum_inner,sector_sum]
  rfl

theorem sector_orth {ψ : Wave (Site n)} (ho : ψ ∈ (crystals n)ᗮ) (k : ℕ) :
    sector _ k ψ ∈ (crystals n)ᗮ := by
  by_cases hk : filled n = k
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have hs : (sector (Site n) k).IsSymmetric := select_symm _
    rw [← hs,sector_eq,← hk,Jet.fixed_component (crystal_number hu)]
    exact (Submodule.mem_orthogonal _ _).mp ho _ hu
  exact number_orth (sector_number k ψ) hk

theorem assemble (n : ℕ) (Δ h c : ℝ)
    (hb : ∀ (k : ℕ) (φ : Wave (Site n)), number _ φ = (k:ℂ) • φ → φ ∈ (crystals n)ᗮ →
      (line n Δ h + c) * ‖φ‖^2 ≤ rayleigh (ham n Δ h) φ) :
    ExcitationBound n Δ h c := by
  intro ψ ho
  have hw := sector_form (1 : Op (Site n)) (fun k => Commute.one_right _) ψ
  simp only [ray_one] at hw
  rw [← hw,mul_sum,← sector_form _ (fun k => sector_ham n k Δ h)]
  exact sum_le_sum fun k _ => hb k _ (sector_number _ _) (sector_orth ho k)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The gap is the minimum of the estimates for removing particles,
adding particles, and keeping the particle number unchanged. The first
bound is attained by removing one occupied hexagon. -/

def Addition (n : ℕ) (Δ c : ℝ) : Prop :=
  ∀ (k : ℕ) (φ : Wave (Site n)), number _ φ = (k:ℂ) • φ → filled n < k →
    c * ((k:ℝ) - filled n) * ‖φ‖^2 ≤ rayleigh (cost n Δ) φ

variable {n k : ℕ} {Δ h c t : ℝ} {ψ : Wave (Site n)}

theorem sector_field (hn : number _ ψ = (k:ℂ) • ψ) (Δ h : ℝ) :
    rayleigh (ham n Δ h) ψ =
      line n Δ h * ‖ψ‖^2 + rayleigh (cost n Δ) ψ -
        (hs Δ - h) * ((k:ℝ) - filled n) * ‖ψ‖^2 := by
  rw [ray_ham,number_ray hn,line]
  ring

theorem one_excess (hk : filled n < k) : 1 ≤ (k:ℝ) - filled n := by
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast hk

theorem safe_addition (n : ℕ) (hΔ : -(1/2) < Δ) : Addition n Δ (g Δ / K) :=
  fun _ _ hn hk => (estimates n).add_cost hΔ hn hk

theorem Addition.combine (ha : Addition n Δ c) (hΔ : -(1/2) < Δ)
    (ht : 0 ≤ t) (h₁ : t ≤ hs Δ - h) (h₂ : t ≤ c - (hs Δ - h))
    (h₃ : ∀ φ ∈ (crystals n)ᗮ, number _ φ = (filled n:ℂ) • φ →
      t * ‖φ‖^2 ≤ rayleigh (cost n Δ) φ) : ExcitationBound n Δ h t := by
  apply assemble
  intro k ψ hn ho
  rw [sector_field hn,add_mul]
  rcases lt_trichotomy k (filled n) with hk|hk|hk
  · have hh : t ≤ (hs Δ - h) * ((filled n:ℝ)-k) :=
      h₁.trans (le_mul_of_one_le_right (ht.trans h₁) (by
        rw [le_sub_iff_add_le,add_comm]
        exact_mod_cast hk))
    linarith only [cost_nonneg hΔ ψ,mul_le_mul_of_nonneg_right hh (sq_nonneg ‖ψ‖)]
  · subst k
    rw [sub_self,mul_zero,zero_mul,sub_zero]
    exact add_le_add le_rfl (h₃ ψ ho hn)
  · have hh := h₂.trans (le_mul_of_one_le_right (ht.trans h₂) (one_excess hk))
    linarith only [ha k ψ hn hk,mul_le_mul_of_nonneg_right hh (sq_nonneg ‖ψ‖)]

theorem Addition.excitation (ha : Addition n Δ c) (hΔ : -(1/2) < Δ)
    (ht : 0 ≤ t) (h₁ : t ≤ hs Δ - h) (h₂ : t ≤ c - (hs Δ - h))
    (h₃ : t ≤ neutralGap Δ) : ExcitationBound n Δ h t := by
  apply ha.combine hΔ ht h₁ h₂
  intro φ ho hn
  exact (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans ((estimates n).neutral hΔ ho hn)

theorem remove_one (n : ℕ) (hΔ : -(1/2) < Δ) (h : ℝ) :
    ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ ψ ∈ (crystals n)ᗮ ∧
      ψ ∈ Level (ham n Δ h) (line n Δ h + (hs Δ - h)) := by
  have hh : 1 ≤ filled n := by have := filled_lb n;omega
  obtain ⟨ψ,hp,hn,he⟩ := (sector_min n hΔ h (Nat.sub_le (filled n) 1)).2
  refine ⟨ψ,hp,number_orth hn (by omega),?_⟩
  rw [line,show polarized n Δ h - (hs Δ - h) * filled n + (hs Δ - h) =
    polarized n Δ h - (hs Δ - h) * ((filled n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hh,Nat.cast_one]; ring]
  exact he

theorem near_saturation (n : ℕ) (hΔ : -(1/2) < Δ)
    (hh : 0 < hs Δ - h) (hu : hs Δ - h ≤ min (neutralGap Δ) (g Δ / (2*K))) :
    ExcitationBound n Δ h (hs Δ - h) := by
  apply (safe_addition n hΔ).excitation hΔ hh.le le_rfl _ (le_min_iff.mp hu).1
  have ht := (le_min_iff.mp hu).2
  rw [le_sub_iff_add_le,← two_mul]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by have := K_pos;field_simp)

theorem field_result (n : ℕ)
    (hm : 0 < hs Δ - h) (ht : hs Δ - h < g Δ / K) :
    0 < gamma Δ (hs Δ - h) ∧ Lower (ham n Δ h) (line n Δ h) ∧
    Level (ham n Δ h) (line n Δ h) = crystals n ∧
      ExcitationBound n Δ h (gamma Δ (hs Δ-h)) := by
  have hg := (open_field hm ht).2
  have he := (estimates n).separate hm ht
  exact ⟨hg,he.lower hg,he.level hg,he⟩

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Absolute ground energy and its excess over the crystal line,
per spin, at field h = hₛ - μ. -/

variable {n : ℕ} {Δ h μ E : ℝ}

theorem vol_pos_R (n : ℕ) : 0 < (vol n:ℝ) := by exact_mod_cast vol_pos n

theorem attained (n : ℕ) (Δ h : ℝ) :
    Lower (ham n Δ h) (ground n Δ h) ∧
    ∃ ψ : Wave (Site n), ‖ψ‖ = 1 ∧ ψ ∈ Level (ham n Δ h) (ground n Δ h) := by
  let H := ham n Δ h
  have hh := ham_symmetric n Δ h
  let e := hh.eigenvectorBasis rfl
  let z := hh.eigenvalues rfl
  have he (i) : H (e i) = (z i : ℂ) • e i := hh.apply_eigenvectorBasis rfl i
  have hI : 0 < Module.finrank ℂ (Wave (Site n)) := Module.finrank_pos
  obtain ⟨i,_,hi⟩ := exists_min_image univ z ⟨⟨0,hI⟩,mem_univ _⟩
  have hb : Lower H (z i) := by
    intro u
    rw [basis_form hh e z he,basis_mass e,mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hi j hj) (sq_nonneg _)
  have ht : e i ∈ Level H (z i) := Module.End.mem_eigenspace_iff.mpr (he i)
  have hu : ‖e i‖ = 1 := e.orthonormal.1 i
  have hg : IsGreatest {E | Lower H E} (z i) := by
    refine ⟨hb,?_⟩
    intro b (hb' : Lower H b)
    simpa [ray_eigen ht,hu] using hb' (e i)
  rw [show ground n Δ h = z i from hg.csSup_eq]
  exact ⟨hb,e i,hu,ht⟩

theorem ground_eq (hl : Lower (ham n Δ h) (line n Δ h)) : ground n Δ h = line n Δ h := by
  obtain ⟨hb,u,hu,ht⟩ := attained n Δ h
  exact le_antisymm
    (by simpa [ray_eigen (crystal_eigen n Δ h (omega_mem n 0))] using hb (omega n 0))
    (by simpa [ray_eigen ht,hu] using hl u)

theorem density_le (n : ℕ) (Δ μ : ℝ) : offsetDensity n Δ μ ≤ 0 := by
  have he := (attained n Δ (hs Δ - μ)).1 (omega n 0)
  rw [ray_eigen (crystal_eigen _ _ _ (omega_mem _ _)),norm_omega,one_pow,mul_one,mul_one] at he
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (vol_pos_R n).le

def excess (Δ μ : ℝ) (ψ : Wave (Site n)) :=
  rayleigh (cost n Δ) ψ - μ * (rayleigh (number _) ψ - filled n * ‖ψ‖^2)

theorem excess_eq (Δ μ : ℝ) (ψ : Wave (Site n)) :
    excess Δ μ ψ = rayleigh (ham n Δ (hs Δ-μ)) ψ - line n Δ (hs Δ-μ) * ‖ψ‖^2 := by
  rw [excess,ray_ham,line]
  ring

theorem density_mul (n : ℕ) (Δ μ : ℝ) :
    offsetDensity n Δ μ * vol n = ground n Δ (hs Δ-μ) - line n Δ (hs Δ-μ) :=
  div_mul_cancel₀ _ (vol_pos_R n).ne'

theorem variation (Δ μ : ℝ) (ψ : Wave (Site n)) :
    offsetDensity n Δ μ * vol n * ‖ψ‖^2 ≤ excess Δ μ ψ := by
  rw [density_mul,excess_eq,sub_mul]
  exact sub_le_sub ((attained _ _ _).1 ψ) le_rfl

theorem minimizer (n : ℕ) (Δ μ : ℝ) :
    ∃ ψ : Wave (Site n), ‖ψ‖ = 1 ∧ offsetDensity n Δ μ * vol n = excess Δ μ ψ := by
  obtain ⟨_,u,hu,he⟩ := attained n Δ (hs Δ-μ)
  exact ⟨u,hu,by rw [excess_eq,ray_eigen he,hu,one_pow,mul_one,mul_one,density_mul]⟩

end Kagome.Fold
