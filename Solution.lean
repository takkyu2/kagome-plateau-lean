module

public import Kagome.NeutralExcitations
public import Kagome.LocalObservables

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome

open Gap Fold

/-! The sharp bound on the orthogonal complement is attained. -/

theorem exact_of {n : ℕ} {Δ h : ℝ} (hg : ground n Δ h = line n Δ h)
    (hl : Level (ham n Δ h) (ground n Δ h) = crystals n) : ExactGround n Δ h := by
  refine ⟨hg,hl,?_,?_⟩ <;> rw [hl]
  · exact dim_crystals n
  · exact fun _ hm => crystal_mag hm

theorem gap_of {n : ℕ} {Δ h c : ℝ} (hΔ : -(1/2) < Δ)
    (hg : ground n Δ h = line n Δ h) (hl : Level (ham n Δ h) (ground n Δ h) = crystals n)
    (hc : 0 < c) (hb : c ≤ separation n Δ h) : Gapped n Δ h c :=
  ⟨exact_of hg hl,hc,hb,min_gap n hΔ h⟩

theorem model_faithfulness : ModelFaithfulness := by
  refine ⟨side_range,fun n => ⟨card_site n,vol_eq n,full_dimension n,diff_sites,simple n,
    coordination,?_,fun _ _ he A ha B hb => spin_commute he A B ha hb,
    fun Δ h => ⟨ham_symmetric n Δ h,attained n Δ h⟩⟩⟩
  intro e
  obtain ⟨hx,hy,hz⟩ := spin_symm e
  obtain ⟨h₁,h₂,h₃⟩ := pauli_square e
  refine ⟨hx,hy,hz,?_,pauli_bracket e⟩
  rintro A (rfl|rfl|h)
  · exact h₁
  · exact h₂
  · rwa [Set.mem_singleton_iff.mp h]

theorem crystal_structure : CrystalStructure := by
  refine ⟨fun _ _ hab => overlap_limit hab,?_⟩
  intro n
  refine ⟨omega_independent n,dim_crystals n,?_,?_,?_⟩
  · intro a
    exact ⟨norm_omega n a,omega_number n a,crystal_mag (omega_mem n a),
      fun Δ h => crystal_eigen n Δ h (omega_mem n a),LocalGap.one_site a,
      fun x => Basis.moved_omega x a⟩
  · refine ⟨(common n 0).card,one_le_card.mpr (common_nonempty n 0),common_bound n 0,?_⟩
    intro a b hab
    refine ⟨?_,overlap n hab⟩
    rw [Basis.signed_off n hab,Basis.signed]
    push_cast
    rfl
  · refine ⟨Basis.basis n,Basis.orthonormal n,(Basis.orthonormal n).linearIndependent,
      Basis.span_basis n,?_⟩
    intro a
    have hm : Basis.basis n a ∈ crystals n := by
      rw [← Basis.span_basis]
      exact Submodule.subset_span (Set.mem_range_self a)
    exact ⟨Basis.distance_bound n a,crystal_number hm,crystal_mag hm,
      fun Δ h => crystal_eigen n Δ h hm,fun x => Basis.basis_moved x a,
      fun _ hn => LocalGap.change_basis a a hn⟩

theorem saturation_field : SaturationField := by
  intro n Δ h hΔ
  have he : ground n Δ h = polarized n Δ h ↔ hs Δ ≤ h := by
    rw [← sat_iff n hΔ h]
    constructor
    · intro ht
      rw [← ht]
      exact (attained _ _ _).1
    · intro hl
      obtain ⟨hb,u,hu,hg⟩ := attained n Δ h
      have hs := hb (vacuum _)
      rw [ray_eigen (vacuum_eigen _ _ _),vacuum] at hs
      simp at hs
      exact le_antisymm hs (by simpa [ray_eigen hg,hu] using hl u)
  refine ⟨by unfold hs; linarith,he,?_,fun _ hk => sector_min n hΔ h hk⟩
  intro hh
  rw [he.mpr hh.le]
  exact ⟨above_unique n hΔ hh,fun _ ho => above_gap hΔ hh ho,above_sharp n hΔ h⟩

theorem uniform_plateau : UniformPlateau := by
  refine ⟨K_pos,eta_pos,fun Δ hΔ => ⟨div_pos (g_pos hΔ) K_pos,?_⟩⟩
  intro n h
  refine ⟨?_,sharp n hΔ,?_⟩
  · intro hm ht
    obtain ⟨hp,hg,hl,he⟩ := field_result n hm ht
    exact gap_of hΔ (ground_eq hg) (by rw [ground_eq hg,hl]) hp ((min_gap n hΔ h).2.upper he)
  · intro k ψ hk hn
    rw [sector_field hn]
    linarith only [(crossing n hΔ).1 k ψ hn hk]

theorem heisenberg_plateau : HeisenbergPlateau := by
  have hΔ : -(1/2:ℝ) < 1 := by norm_num
  have hs₁ : hs 1 = 3 := by norm_num [hs]
  have hg₁ : g 1 = 1/2 := by norm_num [g]
  have hw : g 1 / K = 1/(2*K) := by rw [hg₁]; have := K_pos; field_simp
  have hp : 0 < g 1 / K := div_pos (g_pos hΔ) K_pos
  refine ⟨hs₁,hw ▸ hp,?_⟩
  intro h hm ht
  have hh : 0 < hs 1 - h := by rw [hs₁]; linarith
  have hu : hs 1 - h < g 1 / K := by rw [hs₁,hw]; linarith
  have hb := hu.trans_le (width_bounds hΔ).1
  refine ⟨?_,response_eq hΔ hh hb,susceptibility hΔ hh hb⟩
  intro n
  have he := (uniform_plateau.2.2 1 hΔ).2 n h |>.1 hh hu
  rwa [gamma,hs₁,hg₁] at he

theorem neutral_spectrum : NeutralSpectrum :=
  fun n _ hΔ => ⟨neutral_pos hΔ,Neutral.spectrum n hΔ⟩

theorem plateau_width : PlateauWidth := by
  intro Δ hΔ
  obtain ⟨hl,hu⟩ := width_bounds hΔ
  refine ⟨hl,hu,exact_interval hΔ,finite_limit hΔ,?_⟩
  intro n
  obtain ⟨hg,hslope,hb⟩ := finite_bounds n hΔ
  exact ⟨hg,hb,hslope,fun _ hp => finite_iff n hΔ hp,at_crossing n hΔ,crossing_witness n hΔ⟩

theorem full_interior : FullInterior := by
  intro Δ hΔ
  refine ⟨?_,?_,?_⟩
  · intro n h hm ht
    obtain ⟨hg,hl,hb⟩ := finite_interior n hΔ hm ht
    exact gap_of hΔ hg hl (lt_min hm (lt_min (sub_pos.mpr ht) (neutral_pos hΔ))) hb
  · intro h hm ht
    obtain ⟨he,hp,hg⟩ := interior hΔ hm ht
    exact ⟨he.mono fun _ hn => exact_of hn.1 hn.2,hp,hg⟩
  · intro a b ha _ hb
    obtain ⟨c,hc,he⟩ := compact_interval hΔ ha hb
    refine ⟨c,hc,?_⟩
    filter_upwards [he] with n hn
    intro h hm ht
    obtain ⟨hg,hl,hb⟩ := hn h hm ht
    exact gap_of hΔ hg hl hc hb

theorem zero_susceptibility : ZeroSusceptibility :=
  fun _ h hΔ => ⟨convergence hΔ h,energy_above hΔ,energy_exact hΔ,energy_strict hΔ,fun hm ht =>
    ⟨derivative hΔ hm ht,response_eq hΔ hm ht,susceptibility hΔ hm ht,state_limit hΔ hm ht⟩⟩

theorem local_phases : LocalPhases := by
  refine ⟨fun _ _ _ hΔ hm ht hc => LocalGap.pure_local_gap hΔ hm ht hc,
    fun n => 9 * LocalGap.error n,?_,fun _ _ hu hp => LocalGap.mixture hu hp⟩
  simpa using LocalGap.error_limit.const_mul 9

end Kagome
