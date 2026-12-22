module

public import Kagome.Packing

/-!
# The three local ranges and their orthogonal complements

The separated tests bound cross-colour angles. Compatible projections
for one colour and a connected family of patches identify the common
range. Squaring the sum of the complementary projections controls the
gap without a factor growing with the volume.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! A phase on an arbitrary patch fixes the empty sites of that colour
and the occupied, alternating mode on every complete hexagon. Incomplete
hexagons of the same colour carry no constraint. -/

variable {n : ℕ} {V W : Finset (Site n)} {a b : Color} {x y : Face n}
    {ψ φ : Wave (Site n)} {A : Op (Site n)} {s : Finset (Site n)} {e f : Site n}

def Whole (V : Finset (Site n)) (x : Face n) := ∀ e, Incident x e → e ∈ V

def alternating (x : Face n) : Space (Site n) where
  carrier := {ψ | (∀ s, ¬ Hit s x → ψ s = 0) ∧
    ∀ v i, (tri v i).1 = x → ann (tri v i) ψ + ann (tri v (i+2)) ψ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun s hs => by simp [hu s hs,hv s hs],fun w i hi => by
      rw [map_add,map_add,add_add_add_comm,hu' w i hi,hv' w i hi,add_zero]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun s hs => by simp [hu s hs],fun w i hi => by
      rw [map_smul,map_smul,← smul_add,hu' w i hi,smul_zero]⟩

def Phase (V : Finset (Site n)) (a : Color) : Space (Site n) where
  carrier := {ψ | (∀ e ∈ V, ¬ touches a e → ann e ψ = 0) ∧
    ∀ x, color x = a → Whole V x → ψ ∈ alternating x}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun e he h => by rw [map_add,hu _ he h,hv _ he h,add_zero],
      fun x hx h => (alternating x).add_mem (hu' x hx h) (hv' x hx h)⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun e he h => by rw [map_smul,hu _ he h,smul_zero],
      fun x hx h => (alternating x).smul_mem c (hu' x hx h)⟩

def Joint (V : Finset (Site n)) : Space (Site n) := ⨆ a, Phase V a

def fixedSite (V : Finset (Site n)) (a : Color) (e : Site n) :=
  e ∈ V ∧ (¬ touches a e ∨ Whole V (owner a e))

theorem incident_pair (v : Vertex n) (i : Fin 3) :
    Incident (tri v i).1 (tri v (i+2)) := by
  right
  rw [tri_tip,show i+2+1 = i from (by decide : ∀ j : Fin 3, j+2+1 = j) i]

theorem forbidden_pair (v : Vertex n) (i : Fin 3) :
    ¬ touches (color (tri v i).1) (tri v (i+1)) := by
  rw [touches,color_tip,tri_next]
  exact (show ∀ z : Color, ¬(z+1=z ∨ z+1+1=z) by decide) _

theorem stable_alternating (h : ∀ e, Incident x e → FreeAt A e) : Stable A (alternating x) := by
  rintro u ⟨hu,hv⟩
  constructor
  · intro s hs
    by_contra hn
    obtain ⟨r,hr,ha⟩ := lift_support hn
    apply hr (hu r ?_)
    rintro ⟨e,he,ht⟩
    exact hs ⟨e,(ha e (h e ht).occ).mp he,ht⟩
  · rintro v i rfl
    rw [← swap (h _ (.inl rfl)).1,← swap (h _ (incident_pair v i)).1,← map_add,hv v i rfl,map_zero]

theorem stable_phase (h : ∀ e, fixedSite V a e → FreeAt A e) : Stable A (Phase V a) := by
  rintro u ⟨hu,hv⟩
  constructor
  · intro e he hn
    rw [← swap (h e ⟨he,.inl hn⟩).1,hu e he hn,map_zero]
  intro x hx ht
  apply stable_alternating _ (hv x hx ht)
  intro e he
  exact h e ⟨ht e he,.inr (by rw [he.owner hx]; exact ht)⟩

theorem free_phase (h : ¬ fixedSite V a e) : FreeAt (proj (Phase V a)) e := by
  have hn (f) (hf : fixedSite V a f) : e ≠ f := by rintro rfl; exact h hf
  exact free_proj (stable_phase fun _ hf => free_ann (hn _ hf))
    (stable_phase fun _ hf => free_cre (hn _ hf))

theorem free_joint (h : e ∉ V) : FreeAt (proj (Joint V)) e := by
  have hn (a f) (hf : fixedSite V a f) : e ≠ f := by rintro rfl; exact h hf.1
  exact free_proj (stable_sum fun a => stable_phase fun _ hf => free_ann (hn a _ hf))
    (stable_sum fun a => stable_phase fun _ hf => free_cre (hn a _ hf))

theorem joint_disjoint (h : Disjoint V W) : Commute (proj (Joint V)) (proj (Joint W)) := by
  have hs : Stable (proj (Joint V)) (Joint W) :=
    stable_sum fun _ => stable_phase fun _ he =>
      free_joint (fun hv => disjoint_left.mp h hv he.1)
  exact hs.symm_comm (proj_symm _)

theorem same_phase (V W : Finset (Site n)) (a : Color) :
    Stable (proj (Phase V a)) (Phase W a) := by
  rintro u ⟨hu,hv⟩
  have hp := proj_mem (Phase V a) u
  constructor
  · intro e he ht
    by_cases hg : e ∈ V
    · exact hp.1 _ hg ht
    rw [← swap (free_phase (show ¬ fixedSite V a e from fun h => hg h.1)).1,hu _ he ht,map_zero]
  intro x hx ht
  by_cases hw : Whole V x
  · exact hp.2 x hx hw
  apply stable_alternating _ (hv x hx ht)
  intro e he
  apply free_phase
  rintro ⟨_,hf|hf⟩
  · exact hf (he.touches hx)
  · rw [he.owner hx] at hf
    exact hw hf

end Kagome.Gap

namespace Kagome.Gap

/-! Local and global consequences of a phase constraint. -/

variable {n : ℕ} {V W : Finset (Site n)} {a b : Color} {x y : Face n}
    {ψ φ : Wave (Site n)} {A : Op (Site n)} {s : Finset (Site n)} {e f : Site n}

def R : ℕ := 2^16

theorem ann_silent (h : ∀ s, ψ s ≠ 0 → e ∉ s) : ann e ψ = 0 := by
  apply PiLp.ext
  intro s
  rw [ann_apply]
  split
  · rfl
  · exact not_not.mp fun hs => h _ hs (mem_insert_self _ _)

theorem ann_empty (h : ann e ψ = 0) (hs : ψ s ≠ 0) : e ∉ s := by
  intro he
  have hx := congrArg (fun u : Wave (Site n) => u (s.erase e)) h
  exact hs (by simpa [ann_apply,insert_erase he] using hx)

theorem phase_touch (h : ψ ∈ Phase V a) (hs : ψ s ≠ 0)
    (he : e ∈ s) (hv : e ∈ V) : touches a e :=
  not_not.mp fun hn => ann_empty (h.1 e hv hn) hs he

theorem phase_hit (h : ψ ∈ Phase V a) (hs : ψ s ≠ 0) (hx : color x = a) (ht : Whole V x) :
    Hit s x := not_not.mp fun hn => hs ((h.2 x hx ht).1 _ hn)

theorem phase_incidence (h : ψ ∈ Phase V a) {v : Vertex n} (hv : support v.1 2 ⊆ V) :
    incidence v ψ = 0 := by
  obtain ⟨i,hi⟩ := tri_color v a
  have hx : Whole V (tri v i).1 :=
    fun _ he => hv (support_mem.mpr (near (rho_cell v i) he.near))
  have hn : ¬ touches a (tri v (i+1)) := hi ▸ forbidden_pair v i
  have ht := h.1 _ (hv (support_mem.mpr ((rho_cell v (i+1)).trans (by decide)))) hn
  rw [incidence_turn v i,ht,add_zero]
  exact (h.2 _ hi hx).2 v i rfl

theorem global_phase (h : ∀ x, ∃ V, support x 2 ⊆ V ∧ ψ ∈ Phase V a) :
    ψ ∈ crystals n := by
  have hi (v : Vertex n) : incidence v ψ = 0 := by
    obtain ⟨_,hv,hψ⟩ := h v.1
    exact phase_incidence hψ hv
  have hf : F n ψ = 0 := by
    simp [F,Fv_eq,LinearMap.sum_apply,mul_apply_eq_comp,hi]
  have hm (s) (hs : ψ s ≠ 0) : filled n ≤ s.card := by
    have hh : palette n a ⊆ s.image (owner a) := by
      intro x hx
      obtain ⟨V,hv,hψ⟩ := h x
      have hc := mem_palette.mp hx
      obtain ⟨e,he,ht⟩ := phase_hit hψ hs hc fun _ g =>
        hv (support_mem.mpr (g.near.trans (by decide)))
      exact mem_image.mpr ⟨e,he,ht.owner hc⟩
    rw [← card_palette n a]
    exact (card_le_card hh).trans card_image_le
  have he : select (top n) ψ = ψ := by
    apply PiLp.ext
    intro s
    by_cases hs : ψ s = 0
    · simp [select_apply,hs]
    rw [select_apply,ite_eq_left (show top n s from hm s hs)]
  exact he ▸ top_kernel hf

theorem phase_local (hv : V ⊆ support x (4*R))
    (hi : ∀ v ∈ window x (4*R+2), incidence v ψ = 0)
    (hg : ∀ s, ψ s ≠ 0 → Good s a x radius) : ψ ∈ Phase V a := by
  have hs (e : Site n) (he : rho x e.1 ≤ 4*R+2) (ht : ¬ touches a e) : ann e ψ = 0 :=
    ann_silent fun s hn h => ht ((hg s hn).particle h (he.trans (by norm_num [R,radius])))
  constructor
  · intro e he
    exact hs e ((support_mem.mp (hv he)).trans (by omega))
  intro y hy hw
  have hh : rho x y ≤ 4*R := support_mem.mp (hv (hw (y,0) (.inl rfl)))
  constructor
  · intro s hn
    by_contra hg'
    exact hn ((hg s hg' y (hh.trans (by norm_num [R,radius]))).hit hy)
  rintro v i rfl
  have hvi := rho_cell v i
  rw [rho_symm] at hvi
  have hz := hi v (window_mem.mpr ((near hh hvi).trans (by omega)))
  have ha := hs _ ((near hh (rho_triangle v i (i+1))).trans (by omega))
    (show ¬ touches a (tri v (i+1)) from hy ▸ forbidden_pair v i)
  rwa [incidence_turn v i,ha,add_zero] at hz

end Kagome.Gap

namespace Kagome.Gap

/-! Distinct-colour local subspaces have a quantitative angle
whenever the two patches contain a common square. -/

def delta : ℝ := ((2:ℝ)^60)⁻¹
def slack : ℝ := ((2:ℝ)^52)⁻¹

theorem delta_pos : 0 < delta := by norm_num [delta]
theorem slack_pos : 0 < slack := by norm_num [slack]
theorem slack_lt : slack < 1 := by norm_num [slack]

def Apart {X : Type} [Fintype X] (U V : Space X) (d : ℝ) :=
  ∀ ⦃ψ φ⦄, ψ ∈ U → φ ∈ V → ‖inner ℂ ψ φ‖ ≤ d * ‖ψ‖ * ‖φ‖

theorem Apart.mono {X : Type} [Fintype X] {U V U' V' : Space X} {d : ℝ}
    (h : Apart U V d) (hu : U' ≤ U) (hv : V' ≤ V) : Apart U' V' d :=
  fun _ _ hψ hφ => h (hu hψ) (hv hφ)

theorem overlap_mass {X : Type} [Fintype X] {u v : Wave X} {Y : Event X}
    (h : ∀ s, u s ≠ 0 → v s ≠ 0 → Y s) (hw : weight u Y ≤ delta^2 * ‖u‖^2) :
    ‖inner ℂ u v‖ ≤ delta * ‖u‖ * ‖v‖ := by
  have he : inner ℂ u v = inner ℂ (select Y u) v := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro s _
    by_cases hu : u s = 0
    · simp [select_apply,hu]
    by_cases hv : v s = 0
    · simp [hv]
    rw [select_apply,ite_eq_left (h s hu hv)]
  rw [← select_mass,← mul_pow] at hw
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (le_of_sq_le_sq hw (mul_nonneg delta_pos.le (norm_nonneg _))) (norm_nonneg _))

theorem alpha_small : alpha^2000 ≤ delta^2 := by
  have hc : alpha^16 ≤ 1/2 := by norm_num [alpha]
  refine (pow_le_pow_of_le_one alpha_pos.le alpha_lt.le
    (show 16*120 ≤ 2000 by decide)).trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg alpha_pos.le _) hc 120).trans_eq
    (by norm_num [delta])

variable {n : ℕ} {V W : Finset (Site n)} {a b : Color} {x y : Face n}
    {ψ φ : Wave (Site n)} {A : Op (Site n)} {s : Finset (Site n)} {e f : Site n}

def Share (V W : Finset (Site n)) :=
  ∃ x, support x (R/2) ⊆ V ∧ support x (R/2) ⊆ W

theorem covered_test (hv : support x (R/2) ⊆ V) {k : ℕ} (hk : k < 2000)
    (ht : rho (probeAt x a k) e.1 ≤ 4) : e ∈ V :=
  hv (support_mem.mpr ((near (probe_upper x a k) ht).trans (by unfold R;omega)))

theorem phase_angle (hl : Large n) (hv : Share V W) (hn : a ≠ b) :
    Apart (Phase V a) (Phase W b) delta := by
  obtain ⟨x,hv,hw⟩ := hv
  intro ψ φ hψ hφ
  apply overlap_mass (Y := tailTests x a b 2000 0)
  · intro s hs ht k _ hk
    constructor
    · exact phase_hit hψ hs (probe_color x a k)
        fun _ he => covered_test hv hk (he.near.trans (by decide))
    intro e he hz
    have hz' := hz.trans (by decide : 2 ≤ 4)
    exact ⟨phase_touch hψ hs he (covered_test hv hk hz'),
      phase_touch hφ ht he (covered_test hw hk hz')⟩
  have hr : 16*2000 ≤ side n / 2 := by unfold Large M at hl;omega
  refine (exact_tests x hn ψ hr ?_).trans (mul_le_mul_of_nonneg_right alpha_small (sq_nonneg _))
  intro k hk i
  apply phase_incidence hψ
  intro e he
  exact covered_test hv hk (near (station_near (probeAt x a k) a b i) (support_mem.mp he))

end Kagome.Gap

namespace Kagome.Gap

/-! Conditioning of three almost orthogonal summands. -/

variable {X : Type} [Fintype X] {S T : Color → Space X} {U V W : Space X}
    {ψ φ : Wave X} {a b : Color}

def Separated (S : Color → Space X) := ∀ ⦃a b⦄, a ≠ b → Apart (S a) (S b) delta

structure Compatible (S T : Color → Space X) : Prop where
  left : Separated S
  right : Separated T
  cross : ∀ ⦃a b⦄, a ≠ b → Apart (S a) (T b) delta
  keep : ∀ a, Stable (proj (T a)) (S a)

def Matched (S T : Color → Space X) : Space X := ⨆ a, S a ⊓ T a

theorem sum_three_le {u : Color → ℂ} {c : ℝ} (h : ∀ a, ‖u a‖ ≤ c) :
    ‖∑ a, u a‖ ≤ 3*c := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => h _).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,Nat.cast_ofNat]

theorem self_abs (ψ : Wave X) : ‖inner ℂ ψ ψ‖ = ‖ψ‖^2 := by
  rw [inner_self_eq_norm_sq_to_K,norm_pow]
  simp

theorem Separated.piece (h : Separated S) {u : Color → Wave X} (hu : ∀ a, u a ∈ S a)
    (i : Color) : ‖u i‖ ≤ 2 * ‖∑ a, u a‖ := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image univ (fun a => ‖u a‖) univ_nonempty
  refine (hmax i (mem_univ _)).trans ?_
  by_cases h₀ : ‖u a‖ = 0
  · rw [h₀]; positivity
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀)
  have hn : ‖∑ b ∈ univ.erase a, inner ℂ (u a) (u b)‖ ≤
      2*(delta*‖u a‖*‖u a‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _b ∈ univ.erase a, delta*‖u a‖*‖u a‖) ?_ ?_
    · apply sum_le_sum
      intro b hb
      have ha' := (mem_erase.mp hb).1
      exact (h ha'.symm (hu a) (hu b)).trans
        (mul_le_mul_of_nonneg_left (hmax b (mem_univ _)) (mul_nonneg delta_pos.le hp.le))
    rw [sum_const,card_erase_of_mem ha,card_univ,ZMod.card,nsmul_eq_mul]
    norm_num
  have ht := norm_inner_le_norm (𝕜 := ℂ) (u a) (∑ b, u b)
  have hu' : ‖u a‖^2 ≤ ‖u a‖ * ‖∑ b, u b‖ + 2*(delta*‖u a‖*‖u a‖) := by
    refine le_trans ?_ (add_le_add ht hn)
    rw [← self_abs,inner_sum,← add_sum_erase _ _ ha]
    simpa only [add_sub_cancel_right] using norm_sub_le
      (inner ℂ (u a) (u a) + ∑ b ∈ univ.erase a, inner ℂ (u a) (u b))
      (∑ b ∈ univ.erase a, inner ℂ (u a) (u b))
  apply le_of_mul_le_mul_left _ hp
  unfold delta at hu'
  linarith only [hu',sq_nonneg ‖u a‖]

theorem Separated.split (h : Separated S) (hp : ψ ∈ ⨆ a, S a) :
    ∃ u : Color → Wave X, (∀ a, u a ∈ S a) ∧ (∀ a, ‖u a‖ ≤ 2*‖ψ‖) ∧ ∑ a, u a = ψ := by
  have hh : ψ ∈ ⨆ a ∈ (univ : Finset Color), S a := by simpa using hp
  obtain ⟨u,hu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum S ψ).mp hh
  refine ⟨fun a => u a,fun a => (u a).2,?_,hu⟩
  rw [← hu]
  exact h.piece fun a => (u a).2

end Kagome.Gap

namespace Kagome.Gap

/-! Match colours across an overlap. Remove the same-colour
projection from a test vector before estimating the remaining terms. -/

variable {X : Type} [Fintype X] {S T : Color → Space X} {U V W : Space X}
    {ψ φ : Wave X} {a b : Color}

structure Glued (U V W : Space X) : Prop where
  left : W ≤ U
  right : W ≤ V
  angle : Apart (U ⊓ Wᗮ) V slack

theorem Glued.meet (h : Glued U V W) : U ⊓ V = W := by
  refine le_antisymm ?_ (le_inf h.left h.right)
  intro u hu
  have hv := proj_mem Wᗮ u
  have hw := proj_mem W u
  have hs : proj Wᗮ u ∈ U := by
    rw [proj_compl]
    exact U.sub_mem hu.1 (h.left hw)
  have ht : proj Wᗮ u ∈ V := by
    rw [proj_compl]
    exact V.sub_mem hu.2 (h.right hw)
  have ha := h.angle ⟨hs,hv⟩ ht
  rw [self_abs,mul_assoc,← sq] at ha
  have hz : proj Wᗮ u = 0 := by
    by_contra hn
    exact (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr hn)) slack_lt).not_ge ha
  rw [proj_compl,sub_eq_zero] at hz
  rwa [hz]

theorem Compatible.single (h : Compatible S T) (hp : ψ ∈ ⨆ a, S a)
    (ho : ψ ∈ (Matched S T)ᗮ) (ht : φ ∈ T b) :
    ‖inner ℂ ψ φ‖ ≤ 6*delta * ‖ψ‖ * ‖φ‖ := by
  obtain ⟨u,hu,hn,he⟩ := h.left.split hp
  have hc : Stable (proj (S b)) (T b) :=
    comm_stable ((h.keep b).symm_comm (proj_symm _)).symm
  have hm : proj (S b) φ ∈ Matched S T :=
    le_iSup (fun i => S i ⊓ T i) b (show proj (S b) φ ∈ S b ⊓ T b from
      ⟨proj_mem _ _,hc ht⟩)
  let v := proj (S b)ᗮ φ
  have hv : v ∈ T b := by rw [show v = _ from proj_compl _ _]; exact (T b).sub_mem ht (hc ht)
  have hh : inner ℂ ψ φ = inner ℂ ψ v := by
    rw [show v = _ from proj_compl _ _,inner_sub_right,
      (Submodule.mem_orthogonal' _ _).mp ho _ hm,sub_zero]
  rw [hh,← he,sum_inner]
  refine le_trans (b := 3*(delta * (2*‖∑ a, u a‖) * ‖φ‖)) (sum_three_le ?_) (le_of_eq (by ring))
  intro a
  have hd := delta_pos
  by_cases ha : a = b
  · subst a
    rw [(Submodule.mem_orthogonal _ _).mp (proj_mem (S b)ᗮ φ) _ (hu b),norm_zero]
    positivity
  rw [he]
  exact (h.cross ha (hu a) hv).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hn a) hd.le) (proj_norm _ _) (norm_nonneg _) (by positivity))

theorem Compatible.glue (h : Compatible S T) : Glued (⨆ a, S a) (⨆ a, T a) (Matched S T) := by
  constructor
  · exact iSup_le fun a => inf_le_left.trans (le_iSup S a)
  · exact iSup_le fun a => inf_le_right.trans (le_iSup T a)
  rintro u v ⟨hp,ho⟩ ht
  obtain ⟨w,hw,hn,rfl⟩ := h.right.split ht
  rw [inner_sum]
  refine le_trans (b := 3*(6*delta*‖u‖*(2*‖∑ a, w a‖))) (sum_three_le ?_) ?_
  · intro b
    have hd := delta_pos
    exact (h.single hp ho (hw b)).trans (mul_le_mul_of_nonneg_left (hn b) (by positivity))
  have hh := mul_nonneg (norm_nonneg u) (norm_nonneg (∑ a, w a))
  unfold slack delta
  linarith only [hh]

end Kagome.Gap

namespace Kagome.Gap

/-! Two orthogonal projectors. A bound on the angle outside their
common range turns into a lower bound on the square of the sum of
their complements. -/

variable {X : Type} [Fintype X] {S T : Color → Space X} {U V W : Space X}
    {ψ φ : Wave X} {a b : Color}

def pairing (u v : Wave X) : ℝ := (inner ℂ u v).re

theorem pairing_comm (u v : Wave X) : pairing u v = pairing v u := by
  rw [pairing,pairing,← inner_conj_symm,Complex.conj_re]

theorem pairing_self (u : Wave X) : pairing u u = ‖u‖^2 := by
  rw [pairing,inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem norm_pair (u v : Wave X) :
    ‖u+v‖^2 = ‖u‖^2 + 2*pairing u v + ‖v‖^2 := norm_add_sq (𝕜 := ℂ) _ _

theorem two_proj (U V : Space X) (u : Wave X) :
    (‖proj U u‖^2 + ‖proj V u‖^2)^2 ≤ ‖u‖^2 * ‖proj U u + proj V u‖^2 := by
  have he : ‖proj U u‖^2 + ‖proj V u‖^2 =
      (inner ℂ u (proj U u + proj V u)).re := by
    rw [inner_add_right,Complex.add_re,← ray_proj,← ray_proj V]; rfl
  refine le_trans (pow_le_pow_left₀ (by positivity) (he.trans_le
    (re_inner_le_norm (𝕜 := ℂ) u _)) 2) ?_
  rw [mul_pow]

theorem proj_split (U : Space X) (u : Wave X) :
    ‖proj U u‖^2 + ‖proj Uᗮ u‖^2 = ‖u‖^2 := by
  have hr := ray_proj U u
  unfold rayleigh at hr
  rw [proj_compl,norm_sub_sq (𝕜 := ℂ)]
  change ‖proj U u‖^2 + (‖u‖^2 - 2*(inner ℂ u (proj U u)).re + ‖proj U u‖^2) = _
  rw [hr];ring

theorem Glued.upper (h : Glued U V W) (ho : ψ ∈ Wᗮ) :
    ‖proj U ψ‖^2 + ‖proj V ψ‖^2 ≤ (1+slack)*‖ψ‖^2 := by
  have hs : proj U ψ ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← proj_symm U,proj_self (h.left hw)]
    exact (Submodule.mem_orthogonal _ _).mp ho _ hw
  have ht : pairing (proj U ψ) (proj V ψ) ≤ slack*‖proj U ψ‖*‖proj V ψ‖ :=
    (Complex.re_le_norm _).trans (h.angle ⟨proj_mem _ _,hs⟩ (proj_mem _ _))
  have hb : ‖proj U ψ + proj V ψ‖^2 ≤ (1+slack)*(‖proj U ψ‖^2 + ‖proj V ψ‖^2) := by
    rw [norm_pair]
    linarith only [ht,mul_nonneg slack_pos.le (sq_nonneg (‖proj U ψ‖-‖proj V ψ‖))]
  have hc := (two_proj U V ψ).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rcases (show 0 ≤ ‖proj U ψ‖^2 + ‖proj V ψ‖^2 by positivity).eq_or_lt with hz|hz
  · rw [← hz]
    have := slack_pos
    positivity
  apply le_of_mul_le_mul_right _ hz
  linarith only [hc]

theorem Glued.lower (h : Glued U V W) (ho : ψ ∈ Wᗮ) :
    (1-slack)*(‖proj Uᗮ ψ‖^2 + ‖proj Vᗮ ψ‖^2) ≤ ‖proj Uᗮ ψ + proj Vᗮ ψ‖^2 := by
  have hb : (1-slack)*‖ψ‖^2 ≤ ‖proj Uᗮ ψ‖^2 + ‖proj Vᗮ ψ‖^2 := by
    linarith only [h.upper ho,proj_split U ψ,proj_split V ψ]
  by_cases hz : ψ = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have ht := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ ‖proj Uᗮ ψ‖^2 + ‖proj Vᗮ ψ‖^2 by positivity)
  linarith only [two_proj Uᗮ Vᗮ ψ,ht]

theorem Glued.pair (h : Glued U V W) (ψ : Wave X) :
    -(slack * (‖proj Uᗮ ψ‖^2 + ‖proj Vᗮ ψ‖^2)) ≤
      2 * pairing (proj Uᗮ ψ) (proj Vᗮ ψ) := by
  have he (D : Space X) (hd : W ≤ D) : proj Dᗮ (proj Wᗮ ψ) = proj Dᗮ ψ := by
    have hz : proj Dᗮ (proj W ψ) = 0 := by
      rw [proj_compl,proj_self (hd (proj_mem _ _)),sub_self]
    rw [proj_compl W,map_sub,hz,sub_zero]
  have hh := h.lower (proj_mem Wᗮ ψ)
  rw [he U h.left,he V h.right,norm_pair] at hh
  linarith only [hh]

end Kagome.Gap

namespace Kagome.Gap

/-! Group sites into cells of a maximal separated net. Use a patch
at *every* face, taking whole cells. Intersecting patches then share
a large square, without any divisibility requirement on the side. -/

variable {n : ℕ} {x y z : Face n} {e : Site n}

structure Mesh (n : ℕ) where
  centre : Face n → Face n
  close : ∀ x, rho x (centre x) ≤ R
  cell : ∀ x y, rho (centre x) y ≤ R/2 → centre y = centre x

def Spaced (C : Finset (Face n)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R < rho x y

theorem net_exists (n : ℕ) :
    ∃ C : Finset (Face n), Spaced C ∧ ∀ x, ∃ y ∈ C, rho x y ≤ R := by
  let t : Finset (Finset (Face n)) := univ.filter Spaced
  have ht : t.Nonempty := ⟨∅,by simp [t,Spaced]⟩
  obtain ⟨C,hc,hmax⟩ := exists_max_image t card ht
  have hs := (mem_filter.mp hc).2
  refine ⟨C,hs,?_⟩
  intro x
  by_contra hn
  have hf (y) (hy : y ∈ C) : R < rho x y := lt_of_not_ge fun h => hn ⟨y,hy,h⟩
  have hx : x ∉ C := fun h => hn ⟨x,h,by simp⟩
  have hi : Spaced (insert x C) := by
    intro i h₁ j h₂ hne
    rcases mem_insert.mp h₁ with rfl | hi <;> rcases mem_insert.mp h₂ with rfl | hj
    · exact (hne rfl).elim
    · exact hf j hj
    · rw [rho_symm]; exact hf i hi
    · exact hs _ hi _ hj hne
  have := hmax (insert x C) (mem_filter.mpr ⟨mem_univ _,hi⟩)
  rw [card_insert_of_notMem hx] at this
  omega

theorem mesh_exists (n : ℕ) : Nonempty (Mesh n) := by
  obtain ⟨C,hs,hc⟩ := net_exists n
  have hn : C.Nonempty := by obtain ⟨y,hy,_⟩ := hc 0;exact ⟨y,hy⟩
  choose f hf hm using fun x => exists_min_image C (rho x) hn
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨y,hy,hh⟩ := hc x
    exact (hm x y hy).trans hh
  intro x y hh
  by_contra hne
  have hk : rho y (f y) ≤ R/2 := (hm y (f x) (hf x)).trans ((rho_symm _ _).trans_le hh)
  have hb := (near hh hk).trans (by omega : R/2 + R/2 ≤ R)
  exact (hs _ (hf x) _ (hf y) (Ne.symm hne)).not_ge hb

namespace Mesh

variable (m : Mesh n)

def zone (x : Face n) := univ.filter fun e : Site n => rho x (m.centre e.1) ≤ 3*R

theorem site : e ∈ m.zone x ↔ rho x (m.centre e.1) ≤ 3*R := by simp [zone]

theorem contains (x : Face n) : support x (2*R) ⊆ m.zone x := by
  intro e he
  exact (m.site).mpr ((near (support_mem.mp he) (m.close e.1)).trans (by omega))

theorem bound (x : Face n) : m.zone x ⊆ support x (4*R) := by
  intro e he
  have hh := m.close e.1
  rw [rho_symm] at hh
  exact support_mem.mpr ((near ((m.site).mp he) hh).trans (by omega))

theorem share (h : ¬Disjoint (m.zone x) (m.zone y)) : Share (m.zone x) (m.zone y) := by
  obtain ⟨e,hx,hy⟩ := not_disjoint_iff.mp h
  have hg (z) (hz : e ∈ m.zone z) : support (m.centre e.1) (R/2) ⊆ m.zone z := by
    intro f hf
    rw [m.site,m.cell _ _ (support_mem.mp hf)]
    exact (m.site).mp hz
  exact ⟨_,hg x hx,hg y hy⟩

theorem adjacent (h : rho x y ≤ 1) : Share (m.zone x) (m.zone y) := by
  have hb (z) (hz : rho z x ≤ 1) : support x (R/2) ⊆ m.zone z := by
    intro e he
    exact m.contains z (support_mem.mpr ((near hz (support_mem.mp he)).trans (by norm_num [R])))
  exact ⟨x,hb x (by simp),hb y ((rho_symm _ _).trans_le h)⟩

theorem far (h : 8*R < rho x y) : Disjoint (m.zone x) (m.zone y) := by
  refine disjoint_left.mpr fun e hx hy => h.not_ge ?_
  have hr := support_mem.mp (m.bound y hy)
  rw [rho_symm] at hr
  exact (near (support_mem.mp (m.bound x hx)) hr).trans (by omega)

end Mesh

end Kagome.Gap

namespace Kagome.Gap

/-! Propagate a decomposition from a single patch. Uniqueness
on an overlap keeps each summand unchanged on the next patch. -/

variable {X : Type} [Fintype X] {S T : Color → Space X} {U V W : Space X}
    {ψ φ : Wave X} {a b : Color}

theorem Compatible.transfer (h : Compatible S T) {u : Color → Wave X}
    (he : (∑ a, u a) = ψ) (ht : ψ ∈ ⨆ a, T a) (hs : ∀ a, u a ∈ S a) :
    ∀ a, u a ∈ T a := by
  have hr : ψ ∈ ⨆ a, S a := by
    rw [← he]
    exact Submodule.sum_mem _ fun a _ => le_iSup S a (hs a)
  have hm : ψ ∈ Matched S T := by rw [← h.glue.meet]; exact ⟨hr,ht⟩
  have hd : Separated (fun a => S a ⊓ T a) :=
    fun _ _ hn => (h.left hn).mono inf_le_left inf_le_left
  obtain ⟨v,hv,_,he'⟩ := hd.split hm
  intro a
  have hg (i) : u i - v i ∈ S i := (S i).sub_mem (hs i) (hv i).1
  have hz := h.left.piece hg a
  rw [sum_sub_distrib,he,he',sub_self,norm_zero,mul_zero] at hz
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp hz)]
  exact (hv a).2

namespace Mesh

variable {n : ℕ} {x y : Face n} (m : Mesh n)

theorem separate (hl : Large n) (x : Face n) : Separated (Phase (m.zone x)) :=
  fun _ _ hn => phase_angle hl (m.adjacent (by simp)) hn

theorem compatible (hl : Large n) (h : Share (m.zone x) (m.zone y)) :
    Compatible (Phase (m.zone x)) (Phase (m.zone y)) :=
  ⟨m.separate hl x,m.separate hl y,fun _ _ hn => phase_angle hl h hn,
    fun a => same_phase _ _ a⟩

theorem global (hl : Large n) {u : Wave (Site n)} (h : ∀ x, u ∈ Joint (m.zone x)) :
    u ∈ crystals n := by
  obtain ⟨v,hv,_,he⟩ := (m.separate hl 0).split (h 0)
  have hh (x : Face n) : ∀ a, v a ∈ Phase (m.zone x) a := by
    apply propagate (P := fun y => ∀ a, v a ∈ Phase (m.zone y) a) hv _ (rho_half 0 x)
    intro y i _ _
    have hy : rho y (y+dir i) ≤ 1 := by simp
    exact ⟨(m.compatible hl (m.adjacent hy)).transfer he (h _),
      (m.compatible hl (m.adjacent ((rho_symm _ _).trans_le hy))).transfer he (h _)⟩
  rw [← he]
  apply Submodule.sum_mem
  intro a _
  apply global_phase (a := a)
  intro x
  refine ⟨m.zone x,?_,hh x a⟩
  intro e h₁
  exact m.contains x (support_mem.mpr ((support_mem.mp h₁).trans (by norm_num [R])))

end Mesh

end Kagome.Gap

namespace Kagome.Gap

/-! Bound the total negative part of the mixed terms in the square
of the sum. Distant projectors commute exactly. -/

variable {X : Type} [Fintype X] {S T : Color → Space X} {U V W : Space X}
    {ψ φ : Wave X} {a b : Color}

theorem comm_neg (h : Commute (proj U) (proj V)) : Commute (proj Uᗮ) (proj Vᗮ) := by
  apply LinearMap.ext
  intro u
  simp only [mul_apply_eq_comp,proj_compl,map_sub,swap h]
  abel

theorem comm_pairing (h : Commute (proj U) (proj V)) (ψ : Wave X) :
    0 ≤ pairing (proj U ψ) (proj V ψ) := by
  have he : pairing (proj U ψ) (proj V ψ) = rayleigh (proj V) (proj U ψ) := by
    unfold pairing rayleigh
    rw [← swap h,← proj_symm U,proj_self (proj_mem U _)]
  rw [he,ray_proj]
  positivity

theorem mass_sum {I : Type} [Fintype I] (f : I → Wave X) :
    ‖∑ i, f i‖^2 = ∑ i, ∑ j, pairing (f i) (f j) := by
  rw [← pairing_self]
  simp only [pairing,sum_inner,inner_sum,Complex.re_sum]
  exact sum_comm

variable {n : ℕ} {x y : Face n}

def neighbour (p : Face n → ℝ) (x y : Face n) :=
  if rho x y ≤ 8*R then p y else 0

theorem sum_neighbours {p : Face n → ℝ} (hp : ∀ x, 0 ≤ p x) :
    ∑ x, ∑ y, neighbour p x y ≤ 2^42 * ∑ x, p x := by
  simp only [neighbour,← sum_filter]
  exact (sum_box_le (8*R) hp).trans (mul_le_mul_of_nonneg_right
    (by norm_num [R]) (sum_nonneg fun _ _ => hp _))

theorem sum_bound (f : Face n → Wave (Site n)) (p : Face n → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hc : ∀ x y, (if x = y then p x else 0) - slack*(neighbour p x y + neighbour p y x) ≤
      pairing (f x) (f y)) :
    ∑ x, p x ≤ 2*‖∑ x, f x‖^2 := by
  have hs := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hc x y
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib] at hs
  have hd : (∑ x, ∑ y : Face n, if x = y then p x else 0) = ∑ x, p x := by simp
  have he : (∑ x, ∑ y, neighbour p y x) = ∑ x, ∑ y, neighbour p x y := sum_comm
  rw [hd,he,← mass_sum] at hs
  have hn : 0 ≤ ∑ x, p x := sum_nonneg fun _ _ => hp _
  unfold slack at hs
  linarith only [hs,hn,sum_neighbours hp]

namespace Mesh

variable (m : Mesh n)

def Q (x : Face n) := proj (Joint (m.zone x))ᗮ
def B := ∑ x, m.Q x

theorem pair_bound (hl : Large n) (ψ : Wave (Site n)) (x y : Face n) :
    let p := fun z => ‖m.Q z ψ‖^2
    (if x = y then p x else 0) - slack*(neighbour p x y + neighbour p y x) ≤
      pairing (m.Q x ψ) (m.Q y ψ) := by
  dsimp only
  have hd := slack_pos
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl,pairing_self]
    apply sub_le_self
    simp only [neighbour,rho_self,Nat.zero_le,ite_true]
    positivity
  rw [ite_eq_right he,zero_sub]
  by_cases hr : rho x y ≤ 8*R
  · simp only [neighbour,hr,(rho_symm y x).trans_le hr,ite_true]
    by_cases ht : Disjoint (m.zone x) (m.zone y)
    · exact le_trans (neg_nonpos.mpr (by positivity))
        (comm_pairing (comm_neg (joint_disjoint ht)) ψ)
    have ha := (m.compatible hl (m.share ht)).glue.pair ψ
    change -(slack * (‖m.Q x ψ‖^2 + ‖m.Q y ψ‖^2)) ≤ 2 * pairing (m.Q x ψ) (m.Q y ψ) at ha
    linarith only [ha,mul_nonneg hd.le (add_nonneg (sq_nonneg ‖m.Q x ψ‖) (sq_nonneg ‖m.Q y ψ‖))]
  have hn : ¬rho y x ≤ 8*R := by rwa [rho_symm]
  simp only [neighbour,hr,hn,ite_false,add_zero,mul_zero,neg_zero]
  exact comm_pairing (comm_neg (joint_disjoint (m.far (lt_of_not_ge hr)))) ψ

end Mesh

end Kagome.Gap

namespace Kagome.Gap

/-! Two particles of different edge types outside the patch single
out one colour. The projection onto the orthogonal complement of the
three local phases must annihilate every such marked component. -/

variable {n : ℕ} {V W : Finset (Site n)} {a b : Color} {x y : Face n}
    {ψ φ : Wave (Site n)} {A : Op (Site n)} {s : Finset (Site n)} {e f : Site n}

structure Clean (x : Face n) (ψ : Wave (Site n)) : Prop where
  good : ∀ s, ψ s ≠ 0 → ∃ a, Good s a x radius
  inc : ∀ v ∈ window x radius, incidence v ψ = 0

def Marker (x : Face n) (e : Site n) := 5*R ≤ rho x e.1 ∧ rho x e.1 ≤ 9*R

theorem Marker.out (h : Marker x e) (hv : V ⊆ support x (4*R)) : e ∉ V := by
  intro he
  have := support_mem.mp (hv he)
  have := h.1
  unfold R at *
  omega

theorem Marker.ne (h : Marker x e) (hf : rho x f.1 ≤ 4*R+3) : f ≠ e := by
  rintro rfl
  have := h.1
  unfold R at *
  omega

theorem Marker.test (h : Marker x e) (hg : Good s a x radius) (he : e ∈ s) : touches a e :=
  hg.particle he (h.2.trans (by norm_num [radius,R]))

theorem select_color (h : color e.1 ≠ color f.1) : ∃ a, ∀ b, touches b e → touches b f → b = a := by
  simp only [touches,color_tip]
  exact (show ∀ u v : Color, u ≠ v → ∃ a, ∀ b, (u=b ∨ u+1=b) →
    (v=b ∨ v+1=b) → b=a by decide) _ _ h

theorem commute_inc {v : Vertex n} (h : ∀ i, Commute A (ann (tri v i))) :
    Commute A (incidence v) := Commute.sum_right _ _ _ fun _ _ => h _

theorem marked_inc (h : Marker x e) {v : Vertex n} (hv : v ∈ window x (4*R+2)) :
    Commute (occ e) (incidence v) :=
  commute_inc fun i => ((free_ann (h.ne (f := tri v i)
    ((near (window_mem.mp hv) (rho_cell v i)).trans (by omega)))).occ).symm

theorem occ_test (h : occ e ψ s ≠ 0) : e ∈ s ∧ ψ s ≠ 0 := by
  by_cases he : e ∈ s
  · exact ⟨he,by simpa [occ_apply,he] using h⟩
  simp [occ_apply,he] at h

theorem Clean.marked (hc : Clean x ψ) (hv : V ⊆ support x (4*R)) (he : Marker x e)
    (hf : Marker x f) (hn : color e.1 ≠ color f.1) : occ e (occ f ψ) ∈ Joint V := by
  obtain ⟨a,ha⟩ := select_color hn
  apply le_iSup (Phase V) a
  apply phase_local hv
  · intro v ht
    rw [← swap (marked_inc he ht),← swap (marked_inc hf ht)]
    rw [hc.inc v (window_mem.mpr ((window_mem.mp ht).trans (by norm_num [radius,R]))),
      map_zero,map_zero]
  intro s hs
  obtain ⟨hes,hs'⟩ := occ_test hs
  obtain ⟨hfs,hs''⟩ := occ_test hs'
  obtain ⟨b,hb⟩ := hc.good _ hs''
  exact ha b (he.test hb hes) (hf.test hb hfs) ▸ hb

theorem free_out (h : e ∉ V) : FreeAt (proj (Joint V)ᗮ) e := by
  have hc {T : Op (Site n)} (ht : Commute (proj (Joint V)) T) :
      Commute (proj (Joint V)ᗮ) T := by
    apply LinearMap.ext
    intro u
    rw [mul_apply_eq_comp,mul_apply_eq_comp,proj_compl,proj_compl,map_sub,swap ht]
  exact ⟨hc (free_joint h).1,hc (free_joint h).2⟩

theorem Clean.monochrome (hc : Clean x ψ) (hv : V ⊆ support x (4*R))
    (hs : proj (Joint V)ᗮ ψ s ≠ 0) (he : Marker x e) (hf : Marker x f)
    (hes : e ∈ s) (hfs : f ∈ s) : color e.1 = color f.1 := by
  by_contra hn
  have hz : occ e (occ f (proj (Joint V)ᗮ ψ)) = 0 := by
    rw [← swap (free_out (hf.out hv)).occ,← swap (free_out (he.out hv)).occ,
      proj_compl,proj_self (hc.marked hv he hf hn),sub_self]
  exact hs (by simpa [occ_apply,hes,hfs] using congrArg (fun u : Wave (Site n) => u s) hz)

end Kagome.Gap

namespace Kagome.Gap

/-! Recover the local three-colour space from good configurations
and exact incidence equations in a larger window. Two exterior annuli
provide markers. An incidence equation rules out a one-type remainder. -/

variable {n : ℕ} {V W : Finset (Site n)} {a b : Color} {x y : Face n}
    {ψ φ : Wave (Site n)} {A : Op (Site n)} {s : Finset (Site n)} {e f : Site n}

theorem Clean.witness (hl : Large n) (hc : Clean x ψ) (hv : V ⊆ support x (4*R))
    (hs : proj (Joint V)ᗮ ψ s ≠ 0) {t : ℕ} (h₁ : 6*R ≤ t) (h₂ : t ≤ 8*R) :
    ∃ e ∈ s, t ≤ rho x e.1 + 2 ∧ rho x e.1 ≤ t + 2 := by
  have ht : rho x (axial x t) = t := rho_axial x (by unfold Large M at hl; unfold R at h₂;omega)
  obtain ⟨r,hr,ha⟩ := lift_support hs
  obtain ⟨a,hg⟩ := hc.good r hr
  obtain ⟨z,hz,hc'⟩ := nearby_color (axial x t) a
  have hy := near ht.le hz
  obtain ⟨e,he,hi⟩ := (hg z (hy.trans (by unfold R at h₂;unfold radius;omega))).hit hc'
  have hg' := near hz hi.near
  rw [rho_symm] at hg'
  have hh := near (le_refl (rho x e.1)) hg'
  rw [ht] at hh
  have hu : Marker x e := by
    have := near hy hi.near
    unfold Marker R at *
    omega
  exact ⟨e,(ha e (free_out (hu.out hv)).occ).mp he,hh,(near hy hi.near).trans (by omega)⟩

theorem Clean.no_remainder (hl : Large n) (hc : Clean x ψ) (hv : V ⊆ support x (4*R)) :
    proj (Joint V)ᗮ ψ = 0 := by
  apply PiLp.ext
  intro s
  change proj (Joint V)ᗮ ψ s = 0
  by_contra hs
  obtain ⟨e,he,he₁,he₂⟩ := hc.witness hl hv hs (t := 6*R) le_rfl (by norm_num [R])
  obtain ⟨f,hf,hf₁,hf₂⟩ := hc.witness hl hv hs (t := 8*R) (by norm_num [R]) le_rfl
  have h₁ : Marker x e := by unfold R at *; unfold Marker R;omega
  have h₂ : Marker x f := by unfold R at *; unfold Marker R;omega
  let v := pivot e
  have ht : tri v e.2 = e := tri_pivot e
  have hh (i : Fin 3) : rho e.1 (tri v i).1 ≤ 1 := by
    simpa only [ht] using rho_triangle v e.2 i
  have bounded (i : Fin 3) :
      Marker x (tri v i) ∧ rho x (tri v i).1 ≤ 6*R+3 := by
    have hg := near he₂ (hh i)
    have hb := rho_tri x (tri v i).1 e.1
    rw [rho_symm (tri v i).1] at hb
    have := hh i
    unfold R at *
    unfold Marker R
    omega
  let φ := occ f (proj (Joint V)ᗮ ψ)
  have hg : φ s ≠ 0 := by simpa [φ,occ_apply,hf] using hs
  have hi : incidence v φ = 0 := by
    have h₃ : Commute (occ f) (incidence v) := by
      apply commute_inc
      intro i
      have hn : tri v i ≠ f := by
        intro h
        have := (bounded i).2
        rw [h] at this
        unfold R at *
        omega
      exact (free_ann hn).occ.symm
    have h₄ : Commute (proj (Joint V)ᗮ) (incidence v) :=
      commute_inc fun i => (free_out ((bounded i).1.out hv)).1
    have hx : v ∈ window x radius :=
      window_mem.mpr ((near he₂ (rho_pivot e)).trans (by norm_num [R,radius]))
    rw [show φ = occ f (proj (Joint V)ᗮ ψ) from rfl,← swap h₃,← swap h₄,hc.inc v hx,map_zero,map_zero]
  have hq := hc.monochrome hv hs h₁ h₂ he hf
  have hzero (i : Fin 3) (hne : i ≠ e.2) : ann (tri v i) φ = 0 := by
    apply ann_silent
    intro r hr hi
    obtain ⟨hf',hr'⟩ := occ_test hr
    have hm := hc.monochrome hv hr' (bounded i).1 h₂ hi hf'
    apply hne
    apply Jet.tri_unique_color v
    change color (tri v i).1 = color (tri v e.2).1
    rw [ht,hm,hq]
  rw [incidence,LinearMap.sum_apply,sum_eq_single e.2 (fun i _ => hzero i)
    (by simp),ht] at hi
  exact ann_empty hi hg he

theorem joint_error (hl : Large n) (hv : V ⊆ support x (4*R)) (ψ : Wave (Site n)) :
    ‖proj (Joint V)ᗮ ψ‖^2 ≤ K₀ * (weight ψ (Bad x radius) + energy ψ (window x radius)) := by
  obtain ⟨h₁,h₂⟩ := region_sizes x (r := radius) (by norm_num [radius,M])
  apply compare_local (window_supported x _) h₁ h₂ (proj_norm _)
  intro φ hg hi
  have hc : Clean x φ := ⟨fun s hs => Classical.not_forall_not.mp (hg s hs),hi⟩
  exact hc.no_remainder hl hv

end Kagome.Gap
