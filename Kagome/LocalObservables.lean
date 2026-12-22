module

public import Kagome.Thresholds

/-!
# Symmetric orthogonalization and local observables

Compute the signed Gram matrix, construct a translation-covariant
orthonormal basis, and control the contribution of other colours to
commutators and bounded local measurements.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Basis

/-! Translation covariance and the exact signed Gram matrix.
The translated configurations are permutations of all down-spin subsets. -/

variable {n : ℕ}

theorem tip_shift (x : Face n) (e : Site n) : tip (shift x e) = tip e + x :=
  add_right_comm _ _ _

theorem shifted (x : Face n) (a : Color) (s : Finset (Site n)) :
    Fits (a + color x) (move x s) ↔ Fits a s := by
  have he (e : Site n) : owner (a+color x) (shift x e) = owner a e + x := by
    simp only [owner,tip_shift,show (shift x e).1 = e.1+x from rfl,color_add,
      add_left_inj,ite_add]
  have ht (e : Site n) : touches (a+color x) (shift x e) ↔ touches a e := by
    simp only [touches,tip_shift,show (shift x e).1 = e.1+x from rfl,color_add,add_left_inj]
  have ho : (move x s).image (owner (a+color x)) = palette n (a+color x) ↔
      s.image (owner a) = palette n a := by
    rw [Finset.ext_iff,Finset.ext_iff,← (Equiv.addRight x).forall_congr_right]
    simp only [move,Equiv.finsetCongr_apply,map_eq_image,image_image,mem_image,
      Function.comp_apply,Equiv.coe_toEmbedding,he,show ∀ y, (Equiv.addRight x) y = y+x from fun _ => rfl,
      mem_palette,color_add,add_left_inj]
  rw [Fits,Fits,ho]
  simp only [move,Equiv.finsetCongr_apply,card_map,forall_mem_map,Equiv.coe_toEmbedding,ht]

theorem moved_crystal (x : Face n) (a : Color) (s : Finset (Site n)) :
    crystal n (a+color x) (move x s) = crystal n a s := by
  rw [crystal_amp,crystal_amp,if_congr (shifted x a s) rfl rfl]
  simp only [phase,move,Equiv.finsetCongr_apply,filter_map,Function.comp_def,
    Equiv.coe_toEmbedding,tip_shift,color_add,add_left_inj,card_map]

theorem common_norm (n : ℕ) (a b : Color) : ‖crystal n a‖ = ‖crystal n b‖ := by
  nlinarith [norm_crystal_sq n a,norm_crystal_sq n b,norm_nonneg (crystal n a),
    norm_nonneg (crystal n b)]

theorem moved_omega (x : Face n) (a : Color) (s : Finset (Site n)) :
    omega n (a+color x) (move x s) = omega n a s := by
  simp only [omega,PiLp.smul_apply,moved_crystal,common_norm n (a+color x) a]

theorem moved_inner (x : Face n) (a b : Color) :
    inner ℂ (omega n (a+color x)) (omega n (b+color x)) = inner ℂ (omega n a) (omega n b) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Equiv.sum_comp (move x)]
  simp only [moved_omega]

def signed (n : ℕ) := (common n 0).card * (-1:ℝ)^filled n / 6^filled n

theorem origin (n : ℕ) : inner ℂ (omega n 0) (omega n 1) = (signed n : ℂ) := by
  have he := common_inner n 0
  rw [zero_add] at he
  rw [omega,omega,inner_smul_left,inner_smul_right,he,common_norm n 1 0,map_inv₀,
    Complex.conj_ofReal,← mul_assoc,← sq,inv_pow,← Complex.ofReal_pow,norm_crystal_sq,signed]
  push_cast
  ring

theorem successor (n : ℕ) (a : Color) :
    inner ℂ (omega n a) (omega n (a+1)) = (signed n : ℂ) := by
  have he (b : Color) :
      inner ℂ (omega n (b+1)) (omega n (b+1+1)) = inner ℂ (omega n b) (omega n (b+1)) := by
    simpa only [color_dir] using moved_inner (dir 0 : Face n) b (b+1)
  rcases colors a 0 with ha|ha|ha
  · rw [ha,zero_add,origin]
  · rw [ha,he,zero_add,origin]
  · rw [ha,show (0:Color)+2=0+1+1 by decide,he,he,zero_add,origin]

theorem signed_off (n : ℕ) {a b : Color} (hab : a ≠ b) :
    inner ℂ (omega n a) (omega n b) = (signed n : ℂ) := by
  rcases (show ∀ i j : Color, i ≠ j → j = i+1 ∨ i = j+1 by decide) a b hab with h|h
  · rw [h,successor]
  · rw [← inner_conj_symm,h,successor,Complex.conj_ofReal]

theorem signed_bound (n : ℕ) : |signed n| ≤ (1/2:ℝ)^filled n := by
  have he := (overlap n (zero_ne_one : (0:Color) ≠ 1)).2
  rwa [origin,Complex.norm_real,Real.norm_eq_abs] at he

theorem signed_small (n : ℕ) : |signed n| ≤ (1/4:ℝ) :=
  (signed_bound n).trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (show 2 ≤ filled n by have := filled_lb n; omega)).trans (by norm_num))

end Kagome.Basis

namespace Kagome.Basis

/-! Symmetric orthogonalization. On the average and its orthogonal
complement the Gram eigenvalues are 1 + 2s and 1 - s respectively. -/

def mean (n : ℕ) := (3:ℂ)⁻¹ • ∑ a, omega n a

def residual (n : ℕ) (a : Color) := omega n a - mean n

def adjust (t : ℝ) : ℂ := (Real.sqrt t : ℂ)⁻¹

def basis (n : ℕ) (a : Color) :=
  adjust (1 - signed n) • residual n a + adjust (1 + 2*signed n) • mean n

theorem gram (n : ℕ) (a b : Color) :
    inner ℂ (omega n a) (omega n b) =
      (1 - (signed n:ℂ)) * (if a = b then 1 else 0) + signed n := by
  by_cases h : a = b
  · subst b
    simp [inner_self_eq_norm_sq_to_K]
  simp [h,signed_off n h]

theorem inner_mean (n : ℕ) (a : Color) :
    inner ℂ (omega n a) (mean n) = (1 + 2*(signed n:ℂ))/3 := by
  rw [mean,inner_smul_right,inner_sum]
  simp_rw [gram,sum_add_distrib,← mul_sum]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  simp
  ring

theorem mean_self (n : ℕ) :
    inner ℂ (mean n) (mean n) = (1 + 2*(signed n:ℂ))/3 := by
  conv_lhs => lhs; rw [mean]
  rw [inner_smul_left,sum_inner]
  simp [inner_mean,Color,ZMod.card,map_ofNat]

theorem residual_mean (n : ℕ) (a : Color) : inner ℂ (residual n a) (mean n) = 0 := by
  rw [residual,inner_sub_left,inner_mean,mean_self,sub_self]

theorem mean_residual (n : ℕ) (a : Color) : inner ℂ (mean n) (residual n a) = 0 := by
  rw [← inner_conj_symm,residual_mean,map_zero]

theorem inner_residual (n : ℕ) (a b : Color) :
    inner ℂ (residual n a) (residual n b) =
      (1 - (signed n:ℂ)) * ((if a = b then 1 else 0) - 1/3) := by
  rw [residual,inner_sub_left,mean_residual,sub_zero,residual,inner_sub_right,gram,inner_mean]
  ring

theorem whiten {t : ℝ} (ht : 0 < t) (z : ℂ) :
    adjust t * (conj (adjust t) * ((t:ℂ)*z)) = z := by
  rw [adjust,map_inv₀,Complex.conj_ofReal,← mul_assoc,← sq,inv_pow,← Complex.ofReal_pow,
    Real.sq_sqrt ht.le,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast ht.ne'),one_mul]

theorem orthonormal (n : ℕ) : Orthonormal ℂ (basis n) := by
  rw [orthonormal_iff_ite]
  intro a b
  obtain ⟨hl,hu⟩ := abs_le.mp (signed_small n)
  have h₁ : 0 < 1 - signed n := by linarith
  have h₂ : 0 < 1 + 2*signed n := by linarith
  simp only [basis,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,residual_mean,
    mean_residual,inner_residual,mean_self,mul_zero,zero_add,add_zero]
  have hs : 1 - (signed n:ℂ) = ((1 - signed n:ℝ):ℂ) := by push_cast; rfl
  have he : 1 + 2 * (signed n:ℂ) = ((1 + 2*signed n:ℝ) : ℂ) := by push_cast; rfl
  rw [hs,he,show ((1+2*signed n:ℝ):ℂ)/3 = ((1+2*signed n:ℝ):ℂ) * 3⁻¹ by ring,
    whiten h₁,whiten h₂]
  ring

theorem span_basis (n : ℕ) : Submodule.span ℂ (Set.range (basis n)) = crystals n := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have hm : mean n ∈ crystals n :=
      (crystals n).smul_mem _ (Submodule.sum_mem _ fun i _ => omega_mem n i)
    exact (crystals n).add_mem ((crystals n).smul_mem _ ((crystals n).sub_mem (omega_mem n a) hm))
      ((crystals n).smul_mem _ hm)
  · rw [finrank_span_eq_card (orthonormal n).linearIndependent,ZMod.card,dim_crystals]

theorem basis_moved {n : ℕ} (x : Face n) (a : Color) (s : Finset (Site n)) :
    basis n (a+color x) (move x s) = basis n a s := by
  have hm : mean n (move x s) = mean n s := by
    simp only [mean,PiLp.smul_apply,wave_sum]
    rw [← Equiv.sum_comp (Equiv.addRight (color x)) (fun a => omega n a (move x s))]
    simp only [show ∀ b, (Equiv.addRight (color x)) b = b+color x from fun _ => rfl,moved_omega]
  simp only [basis,residual,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,moved_omega,hm]

theorem reduce_sqrt (t : ℝ) (ht : 0 < t) (z : ℂ) :
    adjust t * ((t:ℂ)*z) = (Real.sqrt t : ℂ) * z := by
  have he : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  apply mul_left_cancel₀ he
  rw [adjust,mul_inv_cancel_left₀ he,← mul_assoc,← sq,← Complex.ofReal_pow,Real.sq_sqrt ht.le]

theorem aligned (n : ℕ) (a : Color) :
    inner ℂ (omega n a) (basis n a) =
      ((Real.sqrt (1-signed n) * (2/3) + Real.sqrt (1+2*signed n) * (1/3) : ℝ) : ℂ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (signed_small n)
  have hr : inner ℂ (omega n a) (residual n a) = ((1-signed n:ℝ):ℂ) * (2/3) := by
    rw [residual,inner_sub_right,inner_self_eq_norm_sq_to_K,norm_omega,inner_mean]
    push_cast
    ring
  have hm : inner ℂ (omega n a) (mean n) = ((1+2*signed n:ℝ):ℂ) * (1/3) := by
    rw [inner_mean]
    push_cast
    ring
  rw [basis,inner_add_right,inner_smul_right,inner_smul_right,hr,hm,
    reduce_sqrt _ (by linarith),reduce_sqrt _ (by linarith)]
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  push_cast
  rfl

theorem sqrt_close (t : ℝ) (ht : 0 ≤ t) : (1 - Real.sqrt t)^2 ≤ (1-t)^2 := by
  have hh : (1 - Real.sqrt t) * (1 + Real.sqrt t) = 1-t := by
    linarith only [Real.sq_sqrt ht]
  rw [← hh,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right
    (Real.sqrt_nonneg _)))

theorem distance_bound (n : ℕ) (a : Color) :
    ‖basis n a - omega n a‖ ≤ 2 * (1/2:ℝ)^filled n := by
  obtain ⟨hl,hu⟩ := abs_le.mp (signed_small n)
  have h₁ : 0 ≤ 1 - signed n := by linarith
  have h₂ : 0 ≤ 1 + 2*signed n := by linarith
  have hd : ‖basis n a - omega n a‖^2 ≤ 2 * signed n ^ 2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),aligned,norm_omega,(orthonormal n).1 a]
    change 1 ^ 2 - 2 * (Real.sqrt (1-signed n)*(2/3) + Real.sqrt (1+2*signed n)*(1/3)) +
      1 ^ 2 ≤ 2 * signed n ^ 2
    linarith only [Real.sq_sqrt h₁,Real.sq_sqrt h₂,sqrt_close _ h₁,sqrt_close _ h₂]
  have he : ‖basis n a - omega n a‖ ≤ 2 * |signed n| := by
    nlinarith only [hd,sq_abs (signed n),sq_nonneg (signed n),abs_nonneg (signed n)]
  exact he.trans (mul_le_mul_of_nonneg_left (signed_bound n) (by norm_num))

end Kagome.Basis

namespace Kagome.LocalGap

open Gap Fold

/-! Occupations outside the support of a local operator still
obey all empty-site constraints. Seen in another colour, this
costs at least one binary choice per untouched ring. -/

variable {n : ℕ} {a b : Color} {t s : Finset (Site n)} {u : Wave (Site n)}

def Allowed (a : Color) (t s : Finset (Site n)) := ∀ e ∈ s, e ∉ t → touches a e

def mass (n : ℕ) := (1/2:ℝ) ^ (filled n / 2)

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass;positivity

theorem mass_limit : Tendsto mass atTop (𝓝 0) := by
  have hh : Tendsto (fun n => filled n / 2) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)
    intro n
    change n ≤ filled n / 2
    have ht : 2*n ≤ filled n := by unfold filled; nlinarith
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).comp hh

def choices (a b : Color) (t : Finset (Site n)) :=
  univ.filter (fun s => Allowed a t s ∧ Fits b s)

theorem common_flag (hab : a ≠ b) {e : Site n} (ha : touches a e) (hb : touches b e) :
    (color (tip e) = b) ↔ a+1 = b := by
  rw [touches,color_tip] at ha hb
  rw [color_tip]
  exact (show ∀ i a b : Color, a ≠ b → (i = a ∨ i+1 = a) → (i = b ∨ i+1 = b) →
    (i+1=b ↔ a+1=b) by decide) _ a b hab ha hb

theorem count_choices (t : Finset (Site n)) (hab : a ≠ b) :
    (choices a b t).card ≤ 3^filled n * 2^t.card := by
  let T := t.image (owner b)
  let I := (↥(palette n b) → Fin 3) × (↥T → Bool)
  let build (f : I) := pack (palette n b) fun x =>
    (if h : x.val ∈ T then f.2 ⟨x.val,h⟩ else decide (a+1=b), f.1 x)
  have hh : choices a b t ⊆ univ.image build := by
    intro s hs
    obtain ⟨ha,hb⟩ := (mem_filter.mp hs).2
    have p : Pattern b (palette n b) s := by simpa only [Pattern,Fits,card_palette] using hb
    obtain ⟨f,rfl⟩ := p.rep
    let h (y : ↥T) : Bool := if hy : y.val ∈ palette n b then (f ⟨y.val,hy⟩).1 else false
    refine mem_image.mpr ⟨(fun x => (f x).2,h),mem_univ _,congrArg (pack (palette n b)) ?_⟩
    funext x
    by_cases hx : x.val ∈ T
    · simp [h,hx,mem_palette.mp x.property]
    let e := rim x.val (f x)
    have he : e ∈ pack (palette n b) f := (mem_pack f).mpr ⟨x,rfl⟩
    have ht : e ∉ t := by
      intro ht
      exact hx (mem_image.mpr ⟨e,ht,rim_owner (mem_palette.mp x.property) (f x)⟩)
    have hi := common_flag hab (ha e he ht) (hb.2.1 e he)
    have hl : label b e = f x := label_rim (mem_palette.mp x.property) (f x)
    simp only [label,hi,show e.2 = (f x).2 from rfl] at hl
    simpa only [dite_eq_right hx] using hl
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [card_univ]
  simp only [I,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_palette,Fintype.card_bool,
    Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) card_image_le)

theorem count_bound (ht : t.card ≤ filled n / 2) (hab : a ≠ b) :
    ((choices a b t).card:ℝ) ≤ mass n * 6 ^ filled n := by
  have hh := count_choices t hab
  have hi : ((choices a b t).card:ℝ) ≤ (3:ℝ)^filled n * 2^t.card := by exact_mod_cast hh
  refine hi.trans ?_
  rw [mass,one_div,inv_pow,le_inv_mul_iff₀ (by positivity),mul_left_comm,← pow_add,
    show (6:ℝ)=3*2 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem allowed_weight (ht : t.card ≤ filled n / 2) (hab : a ≠ b) :
    weight (crystal n b) (Allowed a t) ≤ mass n * ‖crystal n b‖^2 := by
  rw [weight,norm_crystal_sq]
  refine le_trans ?_ (count_bound ht hab)
  unfold choices
  rw [← sum_boole]
  apply le_of_eq
  apply sum_congr rfl
  intro s _
  by_cases h : Allowed a t s <;> by_cases hf : Fits b s <;> simp [crystal_amp,h,hf]

theorem mixed (ht : t.card ≤ filled n / 2) (hab : a ≠ b)
    (hu : ∀ s, u s ≠ 0 → Allowed a t s) :
    ‖inner ℂ (omega n b) u‖^2 ≤ mass n * ‖u‖^2 := by
  have he : inner ℂ (crystal n b) u = inner ℂ (select (Allowed a t) (crystal n b)) u := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro s _
    by_cases hp : u s = 0
    · simp [hp]
    rw [select_apply,ite_eq_left (hu s hp)]
  have hw := allowed_weight ht hab
  rw [← select_mass] at hw
  rw [omega,inner_smul_left,norm_mul,map_inv₀,Complex.conj_ofReal,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,mul_pow,inv_pow,inv_mul_le_iff₀
      (sq_pos_of_pos (norm_pos_iff.mpr (crystal_ne n b))),he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow,mul_left_comm (‖crystal n b‖^2),← mul_assoc (mass n)]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

end Kagome.LocalGap

namespace Kagome.LocalGap

open Gap Fold

/-! The projection onto the entire crystal span becomes negligible
after centering a local variation in one colour. -/

variable {n : ℕ} {a : Color} {t : Finset (Site n)} {u : Wave (Site n)}

theorem expansion (hu : u ∈ crystals n) :
    ∑ a, inner ℂ (Basis.basis n a) u • Basis.basis n a = u := by
  rw [← Basis.span_basis] at hu
  induction hu using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨a,rfl⟩ := hψ
    simp [orthonormal_iff_ite.mp (Basis.orthonormal n),ite_smul]
  | zero => simp
  | add _ _ _ _ h k => simp only [inner_add_right,add_smul,sum_add_distrib,h,k]
  | smul z _ _ h => simp only [inner_smul_right,mul_smul,← Finset.smul_sum,h]

theorem projected (u : Wave (Site n)) :
    ‖proj (crystals n) u‖^2 = ∑ a, ‖inner ℂ (Basis.basis n a) u‖^2 := by
  have hm (a) : Basis.basis n a ∈ crystals n := by
    rw [← Basis.span_basis];exact Submodule.subset_span (Set.mem_range_self a)
  have he (a) : inner ℂ (Basis.basis n a) (proj (crystals n) u) = inner ℂ (Basis.basis n a) u := by
    rw [← proj_symm,proj_self (hm a)]
  rw [← ray_proj,rayleigh,← expansion (proj_mem (crystals n) u),inner_sum,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [he,inner_smul_right,mul_comm,amplitude]
  simp [sq]

theorem nearly_orthogonal (ht : t.card ≤ filled n / 2) (hu : ∀ s, u s ≠ 0 → Allowed a t s)
    (ho : inner ℂ (omega n a) u = 0) (b : Color) :
    ‖inner ℂ (Basis.basis n b) u‖^2 ≤ 10 * mass n * ‖u‖^2 := by
  have hp := mass_pos n
  have hb : ‖inner ℂ (omega n b) u‖^2 ≤ mass n * ‖u‖^2 := by
    by_cases ha : a = b
    · subst b
      rw [ho,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    exact mixed ht ha hu
  have hd : ‖inner ℂ (Basis.basis n b - omega n b) u‖^2 ≤ 4 * mass n * ‖u‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (Basis.distance_bound n b) 2).trans ?_
    rw [mul_pow,← pow_mul,show (2:ℝ)^2 = 4 by norm_num,mass]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) (by norm_num)
  rw [inner_sub_left] at hd
  have hh := norm_sub_norm_le (inner ℂ (Basis.basis n b) u) (inner ℂ (omega n b) u)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add.mp hh) 2
  nlinarith only [hs,hd,hb,sq_nonneg (‖inner ℂ (Basis.basis n b) u - inner ℂ (omega n b) u‖ -
    ‖inner ℂ (omega n b) u‖)]

theorem off_mass (ht : t.card ≤ filled n / 2) (hu : ∀ s, u s ≠ 0 → Allowed a t s)
    (ho : inner ℂ (omega n a) u = 0) :
    (1 - 30 * mass n) * ‖u‖^2 ≤ ‖proj (crystals n)ᗮ u‖^2 := by
  have he := sum_le_sum (s := univ) fun b _ => nearly_orthogonal ht hu ho b
  rw [← projected,sum_const,nsmul_eq_mul,card_univ,ZMod.card,Nat.cast_ofNat] at he
  linarith only [he,proj_split (crystals n) u]

end Kagome.LocalGap

namespace Kagome.LocalGap

open Gap Fold

/-! Pure-colour commutator inequality. The operator A is arbitrary
on the indicated set. Outside it only commutation with S⁺ is needed. -/

variable {n : ℕ} {a : Color} {t : Finset (Site n)} {u v : Wave (Site n)} {Δ h c : ℝ}

def shifted (n : ℕ) (Δ h : ℝ) := ham n Δ h - (line n Δ h : ℂ) • (1 : Op (Site n))

def centered (a : Color) (u : Wave (Site n)) := u - inner ℂ (omega n a) u • omega n a

theorem shifted_zero (hv : v ∈ crystals n) (Δ h : ℝ) : shifted n Δ h v = 0 := by
  rw [shifted,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,
    Module.End.mem_eigenspace_iff.mp (crystal_eigen n Δ h hv),sub_self]

theorem unchanged (u : Wave (Site n)) (hv : v ∈ crystals n) (Δ h : ℝ) :
    rayleigh (shifted n Δ h) (u - v) = rayleigh (shifted n Δ h) u := by
  have hs : (shifted n Δ h).IsSymmetric :=
    (ham_symmetric _ _ _).sub ((show (1 : Op (Site n)).IsSymmetric from fun _ _ => rfl).smul
      (by simp))
  rw [rayleigh,map_sub,shifted_zero hv,sub_zero,inner_sub_left,← hs v,shifted_zero hv,
    inner_zero_left,sub_zero]
  rfl

theorem shift_form (Δ h : ℝ) (u : Wave (Site n)) :
    rayleigh (shifted n Δ h) u = rayleigh (ham n Δ h) u - line n Δ h * ‖u‖^2 := by
  rw [shifted,ray_sub,ray_smul,ray_one]

theorem full_bound (hg : ExcitationBound n Δ h c) (u : Wave (Site n)) :
    c * ‖proj (crystals n)ᗮ u‖^2 ≤ rayleigh (shifted n Δ h) u := by
  have he := hg _ (proj_mem (crystals n)ᗮ u)
  rw [add_mul,← le_sub_iff_add_le',← shift_form,proj_compl,unchanged _ (proj_mem _ _)] at he
  rwa [proj_compl]

theorem unoccupied {e : Site n} (he : ¬touches a e) : ann e (omega n a) = 0 := by
  simp [omega,crystal_eq,ann_tile,he]

theorem local_support {A : Op (Site n)} (ha : ∀ e ∉ t, Commute A (ann e)) (a : Color)
    (s : Finset (Site n)) (hs : centered a (A (omega n a)) s ≠ 0) : Allowed a t s := by
  intro e he ht
  by_contra h
  have hz : ann e (centered a (A (omega n a))) = 0 := by
    rw [centered,map_sub,← swap (ha e ht),map_smul,unoccupied h,map_zero,smul_zero,sub_zero]
  exact ann_empty hz hs he

theorem centered_orth (a : Color) (u : Wave (Site n)) : inner ℂ (omega n a) (centered a u) = 0 := by
  simp [centered,inner_self_eq_norm_sq_to_K]

theorem centered_sq (a : Color) (u : Wave (Site n)) :
    ‖centered a u‖^2 = ‖u‖^2 - ‖inner ℂ (omega n a) u‖^2 := by
  rw [centered,norm_sub_sq (𝕜 := ℂ),inner_smul_right,mul_comm (inner ℂ (omega n a) u),amplitude,
    norm_smul,norm_omega,mul_one]
  simp [sq]
  ring

theorem commutator (n : ℕ) (Δ h : ℝ) (A : Op (Site n)) (a : Color) :
    rayleigh (shifted n Δ h) (centered a (A (omega n a))) =
      (inner ℂ (A (omega n a)) ((ham n Δ h * A - A * ham n Δ h) (omega n a))).re := by
  rw [centered,unchanged _ ((crystals n).smul_mem _ (omega_mem n a)),rayleigh,shifted,
    LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,LinearMap.sub_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,
    Module.End.mem_eigenspace_iff.mp (crystal_eigen n Δ h (omega_mem n a)),map_smul]

theorem local_bound {d : ℝ} (hg : ExcitationBound n Δ h d) (hd : 0 ≤ d)
    (hc : c ≤ d * (1-30*mass n)) : LocalBound n Δ h c := by
  intro a t A ht ha
  rw [← centered_sq,← commutator]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (off_mass ht (local_support ha a) (centered_orth _ _)) hd).trans
      (full_bound hg _))

theorem pure_local_gap (hΔ : -(1/2) < Δ) (hm : 0 < hs Δ - h) (ht : hs Δ - h < width Δ)
    (hc : c < min (hs Δ - h) (min (width Δ - (hs Δ - h)) (neutralGap Δ))) :
    ∀ᶠ n in atTop, LocalBound n Δ h c := by
  have hl := (tendsto_const_nhds (x := hs Δ - h)).min
    (((finite_limit hΔ).sub_const (hs Δ - h)).min (tendsto_const_nhds (x := neutralGap Δ)))
  have he := hl.mul ((mass_limit.const_mul 30).const_sub 1)
  rw [mul_zero,sub_zero,mul_one] at he
  filter_upwards [he.eventually (lt_mem_nhds hc),(finite_limit hΔ).eventually (lt_mem_nhds ht)]
    with n hn hw
  have hp := lt_min hm (lt_min (sub_pos.mpr (show hs Δ - h < finiteWidth n Δ from hw))
    (neutral_pos hΔ))
  refine local_bound ?_ hp.le (le_of_lt hn)
  exact (crossing n hΔ).1.excitation hΔ hp.le (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))

end Kagome.LocalGap

namespace Kagome.LocalGap

open Gap Fold

/-! The colours are distinguished by single-site measurements.
Every bounded local measurement in a coherent crystal superposition
is approximated by a common classical mixture. -/

variable {n : ℕ} {a b : Color} {e : Site n} {t : Finset (Site n)} {u : Wave (Site n)}
    {A : Op (Site n)}

theorem one_site (a : Color) (e : Site n) :
    rayleigh (occ e) (omega n a) = if touches a e then 1/6 else 0 := by
  have ht : rayleigh (occ e) (omega n a) = ‖ann e (omega n a)‖^2 := by
    rw [rayleigh,occ,cre,mul_apply_eq_comp,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [ht]
  by_cases h : touches a e
  · have hm : owner a e ∈ palette n a := mem_palette.mpr ((owns _ _).mpr h)
    have hh : ‖(if color (tip e) = a then (-1:ℂ) else 1)‖ = 1 := by split <;> simp
    rw [ite_eq_left h,omega,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,mul_pow,inv_pow,norm_crystal_sq,crystal_eq,ann_tile,ite_eq_left ⟨h,hm⟩,norm_smul,
      hh,one_mul,norm_tile_sq (erase_subset _ _),card_erase_of_mem hm,card_palette,
      inv_mul_eq_div,div_eq_div_iff (by positivity) (by norm_num),one_mul]
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ filled n by have := filled_lb n; omega)]
  rw [ite_eq_right h,unoccupied h,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem cross_element (ht : t.card ≤ filled n / 2) (ha : ∀ e ∉ t, Commute A (ann e))
    (hn : ∀ ψ, ‖A ψ‖ ≤ ‖ψ‖) (hab : a ≠ b) :
    ‖inner ℂ (omega n a) (A (omega n b))‖ ≤ Real.sqrt (mass n) := by
  have he (s : Finset (Site n)) (hs : A (omega n b) s ≠ 0) : Allowed b t s := by
    intro e he hm
    by_contra h
    exact ann_empty (by rw [← swap (ha e hm),unoccupied h,map_zero]) hs he
  have h := hn (omega n b)
  rw [norm_omega] at h
  apply Real.le_sqrt_of_sq_le
  exact (mixed ht hab.symm he).trans
    (mul_le_of_le_one_right (mass_pos n).le (pow_le_one₀ (norm_nonneg _) h))

def error (n : ℕ) := 4 * (1/2:ℝ)^filled n + Real.sqrt (mass n)

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (1/2:ℝ)^filled n) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity)
      (fun _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self _ 2)) mass_limit
  have hh := (ht.const_mul 4).add mass_limit.sqrt
  rw [mul_zero,Real.sqrt_zero,add_zero] at hh
  exact hh

/-- Changing to the orthonormal basis controls every matrix element of a contraction. -/
theorem change_basis (a b : Color) (hn : ∀ ψ, ‖A ψ‖ ≤ ‖ψ‖) :
    ‖inner ℂ (Basis.basis n a) (A (Basis.basis n b)) -
      inner ℂ (omega n a) (A (omega n b))‖ ≤ 4 * (1/2:ℝ)^filled n := by
  have h₁ := norm_inner_le_norm (𝕜 := ℂ) (Basis.basis n a - omega n a) (A (Basis.basis n b))
  rw [inner_sub_left] at h₁
  have he := h₁.trans ((mul_le_of_le_one_right (norm_nonneg _) ((hn _).trans_eq
    ((Basis.orthonormal n).1 b))).trans (Basis.distance_bound n a))
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) (omega n a) (A (Basis.basis n b - omega n b))
  rw [norm_omega,one_mul] at h₂
  have hh := h₂.trans ((hn _).trans (Basis.distance_bound n b))
  rw [map_sub,inner_sub_right] at hh
  refine ((norm_sub_le_norm_sub_add_norm_sub _
    (inner ℂ (omega n a) (A (Basis.basis n b))) _).trans (add_le_add he hh)).trans_eq ?_
  ring

theorem entry_diff (a b : Color) (ht : t.card ≤ filled n / 2) (ha : ∀ e ∉ t, Commute A (ann e))
    (hn : ∀ ψ, ‖A ψ‖ ≤ ‖ψ‖) :
    ‖inner ℂ (Basis.basis n a) (A (Basis.basis n b)) -
      (if a = b then inner ℂ (omega n a) (A (omega n a)) else 0)‖ ≤ error n := by
  have h₃ : ‖inner ℂ (omega n a) (A (omega n b)) -
      (if a = b then inner ℂ (omega n a) (A (omega n a)) else 0)‖ ≤ Real.sqrt (mass n) := by
    by_cases h : a = b
    · simp [h,Real.sqrt_nonneg]
    rw [ite_eq_right h,sub_zero]
    exact cross_element ht ha hn h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (omega n a) (A (omega n b))) _).trans ?_
  exact add_le_add (change_basis a b hn) h₃

theorem mixture (hu : u ∈ crystals n) (hp : ‖u‖ = 1) :
    ∃ p : Color → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ (t : Finset (Site n)) (A : Op (Site n)), t.card ≤ filled n / 2 →
      (∀ e ∉ t, Commute A (ann e)) → (∀ ψ, ‖A ψ‖ ≤ ‖ψ‖) →
        ‖inner ℂ u (A u) - ∑ a, (p a:ℂ) * inner ℂ (omega n a) (A (omega n a))‖ ≤ 9 * error n := by
  let c (a) := inner ℂ (Basis.basis n a) u
  refine ⟨fun a => ‖c a‖^2,fun a => sq_nonneg _,?_,?_⟩
  · simp only [c,← projected,proj_self hu,hp,one_pow]
  intro t A ht ha hn
  let d (a b : Color) := if a = b then inner ℂ (omega n a) (A (omega n a)) else 0
  let r (a b : Color) := conj (c a) * (c b * (inner ℂ (Basis.basis n a) (A (Basis.basis n b)) - d a b))
  have hc (a) : ‖c a‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq
    (by rw [hp,(Basis.orthonormal n).1,mul_one])
  have hr (a b : Color) : ‖r a b‖ ≤ error n := by
    unfold r
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (by positivity) (hc a)).trans
      ((mul_le_of_le_one_left (by positivity) (hc b)).trans (entry_diff a b ht ha hn))
  have hd (a) :
      ∑ b, conj (c a) * (c b * d a b) = ((‖c a‖^2:ℝ):ℂ) * inner ℂ (omega n a) (A (omega n a)) := by
    simp only [d,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,← mul_assoc]
    rw [mul_comm (conj (c a)),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have he : ∑ a, ∑ b, r a b = inner ℂ u (A u) -
      ∑ a, ((‖c a‖^2:ℝ):ℂ) * inner ℂ (omega n a) (A (omega n a)) := by
    simp only [r,mul_sub,sum_sub_distrib,hd]
    congr 1
    conv_rhs => rw [← expansion hu]
    simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,c,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  rw [← he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun b _ => hr a b)).trans_eq ?_)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Kagome.LocalGap
