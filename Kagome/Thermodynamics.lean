module

public import Kagome.FieldGap

/-!
# The energy density and the thermodynamic plateau width

Compare periodic sizes through common covers. An explicit two-particle
trial state on each occupied hexagon bounds the endpoint from above.
The set of nonnegative offsets of agreement with the line is closed.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Fold

open Gap

/-! A copy of the spin system is specified by a permutation of sites.
Freeze the exterior occupations and restrict to one copy. The squared
norm decomposes exactly over these restrictions. -/

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq X] [DecidableEq Y] (p : Y ≃ I × X) (i : I)

def configs : Finset Y ≃ (I → Finset X) where
  toFun s i := univ.filter fun x => p.symm (i,x) ∈ s
  invFun t := univ.filter fun y => (p y).2 ∈ t (p y).1
  left_inv s := by ext; simp
  right_inv t := by ext; simp

omit [Fintype I] [DecidableEq I] in
theorem configs_mem (s : Finset Y) (x : X) :
    x ∈ configs p s i ↔ p.symm (i,x) ∈ s := by simp [configs]

abbrev Outer (X : Type) (i : I) := {j : I // j ≠ i} → Finset X

def partition : Finset Y ≃ Finset X × Outer X i :=
  (configs p).trans (Equiv.funSplitAt i _)

def joinAt (z : Outer X i) (s : Finset X) := (partition p i).symm (s,z)

omit [Fintype I] in
theorem join_here (z : Outer X i) (s : Finset X) :
    configs p (joinAt p i z s) i = s := by
  exact congrArg Prod.fst ((partition p i).apply_symm_apply (s,z))

omit [Fintype I] in
theorem join_there (z : Outer X i) (s : Finset X) (j : I) (h : j ≠ i) :
    configs p (joinAt p i z s) j = z ⟨j,h⟩ := by
  exact congrFun (congrArg Prod.snd ((partition p i).apply_symm_apply (s,z))) ⟨j,h⟩

omit [Fintype I] in
theorem join_mem (z : Outer X i) (s : Finset X) (x : X) :
    p.symm (i,x) ∈ joinAt p i z s ↔ x ∈ s := by
  rw [← configs_mem,join_here]

omit [Fintype I] in
theorem join_insert (z : Outer X i) (s : Finset X) (x : X) :
    insert (p.symm (i,x)) (joinAt p i z s) = joinAt p i z (insert x s) := by
  apply (configs p).injective
  ext j y
  by_cases h : j = i
  · subst j
    rw [configs_mem,join_here,mem_insert,join_mem,mem_insert]
    simp
  · rw [configs_mem,join_there p i z _ j h,mem_insert,← configs_mem,join_there p i z _ j h]
    simp [h]

def slice (z : Outer X i) : Wave Y →ₗ[ℂ] Wave X where
  toFun ψ := WithLp.toLp 2 fun s => ψ (joinAt p i z s)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [Fintype I] in
theorem slice_apply (z : Outer X i) (u : Wave Y) (s : Finset X) :
    slice p i z u s = u (joinAt p i z s) := rfl

theorem slice_mass (u : Wave Y) : ∑ z, ‖slice p i z u‖^2 = ‖u‖^2 := by
  simp only [wave_mass,slice_apply]
  rw [sum_comm,← (partition p i).symm.sum_comp (fun s => ‖u s‖^2),Fintype.sum_prod_type]
  rfl

omit [Fintype I] in
theorem slice_ann (z : Outer X i) (x : X) (u : Wave Y) :
    slice p i z (ann (p.symm (i,x)) u) = ann x (slice p i z u) := by
  apply PiLp.ext
  intro s
  simp [slice_apply,ann_apply,join_mem,join_insert]

omit [Fintype I] in
theorem slice_occ (z : Outer X i) (x : X) (u : Wave Y) :
    slice p i z (occ (p.symm (i,x)) u) = occ x (slice p i z u) := by
  apply PiLp.ext
  intro s
  simp [slice_apply,occ_apply,join_mem]

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Arbitrarily permuted identical copies, with the same total
squared norm as the input. The construction also covers the zero vector. -/

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq X] [DecidableEq Y] (p : Y ≃ I × X) (i : I)

def tensorPower (ψ : Wave X) : Wave Y :=
  WithLp.toLp 2 fun s => ∏ j, ψ (configs p s j)

omit [DecidableEq I] in
theorem power_ne {ψ : Wave X} (h : ψ ≠ 0) : tensorPower p ψ ≠ 0 := by
  have hh : ∃ s, ψ s ≠ 0 := by
    by_contra! hn
    exact h (PiLp.ext hn)
  obtain ⟨s,hs⟩ := hh
  intro h₀
  have hu := congrArg (fun u : Wave Y => u ((configs p).symm fun _ => s)) h₀
  have hz : (∏ _j : I, ψ s) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hs
  exact hz (by simpa [tensorPower] using hu)

theorem power_slice (ψ : Wave X) (z : Outer X i) :
    ∃ a : ℂ, slice p i z (tensorPower p ψ) = a • ψ := by
  refine ⟨∏ j ∈ univ.erase i, ψ (configs p (joinAt p i z ∅) j),?_⟩
  apply PiLp.ext
  intro s
  rw [slice_apply,PiLp.smul_apply,smul_eq_mul]
  change (∏ j, ψ (configs p (joinAt p i z s) j)) = _
  rw [← prod_erase_mul _ _ (mem_univ i),join_here]
  congr 1
  exact prod_congr rfl fun j hj => by
    rw [join_there p i z s j (mem_erase.mp hj).1,join_there p i z ∅ j (mem_erase.mp hj).1]

structure Copies (p : Y ≃ I × X) (ψ : Wave X) (u : Wave Y) : Prop where
  norm : ‖u‖ = ‖ψ‖
  localize : ∀ i (z : Outer X i), ∃ a : ℂ, slice p i z u = a • ψ

theorem copies_exist (ψ : Wave X) : ∃ u, Copies p ψ u := by
  by_cases hp : ψ = 0
  · subst ψ
    exact ⟨0,by constructor <;> simp⟩
  let c : ℂ := ((‖ψ‖ / ‖tensorPower p ψ‖ : ℝ) : ℂ)
  refine ⟨c • tensorPower p ψ,?_,?_⟩
  · rw [norm_smul,show ‖c‖ = ‖ψ‖ / ‖tensorPower p ψ‖ by
      unfold c; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (power_ne p hp))
  intro j z
  obtain ⟨a,ha⟩ := power_slice p j ψ z
  exact ⟨c*a,by rw [map_smul,ha,smul_smul]⟩

variable {p} {ψ : Wave X} {u : Wave Y}

theorem Copies.test (h : Copies p ψ u) (i : I) (T : Op X) :
    ∑ z, ‖T (slice p i z u)‖^2 = ‖T ψ‖^2 := by
  choose a ha using h.localize i
  simp only [ha,map_smul,norm_smul,mul_pow,← sum_mul]
  by_cases hp : ψ = 0
  · simp [hp]
  have hh := slice_mass p i u
  rw [h.norm] at hh
  simp only [ha,norm_smul,mul_pow,← sum_mul] at hh
  have he : (∑ z, ‖a z‖^2) = 1 := by
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)) (hh.trans (one_mul _).symm)
  rw [he,one_mul]

theorem Copies.site (h : Copies p ψ u) (i : I) (e : X) :
    ‖ann (p.symm (i,e)) u‖^2 = ‖ann e ψ‖^2 := by
  rw [← slice_mass p i]
  simp_rw [slice_ann]
  exact h.test _ _

theorem Copies.pair (h : Copies p ψ u) (i : I) (e f : X) :
    ‖ann (p.symm (i,e)) u + ann (p.symm (i,f)) u‖^2 = ‖ann e ψ + ann f ψ‖^2 := by
  rw [← slice_mass p i]
  simp_rw [map_add,slice_ann]
  exact h.test i (ann e + ann f)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The cost of a single triangle is comparable to the squared
incidence amplitude. These estimates apply to unnormalised inputs. -/

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} {Δ : ℝ}

def scale (Δ : ℝ) := 1 + |Δ|

theorem scale_pos (Δ : ℝ) : 0 < scale Δ := by unfold scale; positivity

theorem number_count (u : Wave X) : rayleigh (number _) u = ∑ x, ‖ann x u‖^2 := by
  rw [number,ray_sum]
  apply sum_congr rfl
  intro x _
  rw [rayleigh,occ,cre,mul_apply_eq_comp,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem ann_le (x : X) (u : Wave X) : ‖ann x u‖^2 ≤ ‖u‖^2 := by
  rw [ann_mass];exact weight_le _ _

omit [DecidableEq X] in
theorem add_sq (u v : Wave X) : ‖u+v‖^2 ≤ 2*(‖u‖^2 + ‖v‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [sq_nonneg (‖u‖-‖v‖)]

theorem incidence_le (v : Vertex n) (ψ : Wave (Site n)) :
    ‖incidence v ψ‖^2 ≤ 9*‖ψ‖^2 := by
  let u := ann (tri v 0) ψ
  let w := ann (tri v 1) ψ
  let t := ann (tri v 2) ψ
  have h := three_norm (u+w+t) (-w) (-t)
  rw [show u+w+t + -w + -t = u by abel,norm_neg,norm_neg] at h
  rw [incidence,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.add_apply]
  exact h.trans (by
    unfold u w t
    linarith only [ann_le (tri v 0) ψ,ann_le (tri v 1) ψ,ann_le (tri v 2) ψ])

def term (Δ : ℝ) (v : Vertex n) (ψ : Wave (Site n)) :=
  1/2 * ‖incidence v ψ‖^2 + Δ * rayleigh (Wv v) ψ

theorem cost_sum (Δ : ℝ) (ψ : Wave (Site n)) :
    rayleigh (cost n Δ) ψ = ∑ v, term Δ v ψ := by
  rw [ray_cost,F_form,W,ray_sum,mul_sum,mul_sum,← sum_add_distrib]
  rfl

theorem Wv_bounds (v : Vertex n) (ψ : Wave (Site n)) :
    0 ≤ rayleigh (Wv v) ψ ∧ rayleigh (Wv v) ψ ≤ ‖incidence v ψ‖^2 := by
  rw [← Fv_form]
  exact ⟨by rw [Wv,ray_W]; positivity,
    W_le_F (diff_sites v 0) (diff_sites v 1) (Ne.symm (diff_sites v 2)) ψ⟩

theorem term_pos (hΔ : -(1/2) < Δ) (v : Vertex n) (ψ : Wave (Site n)) :
    0 ≤ term Δ v ψ := by
  obtain ⟨h₁,h₂⟩ := Wv_bounds v ψ
  unfold term
  linarith only [h₂,mul_le_mul_of_nonneg_right hΔ.le h₁]

theorem term_upper (Δ : ℝ) (v : Vertex n) (ψ : Wave (Site n)) :
    term Δ v ψ ≤ scale Δ * ‖incidence v ψ‖^2 := by
  obtain ⟨h₁,h₂⟩ := Wv_bounds v ψ
  unfold term scale
  linarith only [mul_le_mul (le_abs_self Δ) h₂ h₁ (abs_nonneg Δ),sq_nonneg ‖incidence v ψ‖]

theorem term_cap (Δ : ℝ) (v : Vertex n) (ψ : Wave (Site n)) :
    term Δ v ψ ≤ 9 * scale Δ * ‖ψ‖^2 := by
  rw [mul_comm 9,mul_assoc]
  exact (term_upper Δ v ψ).trans (mul_le_mul_of_nonneg_left (incidence_le _ _) (scale_pos Δ).le)

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Cutting and copying conserve the total particle number exactly.
For a triangle, either all three sites lie in a single copy or one
uses the cancellation on the two sites in a common copy. -/

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq X] [DecidableEq Y] (p : Y ≃ I × X) (i : I)

theorem slice_number (u : Wave Y) :
    ∑ i, ∑ z, rayleigh (number X) (slice p i z u) = rayleigh (number Y) u := by
  simp only [number_count]
  rw [← p.symm.sum_comp (fun y => ‖ann y u‖^2),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simpa only [slice_ann] using slice_mass p j (ann (p.symm (j,x)) u)

variable {p}

theorem Copies.number {u : Wave Y} {ψ : Wave X} (h : Copies p ψ u) :
    rayleigh (Kagome.number Y) u = Fintype.card I * rayleigh (Kagome.number X) ψ := by
  rw [number_count,number_count,← p.symm.sum_comp (fun y => ‖ann y u‖^2),Fintype.sum_prod_type]
  simp only [h.site,sum_const,card_univ,nsmul_eq_mul]

variable {n m : ℕ} {q : Site m ≃ I × Site n} {v : Vertex m} {w : Vertex n} {i}
    {u : Wave (Site m)} {ψ : Wave (Site n)}

def Aligned (q : Site m ≃ I × Site n) (v : Vertex m) (w : Vertex n) (i : I) :=
  ∀ k, q (tri v k) = (i,tri w k)

omit [Fintype I] [DecidableEq I] in
theorem Aligned.site (h : Aligned q v w i) (k) : tri v k = q.symm (i,tri w k) :=
  (q.eq_symm_apply.mpr (h k))

theorem Aligned.cost (h : Aligned q v w i) (Δ : ℝ) (u : Wave (Site m)) :
    term Δ v u = ∑ z, term Δ w (slice q i z u) := by
  have h₁ : ‖incidence v u‖^2 = ∑ z, ‖incidence w (slice q i z u)‖^2 := by
    rw [← slice_mass q i]
    simp only [incidence,LinearMap.sum_apply,h.site,map_sum,slice_ann]
  have h₂ (j k) : ‖together (tri v j) (tri v k) u‖^2 =
      ∑ z, ‖together (tri w j) (tri w k) (slice q i z u)‖^2 := by
    rw [← slice_mass q i]
    simp only [together,h.site,mul_apply_eq_comp,slice_occ]
  simp only [term,h₁,Wv,ray_W,h₂,sum_add_distrib,← mul_sum]

theorem Copies.triangle (h : Copies q ψ u) (ha : Aligned q v w i) (Δ : ℝ) :
    term Δ v u = term Δ w ψ := by
  rw [ha.cost]
  simp only [term,Wv,ray_W,sum_add_distrib,← mul_sum,h.test]

theorem turn (w : Vertex n) (k : Fin 3) (ψ : Wave (Site n)) :
    incidence w ψ = (ann (tri w k) ψ + ann (tri w (k+2)) ψ) + ann (tri w (k+1)) ψ := by
  rw [incidence_turn w k]
  abel

theorem Copies.cut (h : Copies q ψ u) (k : Fin 3) {j : I}
    (ha : q (tri v k) = (i,tri w k))
    (hb : q (tri v (k+2)) = (i,tri w (k+2)))
    (hc : q (tri v (k+1)) = (j,tri w (k+1))) :
    ‖incidence v u‖^2 ≤ 4*‖incidence w ψ‖^2 + 6*‖ann (tri w (k+1)) ψ‖^2 := by
  have hh := add_sq (incidence w ψ) (-ann (tri w (k+1)) ψ)
  rw [turn w k,add_neg_cancel_right,norm_neg] at hh
  rw [turn v k]
  refine (add_sq _ _).trans ?_
  rw [q.eq_symm_apply.mpr ha,q.eq_symm_apply.mpr hb,q.eq_symm_apply.mpr hc,h.pair,h.site,turn w k]
  linarith only [hh]

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Periodic covers. The copies are indexed by the kernel of
coordinate reduction. The cut can be shifted by any base cell b. -/

structure Cover (n m : ℕ) : Prop where
  dvd : side n ∣ side m

def up (m : ℕ) {n : ℕ} (x : Face n) : Face m := (x.1.val,x.2.val)

namespace Cover

variable {n m : ℕ} (c : Cover n m)

def down (X : Face m) : Face n :=
  (ZMod.castHom c.dvd (Coord n) X.1,ZMod.castHom c.dvd (Coord n) X.2)

@[simp] theorem down_add (X Y : Face m) : c.down (X+Y) = c.down X + c.down Y := by
  simp [down,-ZMod.castHom_apply]

@[simp] theorem down_sub (X Y : Face m) : c.down (X-Y) = c.down X - c.down Y := by
  simp [down,-ZMod.castHom_apply]

@[simp] theorem down_zero : c.down 0 = 0 := by simp [down]

@[simp] theorem down_up (x : Face n) : c.down (up m x) = x := by
  simp [down,up]

@[simp] theorem down_dir (i : Fin 3) : c.down (dir i) = dir i := by
  fin_cases i <;> simp [down,dir,-ZMod.castHom_apply]

def edge (e : Site m) : Site n := (c.down e.1,e.2)
def vertex (v : Vertex m) : Vertex n := (c.down v.1,v.2)

@[simp] theorem down_tip (e : Site m) : c.down (tip e) = tip (c.edge e) := by
  simp [tip,edge]

@[simp] theorem edge_tri (v : Vertex m) (i : Fin 3) :
    c.edge (tri v i) = tri (c.vertex v) i := by
  rcases v with ⟨y,t⟩
  cases t <;> fin_cases i <;> simp [edge,vertex,tri]

@[simp] theorem down_tri (v : Vertex m) (i : Fin 3) :
    c.down (tri v i).1 = (tri (c.vertex v) i).1 := congrArg Prod.fst (c.edge_tri v i)

abbrev Deck := {X : Face m // c.down X = 0}

instance deck_nonempty : Nonempty c.Deck := ⟨0,c.down_zero⟩

def liftAt (m : ℕ) (b x : Face n) : Face m := up m (x-b) + up m b

@[simp] theorem down_lift (b x : Face n) : c.down (liftAt m b x) = x := by simp [liftAt]

def tag (b : Face n) (X : Face m) : c.Deck :=
  ⟨X - liftAt m b (c.down X),by simp⟩

def faces (b : Face n) : Face m ≃ c.Deck × Face n where
  toFun X := (c.tag b X,c.down X)
  invFun p := p.1.val + liftAt m b p.2
  left_inv X := by simp [tag]
  right_inv := by
    rintro ⟨⟨X,hx⟩,x⟩
    simp [tag,hx]

def vertices (b : Face n) : Vertex m ≃ c.Deck × Vertex n :=
  ((c.faces b).prodCongr (Equiv.refl Bool)).trans (Equiv.prodAssoc _ _ _)

theorem vertex_map (b : Face n) (v : Vertex m) :
    c.vertices b v = (c.tag b v.1, c.vertex v) := rfl

theorem count : (Fintype.card c.Deck:ℝ) * vol n = (vol m:ℝ) := by
  have h := Fintype.card_congr (c.faces 0)
  rw [card_face m,Fintype.card_prod,card_face n] at h
  unfold vol
  rw [h]
  push_cast
  ring

theorem number_ratio : (Fintype.card c.Deck:ℝ) * filled n = (filled m:ℝ) := by
  have h := c.count
  rw [vol_eq n,vol_eq m] at h
  push_cast at h
  linarith

theorem count_pos : 0 < (Fintype.card c.Deck:ℝ) := by positivity

theorem sum_vertices (b : Face n) (f : Vertex n → ℝ) :
    ∑ v, f (c.vertex v) = Fintype.card c.Deck * ∑ v, f v := by
  have h := (c.vertices b).sum_comp (fun p => f p.2)
  rw [Fintype.sum_prod_type (α₁ := c.Deck) (α₂ := Vertex n)] at h
  simpa only [c.vertex_map,sum_const,card_univ,nsmul_eq_mul] using h

end Cover

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Boundary strips around a translated pair of coordinate cuts.
The sum over cut positions has the same bound as the strip area. -/

variable {n r : ℕ} {x y b : Face n}

def Seam (b x : Face n) := x.1 = b.1 ∨ x.2 = b.2
def Band (b x : Face n) (r : ℕ) := ∃ y ∈ box x r, Seam b y

theorem Band.symm (h : Band b x r) : Band x b r := by
  obtain ⟨y,hy,hs⟩ := h
  refine ⟨b+(x-y),?_,?_⟩
  · rw [box_mem,rho_add,rho_symm]
    simpa [sub_eq_add_neg] using (rho_shift x y (-y)).le.trans (box_mem.mp hy)
  rcases hs with h|h
  · left; simp [h]
  · right; simp [h]

theorem flag_box {P : Face n → Prop} {p : Prop} (f : p → ∃ y ∈ box x r, P y) :
    flag p ≤ ∑ y ∈ box x r, flag (P y) := by
  by_cases hp : p
  · obtain ⟨y,hy,hh⟩ := f hp
    rw [flag_yes hp,← flag_yes hh]
    exact single_le_sum (f := fun y => flag (P y)) (fun _ _ => flag_pos _) hy
  rw [flag_no hp]
  exact sum_nonneg fun _ _ => flag_pos _

theorem seam_size (b : Face n) : ∑ x, flag (Seam b x) ≤ 2*(side n:ℝ) := by
  refine le_trans (b := ∑ x : Face n, (flag (x.1=b.1) + flag (x.2=b.2))) ?_ ?_
  · apply sum_le_sum
    intro x _
    unfold flag Seam
    split_ifs <;> norm_num
    tauto
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have ht (a : Coord n) : ∑ z : Coord n, flag (z=a) = 1 := by
    have he (z : Coord n) : flag (z=a) = if z = a then 1 else 0 := by
      by_cases h : z = a <;> simp [flag,h]
    simp_rw [he]
    simp
  rw [sum_comm]
  simp only [ht,sum_const,nsmul_eq_mul,card_univ,Coord,ZMod.card]
  linarith

theorem band_size (b : Face n) (r : ℕ) :
    ∑ x, flag (Band b x r) ≤ (2*(r:ℝ)+1)^2 * (2*side n) := by
  refine le_trans (b := ∑ x, ∑ y ∈ box x r, flag (Seam b y)) ?_ ?_
  · exact sum_le_sum fun _ _ => flag_box id
  exact (sum_box_le r (f := fun y => flag (Seam b y)) (fun _ => flag_pos _)).trans
    (mul_le_mul_of_nonneg_left (seam_size b) (sq_nonneg _))

theorem band_total (x : Face n) (r : ℕ) :
    ∑ b, flag (Band b x r) ≤ (2*(r:ℝ)+1)^2 * (2*side n) := by
  simp_rw [show ∀ b, Band b x r ↔ Band x b r from fun _ => ⟨Band.symm,Band.symm⟩]
  exact band_size x r

theorem band_vertices (b : Face n) :
    ∑ v : Vertex n, flag (Band b v.1 1) ≤ 36 * side n := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,← mul_sum]
  have h := band_size b 1
  norm_num at h ⊢
  linarith

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Label each site by the copy at its tip if the tip is marked,
and otherwise by the copy at its tail. This is always a permutation,
even if the marks are inconsistent. -/

namespace Cover

variable {n m : ℕ} (c : Cover n m) (b : Face n) (t : Finset (Face n))

def label (e : Site m) := if c.down (tip e) ∈ t then c.tag b (tip e) else c.tag b e.1

theorem tag_unique {X Y : Face m} (ht : c.tag b X = c.tag b Y)
    (hd : c.down X = c.down Y) : X = Y :=
  (c.faces b).injective (Prod.ext ht hd)

theorem label_inj : Function.Injective (fun e => (c.label b t e,c.edge e)) := by
  intro e f h
  obtain ⟨hl,he⟩ := Prod.mk.inj h
  have hd : c.down e.1 = c.down f.1 := congrArg Prod.fst he
  have hv : e.2 = f.2 := congrArg (fun e : Site n => e.2) he
  have ht : c.down (tip e) = c.down (tip f) := by rw [down_tip,down_tip,he]
  rw [label,label,ht] at hl
  apply Prod.ext _ hv
  split at hl
  · have hh := c.tag_unique b hl ht
    rw [tip,tip,hv] at hh
    exact add_right_cancel hh
  · exact c.tag_unique b hl hd

theorem label_card : Fintype.card (Site m) = Fintype.card (c.Deck × Site n) := by
  have hh := Fintype.card_congr (c.faces 0)
  rw [Fintype.card_prod (α := c.Deck) (β := Face n)] at hh
  rw [Fintype.card_prod (α := c.Deck),Fintype.card_prod (α := Face n),
    Fintype.card_prod (α := Face m),hh,mul_assoc]

def arrange : Site m ≃ c.Deck × Site n :=
  Equiv.ofBijective (fun e => (c.label b t e,c.edge e))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨c.label_inj b t,c.label_card⟩)

theorem arranged (e : Site m) : c.arrange b t e = (c.label b t e,c.edge e) := rfl

theorem arranged_tri (v : Vertex m) (i : Fin 3) :
    c.arrange b t (tri v i) =
      (if (tri (c.vertex v) (i+1)).1 ∈ t then c.tag b (tri v (i+1)).1
       else c.tag b (tri v i).1,tri (c.vertex v) i) := by
  rw [arranged,label,edge_tri,tri_tip,down_tri]

theorem copies_ann {ψ : Wave (Site n)} {u : Wave (Site m)}
    (h : Copies (c.arrange b t) ψ u) (v : Vertex m) (i : Fin 3) :
    ‖ann (tri v i) u‖^2 = ‖ann (tri (c.vertex v) i) ψ‖^2 := by
  have he : tri v i = (c.arrange b t).symm (c.label b t (tri v i),tri (c.vertex v) i) :=
    (c.arrange b t).eq_symm_apply.mpr (by rw [c.arranged,edge_tri])
  rw [he,h.site]

theorem marked_pair {ψ : Wave (Site n)} {u : Wave (Site m)}
    (h : Copies (c.arrange b t) ψ u) (v : Vertex m) (i : Fin 3)
    (hi : (tri (c.vertex v) i).1 ∈ t) (hn : (tri (c.vertex v) (i+1)).1 ∉ t) :
    ‖incidence v u‖^2 ≤ 4*‖incidence (c.vertex v) ψ‖^2 +
      6*‖ann (tri (c.vertex v) (i+1)) ψ‖^2 := by
  apply h.cut i (i := c.tag b (tri v i).1) (j := c.label b t (tri v (i+1)))
  · rw [arranged_tri,ite_eq_right hn]
  · rw [arranged_tri,show i+2+1 = i from (by decide : ∀ k : Fin 3, k+2+1=k) i,ite_eq_left hi]
  · rw [arranged,edge_tri]

end Cover

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Away from a coordinate cut all sites of each elementary
triangle belong to the same copy for any choice of the marks. -/

variable {n m : ℕ}

theorem up_step (m : ℕ) {a : Coord n} (h : a+1 ≠ 0) :
    ((a+1).val : Coord m) = a.val + 1 := by
  have hn : a.val + 1 < side n := by
    by_contra! hh
    have he : a.val + 1 = side n := by have := a.val_lt; omega
    apply h
    have hg := congrArg (fun t : ℕ => (t : Coord n)) he
    simpa [Coord] using hg
  have hc : a+1 = ((a.val + 1 : ℕ) : Coord n) := by simp
  rw [hc,ZMod.val_natCast_of_lt hn,Nat.cast_add,Nat.cast_one]

theorem up_back (m : ℕ) {a : Coord n} (h : a ≠ 0) :
    ((a-1).val : Coord m) = a.val - 1 := by
  have he := up_step m (a := a-1) (by simpa using h)
  rw [sub_add_cancel] at he
  rw [he,add_sub_cancel_right]

theorem up_dir (m : ℕ) {x : Face n} (i : Fin 3)
    (ha : x.1 ≠ 0 ∧ x.2 ≠ 0) (hb : (x+dir i).1 ≠ 0 ∧ (x+dir i).2 ≠ 0) :
    up m (x+dir i) = up m x + dir i := by
  fin_cases i
  · have ht : x.1 + 1 ≠ 0 := hb.1
    simp [up,dir,up_step m ht]
  · simp [up,dir,← sub_eq_add_neg,up_back m ha.2]
  · have ht : x.2 + 1 ≠ 0 := hb.2
    simp [up,dir,← sub_eq_add_neg,up_back m ha.1,up_step m ht]

namespace Cover

variable (c : Cover n m) {b : Face n}

theorem tag_step {e : Site m} (ha : ¬ Seam b (c.down e.1)) (hb : ¬ Seam b (c.down (tip e))) :
    c.tag b e.1 = c.tag b (tip e) := by
  have he : c.down (tip e) - b = c.down e.1 - b + dir e.2 := by
    rw [tip,c.down_add,c.down_dir]
    abel
  have h₁ : (c.down e.1 - b).1 ≠ 0 ∧ (c.down e.1 - b).2 ≠ 0 :=
    ⟨fun h => ha (.inl (sub_eq_zero.mp h)),fun h => ha (.inr (sub_eq_zero.mp h))⟩
  have h₂ : (c.down e.1 - b + dir e.2).1 ≠ 0 ∧ (c.down e.1 - b + dir e.2).2 ≠ 0 := by
    rw [← he]
    exact ⟨fun h => hb (.inl (sub_eq_zero.mp h)),fun h => hb (.inr (sub_eq_zero.mp h))⟩
  apply Subtype.ext
  change e.1 - liftAt m b (c.down e.1) = tip e - liftAt m b (c.down (tip e))
  rw [liftAt,liftAt,he,up_dir m _ h₁ h₂,tip]
  abel

def Interior (b : Face n) (w : Vertex n) := ∀ i, ¬ Seam b (tri w i).1

theorem aligned {v : Vertex m} (hi : Interior b (c.vertex v)) (t : Finset (Face n)) :
    Aligned (c.arrange b t) v (c.vertex v) (c.tag b v.1) := by
  have hh (i : Fin 3) : c.tag b (tri v i).1 = c.tag b (tri v (i+1)).1 := by
    rw [← tri_tip]
    apply c.tag_step
    · rw [down_tri]; exact hi _
    · rw [tri_tip,down_tri]; exact hi _
  have he (i : Fin 3) : c.tag b (tri v i).1 = c.tag b v.1 := by
    fin_cases i
    · rfl
    · exact (hh 0).symm
    · exact hh 2
  intro k
  rw [arranged_tri,he,he]
  simp

theorem away {w : Vertex n} (h : ¬ Band b w.1 1) : Interior b w :=
  fun i hi => h ⟨_,box_mem.mpr (rho_cell w i),hi⟩

theorem crosses {w : Vertex n} (h : ¬ Interior b w) (i : Fin 3) :
    Band b (tri w i).1 1 := by
  obtain ⟨j,hj⟩ := Classical.not_forall_not.mp h
  exact ⟨_,box_mem.mpr (rho_triangle w i j),hj⟩

end Cover

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The ordinary boundary estimate. Restrict an arbitrary large
state to the copies, keeping the expectation of N exactly. No symmetry
of the state and no choice of a favourable cut is needed here. -/

namespace Cover

variable {n m : ℕ} {Δ μ : ℝ} (c : Cover n m) (b : Face n) (t : Finset (Face n))

def cutTerm (Δ : ℝ) (u : Wave (Site m)) (v : Vertex m) :=
  ∑ z, term Δ (c.vertex v) (slice (c.arrange b t) (c.tag b v.1) z u)

theorem cut_bound (hΔ : -(1/2) < Δ) (u : Wave (Site m)) (v : Vertex m) :
    |term Δ v u - c.cutTerm b t Δ u v| ≤
      flag (Band b (c.vertex v).1 1) * (9 * scale Δ * ‖u‖^2) := by
  by_cases h : Band b (c.vertex v).1 1
  · rw [flag_yes h,one_mul]
    have h₁ : 0 ≤ c.cutTerm b t Δ u v := sum_nonneg fun _ _ => term_pos hΔ _ _
    have h₂ : c.cutTerm b t Δ u v ≤ 9 * scale Δ * ‖u‖^2 := by
      rw [← slice_mass (c.arrange b t) (c.tag b v.1),mul_sum]
      exact sum_le_sum fun _ _ => term_cap _ _ _
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ h₁).trans (term_cap _ _ _),
      (sub_le_self _ (term_pos hΔ v u)).trans h₂⟩
  rw [flag_no h,zero_mul,cutTerm,(c.aligned (away h) t).cost,sub_self,abs_zero]

theorem sum_cutTerm (Δ : ℝ) (u : Wave (Site m)) :
    ∑ v, c.cutTerm b t Δ u v =
      ∑ i, ∑ z, rayleigh (cost n Δ) (slice (c.arrange b t) i z u) := by
  let f (p : c.Deck × Vertex n) := ∑ z, term Δ p.2 (slice (c.arrange b t) p.1 z u)
  refine ((c.vertices b).sum_comp f).trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [f,cost_sum]
  rw [sum_comm]

theorem surface_bound (hΔ : -(1/2) < Δ) (u : Wave (Site m)) :
    |rayleigh (cost m Δ) u -
      ∑ i, ∑ z, rayleigh (cost n Δ) (slice (c.arrange b t) i z u)| ≤
      (Fintype.card c.Deck:ℝ) * (36*side n) * (9*scale Δ*‖u‖^2) := by
  rw [← c.sum_cutTerm, cost_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => c.cut_bound b t hΔ u _).trans ?_)
  rw [← sum_mul,c.sum_vertices b (fun w => flag (Band b w.1 1))]
  have hp := scale_pos Δ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (band_vertices b)
    c.count_pos.le) (by positivity)

theorem surface_excess (hΔ : -(1/2) < Δ) (μ : ℝ) (u : Wave (Site m)) :
    |excess Δ μ u - ∑ i, ∑ z, excess Δ μ (slice (c.arrange b t) i z u)| ≤
      (Fintype.card c.Deck:ℝ) * (36*side n) * (9*scale Δ*‖u‖^2) := by
  simp only [excess,sum_sub_distrib,← mul_sum,slice_number,slice_mass,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_left_comm (filled n:ℝ),← mul_assoc (Fintype.card c.Deck:ℝ) (filled n:ℝ),c.number_ratio,
    sub_sub_sub_cancel_right]
  exact c.surface_bound b t hΔ u

theorem excess_sum_lower (Δ μ : ℝ) (u : Wave (Site m)) :
    offsetDensity n Δ μ * vol m * ‖u‖^2 ≤
      ∑ i, ∑ z, excess Δ μ (slice (c.arrange b t) i z u) := by
  refine le_trans ?_ (sum_le_sum fun _ _ => sum_le_sum fun _ _ => variation _ _ _)
  simp only [← mul_sum,slice_mass,sum_const,nsmul_eq_mul,card_univ]
  rw [← c.count]
  exact le_of_eq (by ring)

theorem excess_sum_eq {u : Wave (Site m)} {ψ : Wave (Site n)}
    (h : Copies (c.arrange b t) ψ u) (Δ μ : ℝ) :
    (∑ i, ∑ z, excess Δ μ (slice (c.arrange b t) i z u)) =
      Fintype.card c.Deck * excess Δ μ ψ := by
  have hc (i : c.Deck) : ∑ z, rayleigh (cost n Δ) (slice (c.arrange b t) i z u) =
      rayleigh (cost n Δ) ψ := by
    simp only [cost_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by
      simp only [term,Wv,ray_W,sum_add_distrib,← mul_sum,h.test]
  simp only [excess,sum_sub_distrib,← mul_sum,hc,slice_mass,slice_number,h.number,h.norm,
    sum_const,card_univ,nsmul_eq_mul]
  ring

end Cover

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The thermodynamic energy density exists at every field. Compare
two sizes by passing to a common multiple, in both directions. -/

theorem side_pos (n : ℕ) : 0 < (side n:ℝ) := by unfold side; positivity

theorem side_top : Tendsto side atTop atTop :=
  tendsto_atTop_mono (fun i => by unfold side;omega : ∀ i, i ≤ side i) tendsto_id

theorem side_top_R : Tendsto (fun n => (side n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp side_top

theorem common_size (n k : ℕ) : ∃ m, Cover n m ∧ Cover k m := by
  have h : 9 ≤ side n * side k := by
    exact le_trans (b := 9 * 1) (by decide)
      (Nat.mul_le_mul (by unfold side;omega) (by unfold side;omega))
  obtain ⟨m,hm⟩ := (side_range _).mp ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,h⟩
  exact ⟨m,⟨hm.symm ▸ dvd_mul_right _ _⟩,⟨hm.symm ▸ dvd_mul_left _ _⟩⟩

variable {n m : ℕ} {Δ : ℝ}

theorem Cover.density_bound (c : Cover n m) (hΔ : -(1/2) < Δ) (μ : ℝ) :
    dist (offsetDensity n Δ μ) (offsetDensity m Δ μ) ≤ 108*scale Δ / side n := by
  let d := (Fintype.card c.Deck : ℝ)
  have he : d * (36 * side n) * (9 * scale Δ) = (108 * scale Δ / side n) * vol m := by
    rw [← c.count,vol]
    push_cast
    have hh := side_pos n
    unfold d
    field_simp
    ring
  rw [Real.dist_eq,abs_le]
  constructor
  · obtain ⟨ψ,hp,hψ⟩ := minimizer n Δ μ
    obtain ⟨u,hu⟩ := copies_exist (c.arrange 0 ∅) ψ
    have h := (abs_le.mp (c.surface_excess 0 ∅ hΔ μ u)).2
    have ht := variation Δ μ u
    rw [c.excess_sum_eq 0 ∅ hu,← hψ,hu.norm,hp,one_pow,mul_one,
      mul_left_comm (Fintype.card c.Deck:ℝ) (offsetDensity n Δ μ),c.count,he] at h
    rw [hu.norm,hp,one_pow,mul_one] at ht
    apply le_of_mul_le_mul_right _ (vol_pos_R m)
    linarith only [ht,h]
  · obtain ⟨u,hu,he'⟩ := minimizer m Δ μ
    have h := (abs_le.mp (c.surface_excess 0 ∅ hΔ μ u)).1
    have ht := c.excess_sum_lower 0 ∅ Δ μ u
    rw [hu,one_pow,mul_one,he,← he'] at h
    rw [hu,one_pow,mul_one] at ht
    apply le_of_mul_le_mul_right _ (vol_pos_R m)
    linarith only [ht,h]

theorem thermodynamic (hΔ : -(1/2) < Δ) (μ : ℝ) :
    ∃ e : ℝ, Tendsto (fun n => offsetDensity n Δ μ) atTop (𝓝 e) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hu := side_top_R.const_div_atTop (108*scale Δ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,?_⟩
  intro j hj k hk
  obtain ⟨m,hj',hk'⟩ := common_size j k
  refine (dist_triangle_right _ _ (offsetDensity m Δ μ)).trans_lt ?_
  exact (add_lt_add ((hj'.density_bound hΔ μ).trans_lt (hN j hj))
    ((hk'.density_bound hΔ μ).trans_lt (hN k hk))).trans_eq (add_halves _)

theorem line_density (n : ℕ) (Δ h : ℝ) :
    line n Δ h / vol n = (Δ-h)/2 - (hs Δ-h)/9 := by
  have hv : (vol n:ℝ) = 9 * filled n := by exact_mod_cast vol_eq n
  rw [line,polarized,div_eq_iff (vol_pos_R n).ne']
  rw [hv]
  ring

theorem energy_limit (hΔ : -(1/2) < Δ) (h : ℝ) :
    ∃ e : ℝ, Tendsto (fun n => ground n Δ h / vol n) atTop (𝓝 e) := by
  obtain ⟨e,he⟩ := thermodynamic hΔ (hs Δ - h)
  simp only [offsetDensity,sub_sub_cancel,sub_div] at he
  simp only [line_density] at he
  exact ⟨e + ((Δ-h)/2 - (hs Δ-h)/9),by simpa using he.add (tendsto_const_nhds (x := (Δ-h)/2 - (hs Δ-h)/9))⟩

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! An analytic test state with two particles on each occupied
hexagon. The third row represents unused sites. Within the ring the
two particles are at distance two or three, with relative amplitudes
one and minus the square root of two, respectively. -/

namespace Hex

abbrev Slot := Fin 3 × Fin 3

def amp (x y : Slot) : ℝ :=
  if x.1 = 2 ∨ y.1 = 2 then 0
  else if x.1 = y.1 then (if x.2 = y.2 then 0 else 1)
  else if x.2 = y.2 then -Real.sqrt 2 else 0

theorem reverse (x y : Slot) : amp x y = amp y x := by
  simp only [amp,or_comm,eq_comm]

theorem diag (x : Slot) : amp x x = 0 := by simp [amp]

def state : Wave Slot := WithLp.toLp 2 fun s =>
  if s.card = 2 then ((∑ x ∈ s, ∑ y ∈ s, (amp x y:ℂ)) / 2) else 0

theorem off {s : Finset Slot} (h : s.card ≠ 2) : state s = 0 := by simp [state,h]

theorem two {x y : Slot} (h : x ≠ y) : state {x,y} = (amp x y:ℂ) := by
  simp [state,h,diag,reverse y x]

theorem count : number Slot state = (2:ℂ) • state := by
  apply PiLp.ext
  intro s
  rw [number_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases h : s.card = 2
  · rw [h];norm_num
  · rw [off h,mul_zero,mul_zero]

theorem single (x y : Slot) : ann x state {y} = (amp x y:ℂ) := by
  by_cases h : x = y
  · simp [h,diag]
  · rw [ann_out (by simpa using h : x ∉ ({y} : Finset Slot)),two h]

theorem ann_off (x : Slot) {s : Finset Slot} (h : s.card ≠ 1) : ann x state s = 0 := by
  rw [ann_apply]
  split
  · rfl
  next hn =>
    apply off
    rw [card_insert_of_notMem hn];omega

theorem single_mass (u : Wave Slot) (h : ∀ s, s.card ≠ 1 → u s = 0) :
    ‖u‖^2 = ∑ y : Slot, ‖u {y}‖^2 := by
  rw [wave_mass]
  have hin : Function.Injective (fun y : Slot => ({y} : Finset Slot)) :=
    fun _ _ he => singleton_injective he
  rw [← sum_image (f := fun s => ‖u s‖^2) (g := fun y => {y}) hin.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro s _ hn
  have hs : s.card ≠ 1 := by
    rintro hh
    obtain ⟨y,rfl⟩ := card_eq_one.mp hh
    exact hn (mem_image.mpr ⟨y,mem_univ _,rfl⟩)
  simp [h s hs]

theorem site_mass (x : Slot) : ‖ann x state‖^2 = ∑ y, (amp x y)^2 := by
  rw [single_mass _ (fun _ => ann_off x)]
  simp [single,Complex.norm_real,Real.norm_eq_abs]

theorem pair_mass (x z : Slot) :
    ‖ann x state + ann z state‖^2 = ∑ y, (amp x y + amp z y)^2 := by
  rw [single_mass _ (fun s hs => by simp [ann_off _ hs])]
  simp [single,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]

end Hex

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The ring test state has squared norm 12. Each triangle of
its product has incidence mass 8 − 4√2 and no adjacent particles. -/

namespace Hex

theorem site_value (x : Slot) :
    ‖ann x state‖^2 = if x.1 = 2 then (0:ℝ) else 4 := by
  rw [site_mass,Fintype.sum_prod_type]
  rcases x with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three,amp]

theorem state_mass : ‖state‖^2 = 12 := by
  have he : state ∈ Level (number Slot) (2:ℝ) := Module.End.mem_eigenspace_iff.mpr
    (by simpa using count)
  have hh := ray_eigen he
  rw [number_count,Fintype.sum_prod_type] at hh
  norm_num [site_value,Fin.sum_univ_three] at hh
  linarith

theorem pair_value {i j : Fin 3} (h : i ≠ j) :
    ‖ann (0,i) state + ann (1,j) state‖^2 = 8 - 4*Real.sqrt 2 := by
  rw [pair_mass,Fintype.sum_prod_type]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [Fin.sum_univ_three,amp] <;>
    linarith only [hs]

theorem no_pair {x y : Slot} (h : x ≠ y) (ha : amp x y = 0) :
    together x y state = 0 := by
  apply PiLp.ext
  intro s
  rw [together_apply]
  split
  next he =>
    by_cases hc : s.card = 2
    · have hh : ({x,y} : Finset Slot) = s :=
        eq_of_subset_of_card_le (insert_subset he.1 (singleton_subset_iff.mpr he.2)) (by simp [hc,h])
      rw [← hh,two h,ha,Complex.ofReal_zero]
      rfl
    exact off hc
  · rfl

end Hex

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! Split all sites into the occupied hexagons of one colour
and three unused sites per such face. -/

namespace Hex

abbrev Centres (n : ℕ) := ↥(palette n 0)

def locate (n : ℕ) (p : Centres n × Slot) : Site n :=
  let x := p.1.val
  let i := p.2.2
  if p.2.1 = 0 then (x,i) else if p.2.1 = 1 then (x-dir i,i) else (x+dir 0,i)

variable {n : ℕ}

theorem centres_count (n : ℕ) : Fintype.card (Centres n) = filled n := by
  rw [Fintype.card_coe,card_palette]

theorem locate_surj (n : ℕ) : Function.Surjective (locate n) := by
  rintro ⟨x,i⟩
  rcases colors (color x) 0 with h|h|h
  · exact ⟨(⟨x,mem_palette.mpr h⟩,0,i),rfl⟩
  · have he : color (x-dir 0) = 0 := by simp [h]
    exact ⟨(⟨x-dir 0,mem_palette.mpr he⟩,2,i),by simp [locate]⟩
  · have he : color (x+dir i) = 0 := by
      rw [color_add,color_dir,h]
      decide
    exact ⟨(⟨x+dir i,mem_palette.mpr he⟩,1,i),by simp [locate]⟩

def layout (n : ℕ) : Site n ≃ Centres n × Slot :=
  (Equiv.ofBijective (locate n) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨locate_surj n,by
      rw [Fintype.card_prod,centres_count,card_site,vol_eq]
      simp [Slot,mul_comm]⟩)).symm

theorem layout_out (e : Site n) (h : color e.1 = 0) :
    (layout n).symm (⟨e.1,mem_palette.mpr h⟩,0,e.2) = e := rfl

theorem layout_in (e : Site n) (h : color (tip e) = 0) :
    (layout n).symm (⟨tip e,mem_palette.mpr h⟩,1,e.2) = e := by
  change (tip e - dir e.2,e.2) = e
  simp [tip]

theorem empty_site {u : Wave (Site n)} (h : Copies (layout n) state u)
    {e : Site n} (he : color e.1 = 1) : ann e u = 0 := by
  let x : Centres n := ⟨e.1-dir 0,mem_palette.mpr (by simp [he])⟩
  have hx : (layout n).symm (x,2,e.2) = e := by
    change (x.val+dir 0,e.2) = e
    simp [x]
  have hh := h.site x (2,e.2)
  rw [hx,site_value] at hh
  simpa using hh

theorem adjacent_layout (v : Vertex n) (i : Fin 3) (hi : color (tri v i).1 = 0) :
    ∃ (x : Centres n) (j k : Fin 3), j ≠ k ∧ (layout n).symm (x,0,j) = tri v i ∧
      (layout n).symm (x,1,k) = tri v (i+2) := by
  let x : Centres n := ⟨(tri v i).1,mem_palette.mpr hi⟩
  have he : tip (tri v (i+2)) = (tri v i).1 := by
    rw [tri_tip,show i+2+1 = i from (by decide : ∀ k : Fin 3, k+2+1=k) i]
  refine ⟨x,(tri v i).2,(tri v (i+2)).2,?_,rfl,?_⟩
  · rw [tri_order,tri_order]
    exact (show ∀ b i, order b i ≠ order b (i+2) by decide) _ _
  · have hx : x = (⟨tip (tri v (i+2)),mem_palette.mpr (he.symm ▸ hi)⟩ : Centres n) :=
      Subtype.ext he.symm
    rw [hx]
    exact layout_in _ (he.symm ▸ hi)

end Hex

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! A finite-volume variational upper bound, independent of the
anisotropy. No adjacent sites are occupied simultaneously. -/

namespace Hex

variable {n : ℕ} {u : Wave (Site n)}

theorem together_clear (h : Copies (layout n) state u) (x : Centres n)
    {i j : Fin 3} (hne : i ≠ j) :
    together ((layout n).symm (x,1,j)) ((layout n).symm (x,0,i)) u = 0 := by
  have hg : together (1,j) (0,i) state = 0 :=
    no_pair (by simp) (by simp [amp,hne.symm])
  have hh := h.test x (together (1,j) (0,i))
  let T := together ((layout n).symm (x,1,j)) ((layout n).symm (x,0,i))
  have ht : ‖T u‖^2 = 0 := by
    rw [hg,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    rw [← slice_mass (layout n) x,← hh]
    simp only [T,together,mul_apply_eq_comp,slice_occ]
  simpa [T] using ht

theorem rotate (v : Vertex n) (i : Fin 3) :
    Wv v = localW (tri v i) (tri v (i+1)) (tri v (i+2)) := by
  fin_cases i <;> norm_num [Wv,localW,Fin.reduceFinMk] <;> abel

theorem values (h : Copies (layout n) state u) (v : Vertex n) :
    Wv v u = 0 ∧ ‖incidence v u‖^2 = 8 - 4*Real.sqrt 2 := by
  obtain ⟨i,hi⟩ := tri_color v 0
  obtain ⟨x,j,k,hjk,hj,hk⟩ := adjacent_layout v i hi
  have ha := empty_site h (show color (tri v (i+1)).1 = 1 by rw [tri_next,hi,zero_add])
  have ho : occ (tri v (i+1)) u = 0 := by rw [occ,mul_apply_eq_comp,ha,map_zero]
  constructor
  · have hg := together_clear h x hjk
    rw [hj,hk] at hg
    rw [rotate v i,localW,LinearMap.add_apply,LinearMap.add_apply,hg,together,together,
      occ_comm (tri v (i+1)) (tri v (i+2)),mul_apply_eq_comp,mul_apply_eq_comp,ho,
      map_zero,map_zero,add_zero,add_zero]
  · rw [turn v i,ha,add_zero,← hj,← hk,h.pair,pair_value hjk]

theorem energy (h : Copies (layout n) state u) (Δ : ℝ) :
    rayleigh (cost n Δ) u = (2 - Real.sqrt 2) * filled n * 12 := by
  have he (v : Vertex n) : term Δ v u = 1/2*(8-4*Real.sqrt 2) := by
    rw [term,(values h v).2,rayleigh,(values h v).1]
    simp
  have hv : Fintype.card (Vertex n) = 6 * filled n := by
    rw [card_vertex]; unfold side filled; ring
  rw [cost_sum]
  simp only [he,sum_const,card_univ,hv,nsmul_eq_mul]
  push_cast
  ring

theorem bound (n : ℕ) (Δ μ : ℝ) :
    offsetDensity n Δ μ ≤ (2 - Real.sqrt 2 - μ) / 9 := by
  obtain ⟨u,h⟩ := copies_exist (layout n) state
  have hn : rayleigh (number _) state = 2 * 12 := by
    rw [← state_mass]
    exact ray_eigen (H := number Slot) (E := 2) (Module.End.mem_eigenspace_iff.mpr
      (by simpa using count))
  have ht := variation Δ μ u
  rw [excess,h.norm,state_mass,energy h,h.number,centres_count,hn,vol_eq] at ht
  push_cast at ht
  have hp : 0 < (filled n:ℝ) := by unfold filled; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht]

theorem width_ub {Δ μ : ℝ} (hm : μ ∈ agreement Δ) : μ ≤ 2 - Real.sqrt 2 := by
  have h := le_of_tendsto' hm.2 fun n => bound n Δ μ
  linarith

end Hex

end Kagome.Fold

namespace Kagome.Fold

open Gap

/-! The thermodynamic plateau width is the attained endpoint of
the interval where the energy density equals the crystal line. -/

variable {n : ℕ} {Δ μ ν : ℝ}

theorem number_le (ψ : Wave (Site n)) : rayleigh (number _) ψ ≤ vol n * ‖ψ‖^2 := by
  rw [number_count]
  refine (sum_le_sum fun x _ => ann_le x ψ).trans_eq ?_
  rw [sum_const,card_univ,card_site,nsmul_eq_mul]

theorem decreasing (n : ℕ) (hΔ : -(1/2) < Δ) (hp : 0 ≤ μ) (hh : μ ≤ ν) :
    offsetDensity n Δ ν ≤ offsetDensity n Δ μ := by
  obtain ⟨u,hu,he⟩ := minimizer n Δ μ
  apply le_of_mul_le_mul_right _ (vol_pos_R n)
  rw [he,excess]
  rcases le_total (0:ℝ) (rayleigh (number _) u - filled n * ‖u‖^2) with ht|ht
  · have hg := variation Δ ν u
    rw [hu,one_pow,mul_one,excess,hu,one_pow] at hg
    rw [hu,one_pow] at ht ⊢
    exact hg.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hh ht))
  · exact (mul_nonpos_of_nonpos_of_nonneg (density_le _ _ _) (vol_pos_R _).le).trans
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hp ht).trans (cost_nonneg hΔ u)))

theorem density_lip (n : ℕ) (Δ : ℝ) (hh : μ ≤ ν) :
    offsetDensity n Δ μ - (ν-μ) ≤ offsetDensity n Δ ν := by
  obtain ⟨u,hu,he⟩ := minimizer n Δ ν
  have hx : rayleigh (number _) u - filled n * ‖u‖^2 ≤ vol n := by
    refine (sub_le_self _ (by positivity)).trans ((number_le u).trans_eq ?_)
    rw [hu,one_pow,mul_one]
  have ht := variation Δ μ u
  rw [hu,one_pow,mul_one] at ht
  apply le_of_mul_le_mul_right _ (vol_pos_R n)
  rw [he,excess]
  unfold excess at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hh)]

theorem agree_small (hp : 0 < μ) (ht : μ < g Δ / K) : μ ∈ agreement Δ := by
  have he (n) : offsetDensity n Δ μ = 0 := by
    have hh : hs Δ - (hs Δ - μ) = μ := sub_sub_cancel _ _
    have hw := field_result n (hh.symm ▸ hp) (hh.symm ▸ ht)
    rw [offsetDensity,ground_eq hw.2.1,sub_self,zero_div]
  exact ⟨hp.le,by simp_rw [he]; exact tendsto_const_nhds⟩

theorem agree_nonempty (hΔ : -(1/2) < Δ) : (agreement Δ).Nonempty := by
  have hp := div_pos (g_pos hΔ) K_pos
  exact ⟨_,agree_small (half_pos hp) (half_lt_self hp)⟩

theorem agree_bdd (Δ : ℝ) : BddAbove (agreement Δ) :=
  ⟨2-Real.sqrt 2,fun _ hm => Hex.width_ub hm⟩

theorem width_bounds (hΔ : -(1/2) < Δ) :
    g Δ / K ≤ width Δ ∧ width Δ ≤ 2 - Real.sqrt 2 := by
  obtain ⟨μ,hμ⟩ := agree_nonempty hΔ
  have h₀ := hμ.1.trans (le_csSup (agree_bdd _) hμ)
  refine ⟨?_,csSup_le (agree_nonempty hΔ) (fun _ h => Hex.width_ub h)⟩
  by_contra! hn
  obtain ⟨t,hl,ht⟩ := exists_between hn
  exact hl.not_ge (le_csSup (agree_bdd _) (agree_small (h₀.trans_lt hl) ht))

theorem width_pos (hΔ : -(1/2) < Δ) : 0 < width Δ :=
  (div_pos (g_pos hΔ) K_pos).trans_le (width_bounds hΔ).1

theorem width_agrees (hΔ : -(1/2) < Δ) : width Δ ∈ agreement Δ := by
  obtain ⟨e,he⟩ := thermodynamic hΔ (width Δ)
  have hh : width Δ ≤ e + width Δ := by
    apply csSup_le (agree_nonempty hΔ)
    intro a ha
    have hu : a ≤ width Δ := le_csSup (agree_bdd _) ha
    have ht := le_of_tendsto_of_tendsto (ha.2.sub (tendsto_const_nhds (x := width Δ - a)))
      he (Eventually.of_forall fun n => density_lip n Δ hu)
    linarith
  have hz : e = 0 := le_antisymm (le_of_tendsto' he fun n => density_le n _ _) (by linarith)
  exact ⟨(width_pos hΔ).le,hz ▸ he⟩

theorem exact_interval (hΔ : -(1/2) < Δ) : agreement Δ = Set.Icc 0 (width Δ) := by
  ext μ
  constructor
  · exact fun hm => ⟨hm.1,le_csSup (agree_bdd _) hm⟩
  rintro ⟨hμ,hg⟩
  exact ⟨hμ,tendsto_of_tendsto_of_tendsto_of_le_of_le (width_agrees hΔ).2 tendsto_const_nhds
    (fun n => decreasing n hΔ hμ hg) (fun n => density_le n _ _)⟩

theorem outside (hΔ : -(1/2) < Δ) (hμ : width Δ < μ) :
    ∃ e < (0:ℝ), Tendsto (fun n => offsetDensity n Δ μ) atTop (𝓝 e) := by
  obtain ⟨e,he⟩ := thermodynamic hΔ μ
  refine ⟨e,(le_of_tendsto' he fun n => density_le n _ _).lt_of_ne ?_,he⟩
  rintro rfl
  exact hμ.not_ge (le_csSup (agree_bdd _) ⟨(width_pos hΔ).le.trans hμ.le,he⟩)

end Kagome.Fold
