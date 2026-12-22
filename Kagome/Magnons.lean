module

public import Kagome.Model

/-!
# The spin model and localized magnons

Check the incidence geometry in both triangle orientations. Derive the
saturation decomposition on the occupation basis, construct the exact
eigenstates and compute their overlaps. The last section handles fields
at and above saturation.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome

/-! The oriented triangular edges, colour classes, incidences and simple bonds. -/

variable {n : ℕ}

theorem side_range (L : ℕ) : (3 ∣ L ∧ 9 ≤ L) ↔ ∃ k, side k = L := by
  unfold side
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    exact ⟨j - 3, by omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨dvd_mul_right _ _, by omega⟩

theorem card_face (n : ℕ) : Fintype.card (Face n) = side n ^ 2 := by
  simp [Face, Coord, ZMod.card, sq]

theorem card_site (n : ℕ) : Fintype.card (Site n) = vol n := by
  rw [Fintype.card_prod, card_face, Fintype.card_fin, Nat.mul_comm]
  rfl

theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = 2 * side n ^ 2 := by
  rw [Fintype.card_prod, card_face, Fintype.card_bool, Nat.mul_comm]

theorem vol_eq (n : ℕ) : vol n = 9 * filled n := by
  unfold vol side filled
  ring

theorem filled_lb (n : ℕ) : 27 ≤ filled n := by
  unfold filled
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.le_add_left 3 n) 2)

theorem vol_pos (n : ℕ) : 0 < vol n := by
  rw [vol_eq]
  have := filled_lb n
  omega

@[simp] theorem color_add (x y : Face n) : color (x + y) = color x + color y := by
  simp only [color, Prod.fst_add, Prod.snd_add, map_sub, map_add]
  abel

@[simp] theorem color_sub (x y : Face n) : color (x - y) = color x - color y := by
  simp only [color, Prod.fst_sub, Prod.snd_sub, map_sub]
  abel

@[simp] theorem color_dir (i : Fin 3) : color (dir i : Face n) = 1 := by
  fin_cases i <;> simp [dir, color]; decide

@[simp] theorem color_tip (e : Site n) : color (tip e) = color e.1 + 1 := by
  simp [tip]

theorem color_ne (e : Site n) : color (tip e) ≠ color e.1 := by
  rw [color_tip]
  exact add_ne_left.mpr one_ne_zero

theorem owns (a : Color) (e : Site n) : color (owner a e) = a ↔ touches a e := by
  unfold owner touches
  split <;> simp_all

theorem colors (a b : Color) : a = b ∨ a = b + 1 ∨ a = b + 2 := by
  revert a b
  decide

theorem color_succ (a : Color) : a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by
  revert a
  decide

@[simp] theorem mem_palette {a : Color} {x : Face n} : x ∈ palette n a ↔ color x = a := by
  simp [palette]

theorem card_palette_step (n : ℕ) (a : Color) :
    (palette n a).card = (palette n (a + 1)).card := by
  refine card_bij' (fun x _ => x + dir 0) (fun x _ => x - dir 0) ?_ ?_ ?_ ?_
  · intro x hx
    simp [mem_palette.mp hx]
  · intro x hx
    simp [mem_palette.mp hx]
  · intros; exact add_sub_cancel_right _ _
  · intros; exact sub_add_cancel _ _

@[simp] theorem card_palette (n : ℕ) (a : Color) : (palette n a).card = filled n := by
  have h : ∀ b : Color, (palette n b).card = (palette n a).card := by
    intro b
    rcases colors b a with rfl|rfl|rfl
    · rfl
    · exact (card_palette_step n a).symm
    · rw [show a + 2 = a + 1 + 1 by ring, ← card_palette_step, ← card_palette_step]
  have q : Set.MapsTo (color (n := n)) (↑(univ : Finset (Face n))) (↑(univ : Finset Color)) :=
    fun _ _ => mem_univ _
  have t := card_eq_sum_card_fiberwise q
  change (univ : Finset (Face n)).card = ∑ b : Color, (palette n b).card at t
  simp only [h, card_univ, sum_const, smul_eq_mul, card_face, Color, ZMod.card] at t
  unfold side at t
  unfold filled
  nlinarith

theorem close_dir : (dir 0 : Face n) + dir 1 + dir 2 = 0 := by
  simp [dir, Prod.ext_iff]

theorem tri_tip (v : Vertex n) (i : Fin 3) : tip (tri v i) = (tri v (i + 1)).1 := by
  rcases v with ⟨x,b⟩
  cases b <;> fin_cases i <;> norm_num [tri, tip, Fin.reduceFinMk, dir, Prod.ext_iff]; abel

theorem tri_inj (v : Vertex n) : Function.Injective (tri v) := by
  rintro i j h
  have eq := congrArg Prod.snd h
  have : ∀ (b : Bool) (i j : Fin 3),
      (if i = 0 then 0 else if i = 1 then (if b then 2 else 1) else if b then 1 else 2 : Fin 3)
      = (if j = 0 then 0 else if j = 1 then (if b then 2 else 1) else if b then 1 else 2 : Fin 3) →
      i = j := by decide
  apply this v.2 i j
  simpa only [tri, apply_ite Prod.snd] using eq

theorem tri_next (v : Vertex n) (i : Fin 3) :
    color (tri v (i + 1)).1 = color (tri v i).1 + 1 := by
  rw [← tri_tip, color_tip]

theorem tri_color (v : Vertex n) (a : Color) : ∃ i, color (tri v i).1 = a := by
  rcases colors a (color (tri v 0).1) with h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨0+1,(tri_next v 0).trans h.symm⟩
  · exact ⟨0+1+1,by rw [tri_next, tri_next, h]; ring⟩

def order (b : Bool) (i : Fin 3) : Fin 3 :=
  if i = 0 then 0 else if i = 1 then (if b then 2 else 1) else if b then 1 else 2

theorem tri_order (v : Vertex n) (i : Fin 3) : (tri v i).2 = order v.2 i := by
  simp only [tri, apply_ite Prod.snd, order]

theorem tri_cell (b : Bool) (i : Fin 3) :
    Function.Injective fun x : Face n => tri (x,b) i := by
  intro x y h
  cases b <;> fin_cases i <;> simpa [tri] using h

theorem diff_sites (v : Vertex n) (i : Fin 3) : tri v i ≠ tri v (i + 1) := by
  intro h
  exact (show ∀ i : Fin 3, i ≠ i + 1 by decide) i (tri_inj v h)

theorem simple (n : ℕ) : Function.Injective (fun p : Vertex n × Fin 3 =>
    s(tri p.1 p.2, tri p.1 (p.2 + 1))) := by
  rintro ⟨⟨x,b⟩,i⟩ ⟨⟨y,c⟩,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have ho : ∀ b c i j, order b i = order c j → order b (i+1) = order c (j+1) →
        b = c ∧ i = j := by decide
    have f := congrArg Prod.snd h₁
    have g := congrArg Prod.snd h₂
    simp only [tri_order] at f g
    obtain ⟨rfl,rfl⟩ := ho b c i j f g
    rw [tri_cell b i h₁]
  · have f := congrArg (fun e : Site n => color e.1) h₁
    have g := congrArg (fun e : Site n => color e.1) h₂
    simp only [tri_next] at f g
    exact ((show ∀ a d : Color, a = d + 1 → a + 1 = d → False by decide) _ _ f g).elim

theorem tri_bij (b : Bool) : Function.Bijective (fun p : Site n => tri (p.1,b) p.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e := congrArg Prod.snd h
  simp only [tri_order] at e
  obtain rfl := (show ∀ b, Function.Injective (order b) by
    change ∀ b i j, order b i = order b j → i = j
    decide) b e
  exact Prod.ext (tri_cell b i h) rfl

theorem sum_tri {M : Type*} [AddCommMonoid M] (f : Site n → M) :
    ∑ v : Vertex n, ∑ i, f (tri v i) = (∑ e, f e) + ∑ e, f e := by
  have t (b : Bool) : ∑ x : Face n, ∑ i, f (tri (x,b) i) = ∑ e, f e := by
    have h := (Equiv.ofBijective _ (tri_bij (n := n) b)).sum_comp f
    rw [Fintype.sum_prod_type] at h
    exact h
  simp only [Fintype.sum_prod_type (α₁ := Face n) (α₂ := Bool), Fintype.sum_bool, sum_add_distrib, t]

end Kagome

namespace Kagome

/-! Occupation-basis formulas and the spin identities. -/

variable {X : Type}
variable {ι : Type} {e f : X} {s : Finset X}

theorem wave_sum (t : Finset ι) (ψ : ι → Wave X) (s : Finset X) :
    (∑ i ∈ t, ψ i) s = ∑ i ∈ t, ψ i s :=
  map_sum (EuclideanSpace.proj (𝕜 := ℂ) s) ψ t

variable [DecidableEq X]

theorem ann_apply (e : X) (ψ : Wave X) (s : Finset X) :
    ann e ψ s = if e ∈ s then 0 else ψ (insert e s) := rfl

@[simp] theorem ann_in (h : e ∈ s) (ψ : Wave X) : ann e ψ s = 0 := by
  simp [ann_apply,h]

theorem ann_out (h : e ∉ s) (ψ : Wave X) : ann e ψ s = ψ (insert e s) := by
  simp [ann_apply,h]

abbrev ket (s : Finset X) : Wave X := EuclideanSpace.single s 1

theorem ket_apply (s t : Finset X) : ket s t = if t = s then 1 else 0 := by
  exact PiLp.single_apply 2 ℂ s 1 t

variable [Fintype X]

@[simp] theorem ket_inner (s : Finset X) (ψ : Wave X) : inner ℂ (ket s) ψ = ψ s := by
  simp [ket, EuclideanSpace.inner_single_left]

omit [Fintype X] in
theorem ann_ket (e : X) (s : Finset X) :
    ann e (ket s) = if e ∈ s then ket (s.erase e) else 0 := by
  apply PiLp.ext
  intro t
  by_cases h : e ∈ s
  · rw [ite_eq_left h, ann_apply, ket_apply, ket_apply]
    by_cases k : e ∈ t
    · have g : t ≠ s.erase e := by rintro rfl; simp at k
      simp [k, g]
    · have g : insert e t = s ↔ t = s.erase e := by
        constructor
        · rintro rfl
          simp [erase_insert k]
        · intro eq
          rw [eq, insert_erase h]
      simp [k,g]
  · have g : insert e t ≠ s := by rintro rfl; simp at h
    simp [h,ann_apply,g]

theorem cre_apply (e : X) (ψ : Wave X) (s : Finset X) :
    cre e ψ s = if e ∈ s then ψ (s.erase e) else 0 := by
  rw [← ket_inner, cre, LinearMap.adjoint_inner_right, ann_ket]
  split <;> simp

theorem occ_apply (e : X) (ψ : Wave X) (s : Finset X) :
    occ e ψ s = if e ∈ s then ψ s else 0 := by
  rw [occ, mul_apply_eq_comp, cre_apply, ann_apply]
  by_cases h : e ∈ s
  · simp [h, insert_erase h]
  · simp [h]

@[simp] theorem number_apply (ψ : Wave X) (s : Finset X) :
    number X ψ s = (s.card : ℂ) * ψ s := by
  simp only [number, LinearMap.sum_apply, wave_sum, occ_apply]
  rw [sum_ite_mem _ _ (fun _ => ψ s), univ_inter, sum_const, nsmul_eq_mul]

theorem ann_cre (h : e ≠ f) : ann e * cre f = cre f * ann e := by
  ext ψ s
  simp only [mul_apply_eq_comp, ann_apply, cre_apply, erase_insert_of_ne h,
    mem_insert, mem_erase, ne_eq, h, Ne.symm h, false_or, not_false_eq_true, true_and]
  split <;> split <;> simp

omit [Fintype X] in
theorem ann_comm (e f : X) : ann e * ann f = ann f * ann e := by
  by_cases h : e = f
  · rw [h]
  ext ψ s
  simp only [mul_apply_eq_comp, ann_apply, mem_insert, h, Ne.symm h, false_or]
  rw [insert_comm]
  split <;> split <;> simp

theorem occ_comm (e f : X) : occ e * occ f = occ f * occ e := by
  ext ψ s
  simp only [mul_apply_eq_comp, occ_apply]
  split <;> split <;> simp

omit [Fintype X] in
theorem ann_sq (e : X) : ann e * ann e = 0 := by
  ext ψ s
  simp [ann_apply]

theorem sum_sz (X : Type) [Fintype X] [DecidableEq X] :
    (∑ i : X, sz i) = (Fintype.card X / 2 : ℂ) • (1 : Op X) - number X := by
  unfold sz number
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv]

theorem spin_xy (h : e ≠ f) :
    sx e * sx f + sy e * sy f = (2 : ℂ)⁻¹ • (cre e * ann f + cre f * ann e) := by
  have hI : (Complex.I * 2)⁻¹ * (Complex.I * 2)⁻¹ = - ((2 : ℂ)⁻¹ * 2⁻¹) := by
    rw [← mul_inv, mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, inv_neg, mul_inv]
  unfold sx sy
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hI]
  simp only [add_mul, mul_add, sub_mul, mul_sub, ann_cre h]
  module

theorem bond_expand (Δ : ℝ) (h : e ≠ f) :
    bond Δ e f = (2 : ℂ)⁻¹ • (cre e * ann f + cre f * ann e) +
      (Δ : ℂ) • ((4 : ℂ)⁻¹ • (1 : Op X) -
        (2 : ℂ)⁻¹ • (occ e + occ f) + occ e * occ f) := by
  rw [bond,spin_xy h]
  simp only [sz, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end Kagome

namespace Kagome

/-! The two-particle penalty is bounded by the squared incidence operator. -/

variable {X : Type} [Fintype X] [DecidableEq X] {e f k : X}

def together (e f : X) : Op X := occ e * occ f

def localF (e f k : X) : Op X :=
  LinearMap.adjoint (ann e + ann f + ann k) * (ann e + ann f + ann k)

def localW (e f k : X) : Op X := together e f + together f k + together k e

theorem together_apply (e f : X) (ψ : Wave X) (s : Finset X) :
    together e f ψ s = if e ∈ s ∧ f ∈ s then ψ s else 0 := by
  simp only [together, mul_apply_eq_comp, occ_apply, ite_and]

theorem together_sq (e f : X) (ψ : Wave X) :
    rayleigh (together e f) ψ = ‖together e f ψ‖ ^ 2 := by
  have : inner ℂ ψ (together e f ψ) = inner ℂ (together e f ψ) (together e f ψ) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply sum_congr rfl
    intro s _
    simp only [together_apply]
    split <;> simp
  rw [rayleigh, this, inner_self_eq_norm_sq_to_K]
  simp [sq]

omit [DecidableEq X] in
theorem ray_add (A B : Op X) (ψ : Wave X) :
    rayleigh (A + B) ψ = rayleigh A ψ + rayleigh B ψ := by
  simp [rayleigh]

theorem ray_W (e f k : X) (ψ : Wave X) :
    rayleigh (localW e f k) ψ =
      ‖together e f ψ‖ ^ 2 + ‖together f k ψ‖ ^ 2 + ‖together k e ψ‖ ^ 2 := by
  simp only [localW, ray_add, together_sq]

theorem ray_F (e f k : X) (ψ : Wave X) :
    rayleigh (localF e f k) ψ = ‖ann e ψ + ann f ψ + ann k ψ‖ ^ 2 := by
  rw [rayleigh,localF,mul_apply_eq_comp,LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp [sq]

def blockSum (t : Finset X) (g : Finset X → ℝ) :=
  ∑ s : Finset X with Disjoint t s, g s

def includeBit (e : X) (g : Finset X → ℝ) (s : Finset X) := g s + g (insert e s)

theorem split_bit {t : Finset X} (h : e ∉ t) (g : Finset X → ℝ) :
    blockSum t g = blockSum (insert e t) (includeBit e g) := by
  unfold blockSum includeBit
  have d : (univ.filter (Disjoint (insert e t))) =
      (univ.filter (Disjoint t)).filter fun s => e ∉ s := by
    ext; simp [disjoint_insert_left,and_comm]
  rw [sum_add_distrib,d,← sum_filter_add_sum_filter_not _ (fun s => e ∈ s) g, add_comm]
  congr 1
  refine sum_bij' (fun s _ => s.erase e) (fun s _ => insert e s) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨disjoint_of_subset_right (erase_subset _ _) hs.1,notMem_erase _ _⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨disjoint_insert_right.mpr ⟨h,hs.1⟩,mem_insert_self _ _⟩
  · exact fun s hs => insert_erase (mem_filter.mp hs).2
  · exact fun s hs => erase_insert (mem_filter.mp hs).2
  · exact fun s hs => (congrArg g (insert_erase (mem_filter.mp hs).2)).symm

theorem split_three (hef : e ≠ f) (hfk : f ≠ k) (hek : e ≠ k) (g : Finset X → ℝ) :
    ∑ s, g s = blockSum {k,f,e} (includeBit k (includeBit f (includeBit e g))) := by
  have h : ∑ s, g s = blockSum ∅ g := by simp [blockSum]
  rw [h, split_bit (notMem_empty e), insert_empty_eq, split_bit (show f ∉ ({e} : Finset X) by simp [hef.symm]),
    split_bit (show k ∉ ({f,e} : Finset X) by simp [hfk.symm,hek.symm])]

theorem pairs (a b c : ℂ) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 ≤ ‖a + b‖ ^ 2 + ‖a + c‖ ^ 2 + ‖b + c‖ ^ 2 := by
  have h := sq_nonneg ‖a+b+c‖
  simp only [norm_add_sq_real,inner_add_left] at h ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem W_le_F (hef : e ≠ f) (hfk : f ≠ k) (hek : e ≠ k) (ψ : Wave X) :
    rayleigh (localW e f k) ψ ≤ rayleigh (localF e f k) ψ := by
  rw [ray_W,ray_F]
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
  rw [split_three hef hfk hek, split_three hef hfk hek]
  apply sum_le_sum
  intro s hs
  have hd := (mem_filter.mp hs).2
  have he : e ∉ s := disjoint_left.mp hd (by simp)
  have hf : f ∉ s := disjoint_left.mp hd (by simp)
  have hk : k ∉ s := disjoint_left.mp hd (by simp)
  simp only [includeBit, together_apply, PiLp.add_apply, ann_apply, he,hf,hk,mem_insert,
    hef,hef.symm,hfk,hfk.symm,hek,hek.symm,or_false,or_true,and_true,
    and_false,ite_true,ite_false, norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add,add_zero]
  simp only [insert_comm f e,insert_comm k e,insert_comm k f]
  linarith only [pairs (ψ (insert e (insert f s))) (ψ (insert e (insert k s)))
    (ψ (insert f (insert k s))), sq_nonneg ‖ψ (insert e s) + ψ (insert f s) + ψ (insert k s)‖]

end Kagome

namespace Kagome

/-! Saturation identity with the polarized reference energy retained. -/

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def incidence (v : Vertex n) : Op (Site n) := ∑ i, ann (tri v i)

def Fv (v : Vertex n) : Op (Site n) := localF (tri v 0) (tri v 1) (tri v 2)
def Wv (v : Vertex n) : Op (Site n) := localW (tri v 0) (tri v 1) (tri v 2)
def F (n : ℕ) : Op (Site n) := ∑ v, Fv v
def W (n : ℕ) : Op (Site n) := ∑ v, Wv v
def cost (n : ℕ) (Δ : ℝ) : Op (Site n) := (2 : ℂ)⁻¹ • F n + (Δ : ℂ) • W n

theorem Fv_eq (v : Vertex n) :
    Fv v = LinearMap.adjoint (incidence v) * incidence v := by
  simp only [Fv, localF, incidence, Fin.sum_univ_three]

theorem F_expand (i j k : X) :
    localF i j k = occ i + occ j + occ k + (cre i * ann j + cre j * ann i) +
      (cre j * ann k + cre k * ann j) + (cre k * ann i + cre i * ann k) := by
  simp only [localF, cre, occ, map_add, add_mul, mul_add]
  abel

theorem exchange_three (Δ : ℝ) (i j k : X) (h : i ≠ j) (l : j ≠ k) (p : k ≠ i) :
    bond Δ i j + bond Δ j k + bond Δ k i =
      ((3 : ℂ) * Δ / 4) • (1 : Op X) +
      (2 : ℂ)⁻¹ • localF i j k + (Δ : ℂ) • localW i j k -
      ((1 : ℂ) / 2 + Δ) • (occ i + occ j + occ k) := by
  rw [bond_expand Δ h, bond_expand Δ l, bond_expand Δ p, F_expand]
  unfold localW together
  module

theorem exchange_tri (Δ : ℝ) (v : Vertex n) :
    (∑ i : Fin 3, bond Δ (tri v i) (tri v (i + 1))) =
      ((3 : ℂ) * Δ / 4) • (1 : Op (Site n)) +
      (2 : ℂ)⁻¹ • Fv v + (Δ : ℂ) • Wv v -
      ((1 : ℂ) / 2 + Δ) • (∑ i, occ (tri v i)) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact exchange_three Δ (tri v 0) (tri v 1) (tri v 2)
    (diff_sites v 0) (diff_sites v 1) (diff_sites v 2)

theorem ham_expand (n : ℕ) (Δ h : ℝ) :
    ham n Δ h = (polarized n Δ h : ℂ) • (1 : Op (Site n)) + cost n Δ -
      ((hs Δ - h : ℝ) : ℂ) • number (Site n) := by
  unfold ham
  simp_rw [exchange_tri]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, card_vertex, ← Finset.smul_sum, ← Finset.smul_sum,
    ← Finset.smul_sum, sum_tri occ, sum_sz, card_site]
  unfold cost F W number polarized hs vol
  push_cast
  module

theorem line_expand (n : ℕ) (Δ h : ℝ) :
    ham n Δ h - (line n Δ h : ℂ) • (1 : Op (Site n)) =
      cost n Δ - ((hs Δ - h : ℝ) : ℂ) •
      (number (Site n) - (filled n : ℂ) • (1 : Op (Site n))) := by
  rw [ham_expand, line]
  push_cast
  module

omit [DecidableEq X] in
theorem ray_sum {ι : Type} (t : Finset ι) (A : ι → Op X) (ψ : Wave X) :
    rayleigh (∑ i ∈ t, A i) ψ = ∑ i ∈ t, rayleigh (A i) ψ := by
  simp [rayleigh,LinearMap.sum_apply]

omit [DecidableEq X] in
theorem ray_smul (a : ℝ) (A : Op X) (ψ : Wave X) :
    rayleigh ((a : ℂ) • A) ψ = a * rayleigh A ψ := by
  rw [rayleigh,LinearMap.smul_apply,inner_smul_right]
  simp [rayleigh]

omit [DecidableEq X] in
theorem ray_sub (A B : Op X) (ψ : Wave X) :
    rayleigh (A - B) ψ = rayleigh A ψ - rayleigh B ψ := by
  simp [rayleigh]

omit [DecidableEq X] in
theorem ray_one (ψ : Wave X) :
    rayleigh (1 : Op X) ψ = ‖ψ‖ ^ 2 := by
  simp [rayleigh,inner_self_eq_norm_sq_to_K,sq]

theorem ray_cost (Δ : ℝ) (ψ : Wave (Site n)) :
    rayleigh (cost n Δ) ψ = 1/2 * rayleigh (F n) ψ + Δ * rayleigh (W n) ψ := by
  rw [cost,ray_add, show (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) by norm_num, ray_smul, ray_smul]

theorem ray_ham (Δ h : ℝ) (ψ : Wave (Site n)) :
    rayleigh (ham n Δ h) ψ = polarized n Δ h * ‖ψ‖ ^ 2 + rayleigh (cost n Δ) ψ -
      (hs Δ - h) * rayleigh (number (Site n)) ψ := by
  rw [ham_expand,ray_sub,ray_add,ray_smul,ray_one,ray_smul]

theorem Fv_form (v : Vertex n) (ψ : Wave (Site n)) :
    rayleigh (Fv v) ψ = ‖incidence v ψ‖ ^ 2 := by
  simp only [Fv, ray_F, incidence, Fin.sum_univ_three, LinearMap.add_apply]

theorem F_form (ψ : Wave (Site n)) :
    rayleigh (F n) ψ = ∑ v, ‖incidence v ψ‖ ^ 2 := by
  simp only [F, ray_sum, Fv_form]

theorem FW_bounds (ψ : Wave (Site n)) :
    0 ≤ rayleigh (W n) ψ ∧ rayleigh (W n) ψ ≤ rayleigh (F n) ψ := by
  rw [F,W,ray_sum,ray_sum]
  constructor
  · apply sum_nonneg
    intro v _
    rw [Wv, ray_W]
    positivity
  · apply sum_le_sum
    intro v _
    exact W_le_F (diff_sites v 0) (diff_sites v 1) (Ne.symm (diff_sites v 2)) ψ

theorem g_pos {Δ : ℝ} (hΔ : -(1/2) < Δ) : 0 < g Δ := by
  exact lt_min (by norm_num) (by linarith)

theorem cost_lb (Δ : ℝ) (ψ : Wave (Site n)) :
    g Δ * rayleigh (F n) ψ ≤ rayleigh (cost n Δ) ψ := by
  obtain ⟨hw,hf⟩ := FW_bounds ψ
  rw [ray_cost]
  rcases le_total 0 Δ with h|h
  · rw [g,min_eq_left (by linarith)]
    nlinarith
  · rw [g,min_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonpos_left hf h]

theorem cost_nonneg {Δ : ℝ} (hΔ : -(1/2) < Δ) (ψ : Wave (Site n)) :
    0 ≤ rayleigh (cost n Δ) ψ :=
  (mul_nonneg (g_pos hΔ).le ((FW_bounds ψ).1.trans (FW_bounds ψ).2)).trans (cost_lb Δ ψ)

theorem F_zero_iff {ψ : Wave (Site n)} :
    rayleigh (F n) ψ = 0 ↔ ∀ v, incidence v ψ = 0 := by
  rw [F_form, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

theorem localW_zero {e f k : X} (h : e ≠ f) (l : f ≠ k) (p : e ≠ k)
    {ψ : Wave X} (z : rayleigh (localF e f k) ψ = 0) :
    localW e f k ψ = 0 := by
  have hw := W_le_F h l p ψ
  rw [z,ray_W] at hw
  have t : ∀ i j, 0 ≤ ‖together i j ψ‖ ^ 2 := fun _ _ => sq_nonneg _
  have a : together e f ψ = 0 :=
    norm_eq_zero.mp (by nlinarith [t e f,t f k,t k e])
  have b : together f k ψ = 0 :=
    norm_eq_zero.mp (by nlinarith [t e f,t f k,t k e])
  have c : together k e ψ = 0 :=
    norm_eq_zero.mp (by nlinarith [t e f,t f k,t k e])
  simp [localW,a,b,c]

theorem cost_zero (Δ : ℝ) {ψ : Wave (Site n)} (h : ∀ v, incidence v ψ = 0) :
    cost n Δ ψ = 0 := by
  have hf : F n ψ = 0 := by
    simp [F,Fv_eq,LinearMap.sum_apply,h]
  have hw : W n ψ = 0 := by
    rw [W, LinearMap.sum_apply]
    refine sum_eq_zero fun v _ => localW_zero (diff_sites v 0) (diff_sites v 1)
      (Ne.symm (diff_sites v 2)) ?_
    change rayleigh (Fv v) ψ = 0
    simp [Fv_form,h]
  simp [cost,hf,hw]

theorem cost_form_zero_iff {Δ : ℝ} (hΔ : -(1/2) < Δ) {ψ : Wave (Site n)} :
    rayleigh (cost n Δ) ψ = 0 ↔ ∀ v, incidence v ψ = 0 := by
  constructor
  · intro h
    apply F_zero_iff.mp
    have hg := g_pos hΔ
    have a := (FW_bounds ψ).1.trans (FW_bounds ψ).2
    nlinarith [cost_lb Δ ψ]
  · intro h
    simp [rayleigh,cost_zero Δ h]

end Kagome

namespace Kagome

/-! Alternating one-particle factors on arbitrary subsets of a colour class. -/

variable {n : ℕ} {a : Color} {t : Finset (Face n)} {e : Site n} {s : Finset (Site n)}

def Pattern (a : Color) (t : Finset (Face n)) (s : Finset (Site n)) : Prop :=
  s.card = t.card ∧ (∀ e ∈ s, touches a e) ∧ s.image (owner a) = t

def phase (a : Color) (s : Finset (Site n)) : ℂ :=
  (-1 : ℂ) ^ (s.filter fun e => color (tip e) = a).card

def tile (a : Color) (t : Finset (Face n)) : Wave (Site n) :=
  WithLp.toLp 2 fun s => if Pattern a t s then phase a s else 0

theorem tile_apply (a : Color) (t : Finset (Face n)) (s : Finset (Site n)) :
    tile a t s = if Pattern a t s then phase a s else 0 := rfl

theorem crystal_eq (n : ℕ) (a : Color) : crystal n a = tile a (palette n a) := by
  apply PiLp.ext
  intro s
  simp only [crystal,PiLp.toLp_apply,tile_apply,Fits,Pattern,card_palette,phase]
  split
  next h => exact ite_eq_left h
  next h => exact ite_eq_right h

theorem Pattern.unique (p : Pattern a t s) : Set.InjOn (owner a) (↑s : Set (Site n)) :=
  card_image_iff.mp (by rw [p.2.2,p.1])

theorem Fits.unique (p : Fits a s) : Set.InjOn (owner a) (↑s : Set (Site n)) :=
  card_image_iff.mp (by rw [p.2.2,p.1,card_palette])

theorem pattern_insert (e : Site n) (a : Color) (s : Finset (Site n)) (t : Finset (Face n)) :
    (e ∉ s ∧ Pattern a t (insert e s)) ↔
      touches a e ∧ owner a e ∈ t ∧ Pattern a (t.erase (owner a e)) s := by
  constructor
  · rintro ⟨h,p⟩
    have hm : owner a e ∈ t := by
      rw [← p.2.2]
      exact mem_image_of_mem _ (mem_insert_self _ _)
    have he : owner a e ∉ s.image (owner a) := by
      intro he
      obtain ⟨f,hf,eq⟩ := mem_image.mp he
      exact h ((p.unique (mem_insert_of_mem hf) (mem_insert_self _ _) eq) ▸ hf)
    refine ⟨p.2.1 _ (mem_insert_self _ _),hm,?_,fun f hf => p.2.1 f (mem_insert_of_mem hf),?_⟩
    · rw [card_erase_of_mem hm, ← p.1, card_insert_of_notMem h, Nat.add_sub_cancel]
    · rw [← p.2.2,image_insert, erase_insert he]
  · rintro ⟨he,hm,p⟩
    have h : e ∉ s := by
      intro h
      have r := mem_image_of_mem (owner a) h
      rw [p.2.2] at r
      exact notMem_erase _ _ r
    refine ⟨h,?_,?_,?_⟩
    · rw [card_insert_of_notMem h,p.1,card_erase_of_mem hm]
      exact Nat.sub_add_cancel (card_pos.mpr ⟨_,hm⟩)
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact he
      · exact p.2.1 f hf
    · rw [image_insert,p.2.2,insert_erase hm]

theorem phase_add (h : e ∉ s) (a : Color) :
    phase a (insert e s) = (if color (tip e) = a then -1 else 1) * phase a s := by
  unfold phase
  by_cases he : color (tip e) = a
  · have hm : e ∉ s.filter (fun i => color (tip i) = a) := fun h' => h (mem_filter.mp h').1
    rw [filter_insert,ite_eq_left he,card_insert_of_notMem hm,pow_succ,mul_comm]
    simp [he]
  · rw [filter_insert,ite_eq_right he,ite_eq_right he,one_mul]

theorem ann_tile (a : Color) (t : Finset (Face n)) (e : Site n) :
    ann e (tile a t) =
      if touches a e ∧ owner a e ∈ t then
        (if color (tip e) = a then (-1 : ℂ) else 1) • tile a (t.erase (owner a e))
      else 0 := by
  apply PiLp.ext
  intro s
  rw [ann_apply,tile_apply]
  by_cases h : touches a e ∧ owner a e ∈ t
  · rw [ite_eq_left h,PiLp.smul_apply,smul_eq_mul,tile_apply]
    by_cases p : Pattern a (t.erase (owner a e)) s
    · obtain ⟨he,hp⟩ := (pattern_insert e a s t).mpr ⟨h.1,h.2,p⟩
      rw [ite_eq_right he,ite_eq_left hp,ite_eq_left p,phase_add he]
    · rw [ite_eq_right p,mul_zero]
      split
      · rfl
      next he =>
        exact ite_eq_right (fun hp => p ((pattern_insert e a s t).mp ⟨he,hp⟩).2.2)
  · rw [ite_eq_right h,PiLp.zero_apply]
    split
    · rfl
    next he =>
      refine ite_eq_right fun hp => ?_
      exact h (let q := (pattern_insert e a s t).mp ⟨he,hp⟩; ⟨q.1,q.2.1⟩)

theorem tile_number (a : Color) (t : Finset (Face n)) :
    number (Site n) (tile a t) = (t.card : ℂ) • tile a t := by
  apply PiLp.ext
  intro s
  rw [number_apply,PiLp.smul_apply,smul_eq_mul,tile_apply]
  split
  next p => rw [p.1]
  · simp

theorem incidence_tile (a : Color) (t : Finset (Face n)) (v : Vertex n) :
    incidence v (tile a t) = 0 := by
  obtain ⟨i,hi⟩ := tri_color v a
  have hc : color (tri v (i + 1)).1 = a + 1 := (tri_next v i).trans (by rw [hi])
  have hd : color (tri v (i + 1 + 1)).1 = a + 2 := by
    rw [tri_next,hc]
    ring
  have hw : i + 1 + 1 + 1 = i := (by decide : ∀ j : Fin 3, j + 1 + 1 + 1 = j) i
  have h : (∑ j, ann (tri v j)) =
      ann (tri v i) + ann (tri v (i+1)) + ann (tri v (i+1+1)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => ann (tri v j)), Fin.sum_univ_three]
    simp only [Equiv.coe_addLeft,add_zero,(show ∀ j : Fin 3, j + 2 = j + 1 + 1 by decide) i]
  rw [incidence,h,LinearMap.add_apply, LinearMap.add_apply,ann_tile,ann_tile,ann_tile]
  have h₁ := (color_succ a).1
  have h₂ := (color_succ a).2.1
  simp only [touches,owner,tri_tip,hw,hi,hc,hd,h₁,h₂,ite_true,ite_false,
    true_or,false_or,true_and,false_and,neg_smul,one_smul,add_zero]
  split <;> simp

theorem tile_cost (Δ : ℝ) (a : Color) (t : Finset (Face n)) : cost n Δ (tile a t) = 0 :=
  cost_zero Δ (incidence_tile a t)

theorem ham_tile (Δ h : ℝ) (a : Color) (t : Finset (Face n)) :
    ham n Δ h (tile a t) =
      ((polarized n Δ h - (hs Δ - h) * t.card : ℝ) : ℂ) • tile a t := by
  rw [ham_expand]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,
    tile_cost,add_zero,tile_number,smul_smul]
  push_cast
  module

end Kagome

namespace Kagome

/-! Count physical configurations without expanding the full Hilbert space. -/

abbrev Choice := Bool × Fin 3

variable {n : ℕ} {a : Color} {t : Finset (Face n)} {e : Site n} {s : Finset (Site n)}

def rim (x : Face n) (c : Choice) : Site n :=
  (if c.1 then x - dir c.2 else x,c.2)

def label (a : Color) (e : Site n) : Choice := (decide (color (tip e) = a),e.2)

theorem rim_owner {x : Face n} (h : color x = a) (c : Choice) : owner a (rim x c) = x := by
  rcases c with ⟨b,i⟩
  cases b
  · simp [owner, rim, h]
  · have hn : a - 1 ≠ a := by
      intro he
      exact (color_succ a).1 ((sub_eq_iff_eq_add.mp he).symm)
    simp [owner,rim,tip,h,hn]

theorem rim_touches {x : Face n} (h : color x = a) (c : Choice) :
    touches a (rim x c) := (owns a _).mp ((congrArg color (rim_owner h c)).trans h)

theorem label_rim {x : Face n} (h : color x = a) (c : Choice) : label a (rim x c) = c := by
  rcases c with ⟨b,i⟩
  cases b
  · simp [label,rim,tip,h,(color_succ a).1]
  · simp [label,rim,tip,h]

theorem rim_label (h : touches a e) : rim (owner a e) (label a e) = e := by
  rcases e with ⟨x,i⟩
  rcases h with h|h
  · have he := (color_ne (x,i))
    rw [h] at he
    simp only [rim,owner,label,he,decide_false,ite_eq_left h]
    rfl
  · have he : color x ≠ a := fun q => color_ne (x,i) (h.trans q.symm)
    simp only [rim,owner,label,he,h,decide_true,ite_true,ite_false]
    simp [tip]

def pack (t : Finset (Face n)) (f : ↥t → Choice) : Finset (Site n) :=
  univ.image fun x : ↥t => rim x.val (f x)

theorem mem_pack (f : ↥t → Choice) :
    e ∈ pack t f ↔ ∃ x : ↥t, rim x.val (f x) = e := by
  simp [pack]

theorem pack_pattern (ht : t ⊆ palette n a) (f : ↥t → Choice) : Pattern a t (pack t f) := by
  have eq (x : ↥t) := mem_palette.mp (ht x.property)
  refine ⟨?_,?_,?_⟩
  · unfold pack
    rw [card_image_of_injective,card_univ,Fintype.card_coe]
    intro x y h
    have q := congrArg (owner a) h
    rw [rim_owner (eq x),rim_owner (eq y)] at q
    exact Subtype.ext q
  · intro e he
    obtain ⟨x,rfl⟩ := (mem_pack f).mp he
    exact rim_touches (eq x) _
  · ext y
    simp only [pack,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨e,⟨x,rfl⟩,rfl⟩
      rw [rim_owner (eq x)]
      exact x.property
    · intro hy
      let x : ↥t := ⟨y,hy⟩
      exact ⟨_,⟨x,rfl⟩,rim_owner (eq x) (f x)⟩

theorem pack_inj (ht : t ⊆ palette n a) : Function.Injective (pack t) := by
  intro f g h
  funext x
  have hx : rim x.val (f x) ∈ pack t g := h ▸ (mem_pack f).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (mem_pack g).mp hx
  have eq (z : ↥t) := mem_palette.mp (ht z.property)
  have he := congrArg (owner a) hy
  rw [rim_owner (eq y),rim_owner (eq x)] at he
  obtain rfl := Subtype.ext he
  exact (label_rim (eq y) (f y)).symm.trans
    ((congrArg (label a) hy.symm).trans (label_rim (eq y) (g y)))

theorem Pattern.rep (p : Pattern a t s) : ∃ f : ↥t → Choice, pack t f = s := by
  have each : ∀ x : ↥t, ∃ e ∈ s, owner a e = x.val := by
    intro x
    apply mem_image.mp
    rw [p.2.2]
    exact x.property
  choose select hs ho using each
  let f : ↥t → Choice := fun x => label a (select x)
  have hr (x : ↥t) : rim x.val (f x) = select x := by
    have r := rim_label (p.2.1 (select x) (hs x))
    rwa [ho x] at r
  refine ⟨f,?_⟩
  ext e
  rw [mem_pack]
  constructor
  · rintro ⟨x,rfl⟩
    rw [hr]
    exact hs x
  · intro he
    have hm : owner a e ∈ t := by
      rw [← p.2.2]
      exact mem_image_of_mem _ he
    let x : ↥t := ⟨owner a e,hm⟩
    exact ⟨x,(hr x).trans (p.unique (hs x) he (ho x))⟩

theorem count_pattern (ht : t ⊆ palette n a) :
    (univ.filter (Pattern a t)).card = 6 ^ t.card := by
  have eq : univ.filter (Pattern a t) = univ.image (pack t) := by
    ext s
    simp only [mem_filter,mem_image,mem_univ,true_and]
    exact ⟨fun p => p.rep,by rintro ⟨f,rfl⟩; exact pack_pattern ht f⟩
  rw [eq, card_image_of_injective _ (pack_inj ht),card_univ,Fintype.card_fun,Fintype.card_coe]
  simp [Choice]

@[simp] theorem norm_phase (a : Color) (s : Finset (Site n)) : ‖phase a s‖ = 1 := by
  simp [phase]

theorem norm_tile_sq (ht : t ⊆ palette n a) : ‖tile a t‖ ^ 2 = (6 : ℝ) ^ t.card := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ s : Finset (Site n), if Pattern a t s then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro s _
      rw [tile_apply]
      split <;> simp
    _ = _ := by rw [sum_boole,count_pattern ht]; push_cast; rfl

theorem tile_ne (ht : t ⊆ palette n a) : tile a t ≠ 0 := by
  intro h
  have q := norm_tile_sq ht
  rw [h, norm_zero] at q
  have : (0 : ℝ) < 6 ^ t.card := by positivity
  linarith

theorem crystal_ne (n : ℕ) (a : Color) : crystal n a ≠ 0 := by
  rw [crystal_eq]
  exact tile_ne (Subset.rfl)

theorem norm_crystal_sq (n : ℕ) (a : Color) : ‖crystal n a‖ ^ 2 = (6 : ℝ) ^ filled n := by
  rw [crystal_eq, norm_tile_sq (Subset.rfl),card_palette]

@[simp] theorem norm_omega (n : ℕ) (a : Color) : ‖omega n a‖ = 1 := by
  simp [omega,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (crystal_ne n a))]

end Kagome

namespace Kagome

/-! Overlap is nonzero on every finite torus. Common occupations all have the same sign. -/

variable {n : ℕ} {a : Color} {s : Finset (Site n)}

def common (n : ℕ) (a : Color) : Finset (Finset (Site n)) :=
  univ.filter fun s => Fits a s ∧ Fits (a+1) s

theorem mem_common : s ∈ common n a ↔ Fits a s ∧ Fits (a+1) s := by
  simp [common]

theorem shared (h : s ∈ common n a) {e : Site n} (he : e ∈ s) :
    color e.1 = a ∧ color (tip e) = a + 1 := by
  obtain ⟨p,q⟩ := mem_common.mp h
  have r := p.2.1 e he
  have t := q.2.1 e he
  rw [touches,color_tip] at r t
  rw [color_tip]
  exact (show ∀ i j : Color, (i = j ∨ i + 1 = j) → (i = j + 1 ∨ i + 1 = j + 1) →
    i = j ∧ i + 1 = j + 1 by decide) _ _ r t

theorem common_nonempty (n : ℕ) (a : Color) : (common n a).Nonempty := by
  let E : Face n → Site n := fun x => (x,0)
  let t := (palette n a).image E
  have hc : t.card = filled n := by
    unfold t
    rw [card_image_of_injective,card_palette]
    exact fun _ _ he => congrArg Prod.fst he
  have he (x : Face n) (hx : x ∈ palette n a) : color (tip (E x)) = a+1 := by
    rw [color_tip]
    exact congrArg (·+1) (mem_palette.mp hx)
  refine ⟨t,mem_common.mpr ⟨⟨hc,?_,?_⟩,⟨hc,?_,?_⟩⟩⟩
  · intro e h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Or.inl (mem_palette.mp hx)
  · ext y
    constructor
    · intro hy
      obtain ⟨e,h,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_palette.mpr ((owns _ _).mpr (Or.inl (mem_palette.mp hx)))
    · intro hy
      exact mem_image.mpr ⟨E y,mem_image_of_mem _ hy,ite_eq_left (mem_palette.mp hy)⟩
  · intro e h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact Or.inr (he x hx)
  · ext y
    constructor
    · intro hy
      obtain ⟨e,h,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_palette.mpr ((owns _ _).mpr (Or.inr (he x hx)))
    · intro hy
      have hx : color (y - dir 0) = a := by simp [mem_palette.mp hy]
      refine mem_image.mpr ⟨E (y - dir 0),mem_image_of_mem _ (mem_palette.mpr hx),?_⟩
      simp [owner,E,tip,hx,Ne.symm (color_succ a).1]

theorem common_bound (n : ℕ) (a : Color) : (common n a).card ≤ 3 ^ filled n := by
  let build (f : ↥(palette n a) → Fin 3) := pack (palette n a) fun x => (false,f x)
  have h : common n a ⊆ univ.image build := by
    intro s hs
    have p : Pattern a (palette n a) s := by
      simpa only [Pattern,Fits,card_palette] using (show Fits a s from (mem_common.mp hs).1)
    obtain ⟨f,rfl⟩ := p.rep
    refine mem_image.mpr ⟨fun x => (f x).2,mem_univ _,congrArg (pack (palette n a)) ?_⟩
    funext x
    have hm := (mem_pack f).mpr ⟨x,rfl⟩
    have h₁ := (shared hs hm).2
    have ht := label_rim (mem_palette.mp x.property) (f x)
    have h₂ : color (tip (rim x.val (f x))) ≠ a := h₁ ▸ (color_succ a).1
    simp only [label,h₂,decide_false] at ht
    exact ht
  exact (card_le_card h).trans
    (card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_coe,card_palette,Fintype.card_fin]))

theorem crystal_amp (n : ℕ) (a : Color) (s : Finset (Site n)) :
    crystal n a s = if Fits a s then phase a s else 0 := rfl

theorem common_term (a : Color) (s : Finset (Site n)) :
    inner ℂ (crystal n a s) (crystal n (a+1) s) =
      if s ∈ common n a then (-1 : ℂ) ^ filled n else 0 := by
  rw [RCLike.inner_apply,crystal_amp,crystal_amp]
  by_cases h : s ∈ common n a
  · obtain ⟨p,q⟩ := mem_common.mp h
    have ha : s.filter (fun e => color (tip e) = a) = ∅ :=
      filter_eq_empty_iff.mpr fun _ he => fun he' => (color_succ a).1
        ((shared h he).2.symm.trans he')
    have hb : s.filter (fun e => color (tip e) = a+1) = s :=
      filter_eq_self.mpr fun _ he => (shared h he).2
    rw [ite_eq_left p,ite_eq_left q,ite_eq_left h,phase,phase,ha,hb,p.1]
    simp
  · have hn := mt mem_common.mpr h
    rw [ite_eq_right h]
    by_cases p : Fits a s
    · rw [ite_eq_right (show ¬ Fits (a+1) s from fun q => hn ⟨p,q⟩),zero_mul]
    · rw [ite_eq_right p,map_zero,mul_zero]

theorem common_inner (n : ℕ) (a : Color) :
    inner ℂ (crystal n a) (crystal n (a+1)) =
      ((common n a).card : ℂ) * (-1 : ℂ) ^ filled n := by
  simp only [PiLp.inner_apply,common_term]
  rw [sum_ite_mem _ _ (fun _ => (-1 : ℂ) ^ filled n),univ_inter,sum_const,nsmul_eq_mul]

theorem overlap_exact (n : ℕ) (a : Color) :
    ‖inner ℂ (omega n a) (omega n (a+1))‖ =
      ((common n a).card : ℝ) / 6 ^ filled n := by
  have he : ‖crystal n (a+1)‖ = ‖crystal n a‖ := by
    nlinarith [norm_crystal_sq n (a+1),norm_crystal_sq n a,
      norm_nonneg (crystal n (a+1)), norm_nonneg (crystal n a)]
  rw [omega, omega, inner_smul_left,inner_smul_right, common_inner,he]
  simp only [map_inv₀,Complex.conj_ofReal,norm_mul,norm_inv, Complex.norm_real,Real.norm_eq_abs,
    abs_norm,Complex.norm_natCast,norm_pow,norm_neg,norm_one,one_pow,mul_one]
  rw [← mul_assoc,← sq,inv_pow, norm_crystal_sq,div_eq_mul_inv,mul_comm]

theorem overlap (n : ℕ) {a b : Color} (hab : a ≠ b) :
    0 < ‖inner ℂ (omega n a) (omega n b)‖ ∧
    ‖inner ℂ (omega n a) (omega n b)‖ ≤ (1 / 2 : ℝ) ^ filled n := by
  have p (c : Color) : 0 < ‖inner ℂ (omega n c) (omega n (c+1))‖ ∧
      ‖inner ℂ (omega n c) (omega n (c+1))‖ ≤ (1/2 : ℝ) ^ filled n := by
    rw [overlap_exact]
    have lo := card_pos.mpr (common_nonempty n c)
    have hi : ((common n c).card : ℝ) ≤ (3 : ℝ) ^ filled n := by exact_mod_cast common_bound n c
    refine ⟨by positivity, (div_le_div_of_nonneg_right hi (by positivity)).trans ?_⟩
    rw [← div_pow, show (3:ℝ)/6 = 1/2 by norm_num]
  rcases (show ∀ i j : Color, i ≠ j → j = i+1 ∨ i = j+1 by decide) a b hab with h|h
  · rw [h]; exact p a
  · rw [norm_inner_symm,h]; exact p b

end Kagome

namespace Kagome

/-! Independent crystal vectors, their span and the quantized magnetization. -/

theorem overlap_limit {a b : Color} (h : a ≠ b) :
    Tendsto (fun n => ‖inner ℂ (omega n a) (omega n b)‖) atTop (𝓝 0) := by
  have ht : Tendsto filled atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)
    intro n
    change n ≤ 3 * (n + 3) ^ 2
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (overlap n h).2) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1 : ℝ)/2 < 1)).comp ht

theorem omega_independent (n : ℕ) : LinearIndependent ℂ (omega n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨a,ha,hmax⟩ := exists_max_image univ (fun a : Color => ‖c a‖) univ_nonempty
  let t := (univ : Finset Color).erase a
  have ht : t.card = 2 := by
    rw [show t = univ.erase a by rfl,card_erase_of_mem ha,card_univ,ZMod.card]
  have hz : c a + ∑ b ∈ t, c b * inner ℂ (omega n a) (omega n b) = 0 := by
    have h := congrArg (inner ℂ (omega n a)) hc
    rw [inner_sum,← add_sum_erase _ _ ha] at h
    simpa only [inner_smul_right,inner_self_eq_norm_sq_to_K,norm_omega,
      RCLike.ofReal_one,one_pow,mul_one,inner_zero_right] using h
  have hbound : ‖c a‖ ≤ 2 * (‖c a‖ * (1 / 4)) := by
    conv_lhs => rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ t, ‖c a‖ * (1/4) := by
        refine sum_le_sum fun b hb => ?_
        rw [norm_mul]
        refine mul_le_mul (hmax b (mem_univ _)) ?_ (norm_nonneg _) (norm_nonneg _)
        have hne := (mem_erase.mp hb).1
        refine (overlap n (Ne.symm hne)).2.trans ?_
        have hq := filled_lb n
        exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
          (show 2 ≤ filled n by omega)).trans (by norm_num)
      _ = _ := by rw [sum_const,ht,nsmul_eq_mul]; norm_num
  intro i
  exact norm_eq_zero.mp (by linarith [norm_nonneg (c i),hmax i (mem_univ _)])

theorem dim_crystals (n : ℕ) : Module.finrank ℂ (crystals n) = 3 := by
  rw [crystals,finrank_span_eq_card (omega_independent n),ZMod.card]

theorem orthobasis (n : ℕ) : Nonempty (OrthonormalBasis Color ℂ (crystals n)) := by
  have h : Fintype.card (Fin (Module.finrank ℂ (crystals n))) = Fintype.card Color := by
    rw [Fintype.card_fin,dim_crystals,ZMod.card]
  exact ⟨(stdOrthonormalBasis ℂ (crystals n)).reindex (Fintype.equivOfCardEq h)⟩

theorem omega_mem (n : ℕ) (a : Color) : omega n a ∈ crystals n :=
  Submodule.subset_span (Set.mem_range_self a)

theorem omega_ne (n : ℕ) (a : Color) : omega n a ≠ 0 :=
  (omega_independent n).ne_zero a

theorem omega_incidence {n : ℕ} (a : Color) (v : Vertex n) :
    incidence v (omega n a) = 0 := by
  simp [omega,crystal_eq,incidence_tile]

theorem omega_number (n : ℕ) (a : Color) :
    number (Site n) (omega n a) = (filled n : ℂ) • omega n a := by
  rw [omega,map_smul,crystal_eq,tile_number,card_palette,smul_comm]

theorem crystal_kernel {n : ℕ} {ψ : Wave (Site n)} (h : ψ ∈ crystals n) (v : Vertex n) :
    incidence v ψ = 0 := by
  have t : crystals n ≤ LinearMap.ker (incidence v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (omega_incidence a v)
  exact LinearMap.mem_ker.mp (t h)

theorem crystal_number {n : ℕ} {ψ : Wave (Site n)} (h : ψ ∈ crystals n) :
    number (Site n) ψ = (filled n : ℂ) • ψ := by
  have t : crystals n ≤ Module.End.eigenspace (number (Site n)) (filled n : ℂ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (omega_number n a)
  exact Module.End.mem_eigenspace_iff.mp (t h)

theorem crystal_eigen (n : ℕ) (Δ h : ℝ) : crystals n ≤ Level (ham n Δ h) (line n Δ h) := by
  intro ψ hm
  apply Module.End.mem_eigenspace_iff.mpr
  rw [ham_expand,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    one_apply_eq_self,cost_zero Δ (crystal_kernel hm),add_zero,LinearMap.smul_apply,
    crystal_number hm,smul_smul,line]
  push_cast
  module

theorem crystal_mag {n : ℕ} {ψ : Wave (Site n)} (h : ψ ∈ crystals n) :
    magnetization n ψ = ((7 : ℂ) / 9) • ψ := by
  rw [magnetization,sum_sz,card_site,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,one_apply_eq_self,crystal_number h,← sub_smul, smul_smul]
  congr 1
  have hn : (vol n : ℂ) ≠ 0 := by exact_mod_cast (vol_pos n).ne'
  have he : (vol n : ℂ) = 9 * filled n := by exact_mod_cast vol_eq n
  field_simp
  rw [he]
  ring

end Kagome

namespace Kagome

/-! Hermiticity, the number sectors, and exact minima through close packing. -/

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
theorem symm_sum {ι : Type} {t : Finset ι} {A : ι → Op X} (h : ∀ i, (A i).IsSymmetric) :
    (∑ i ∈ t, A i).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, sum_inner,inner_sum,fun i => h i x y]

theorem number_symmetric (X : Type) [Fintype X] [DecidableEq X] : (number X).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro s _
  simp only [number_apply,RCLike.inner_apply,map_mul,map_natCast]
  ring

theorem together_symmetric (e f : X) : (together e f).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro s _
  rw [together_apply,together_apply]
  split <;> simp

theorem F_symmetric (n : ℕ) : (F n).IsSymmetric := by
  apply symm_sum
  intro v x y
  rw [Fv_eq,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

theorem W_symmetric (n : ℕ) : (W n).IsSymmetric := by
  apply symm_sum
  intro v
  exact ((together_symmetric _ _).add (together_symmetric _ _)).add (together_symmetric _ _)

theorem cost_symmetric (n : ℕ) (Δ : ℝ) : (cost n Δ).IsSymmetric :=
  ((F_symmetric n).smul (by rw [map_inv₀, map_ofNat])).add ((W_symmetric n).smul (by simp))

theorem ham_symmetric (n : ℕ) (Δ h : ℝ) : (ham n Δ h).IsSymmetric := by
  rw [ham_expand]
  have h₁ : LinearMap.IsSymmetric (1 : Op (Site n)) := fun _ _ => rfl
  exact ((h₁.smul (by simp)).add (cost_symmetric n Δ)).sub ((number_symmetric _).smul (by simp))

omit [DecidableEq X] in
theorem ray_eigen {H : Op X} {E : ℝ} {ψ : Wave X} (h : ψ ∈ Level H E) :
    rayleigh H ψ = E * ‖ψ‖ ^ 2 := by
  have he := Module.End.mem_eigenspace_iff.mp h
  rw [rayleigh,he,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem number_form (ψ : Wave X) :
    rayleigh (number X) ψ = ∑ s, (s.card : ℝ) * ‖ψ s‖ ^ 2 := by
  rw [rayleigh,PiLp.inner_apply,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  rw [RCLike.inner_apply,number_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [sq]

theorem number_nonneg (ψ : Wave X) : 0 ≤ rayleigh (number X) ψ := by
  rw [number_form]
  exact sum_nonneg fun _ _ => by positivity

theorem vacuum_ket (X : Type) [Fintype X] [DecidableEq X] : vacuum X = ket ∅ := by
  unfold vacuum ket
  congr
  exact Subsingleton.elim _ _

theorem vacuum_eigen (n : ℕ) (Δ h : ℝ) :
    vacuum (Site n) ∈ Level (ham n Δ h) (polarized n Δ h) := by
  rw [vacuum_ket]
  have ha (e : Site n) : ann e (ket ∅) = 0 := by simp [ann_ket]
  have hi (v : Vertex n) : incidence v (ket ∅) = 0 := by simp [incidence,LinearMap.sum_apply,ha]
  have hn : number (Site n) (ket ∅) = 0 := by
    simp [number,LinearMap.sum_apply,occ,ha]
  rw [Level,Module.End.mem_eigenspace_iff,ham_expand]
  simp [cost_zero Δ hi,hn]

theorem number_zero {ψ : Wave X} (h : rayleigh (number X) ψ = 0) :
    ψ ∈ Submodule.span ℂ {vacuum X} := by
  rw [number_form,sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
  refine Submodule.mem_span_singleton.mpr ⟨ψ ∅,?_⟩
  apply PiLp.ext
  intro s
  rw [vacuum_ket,PiLp.smul_apply,ket_apply,smul_eq_mul]
  by_cases he : s = ∅
  · simp [he]
  · have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hz := (mul_eq_zero.mp (h s (mem_univ _))).resolve_left hs.ne'
    simp only [sq_eq_zero_iff,norm_eq_zero] at hz
    simp [he,hz]

theorem number_one {ψ : Wave X} (h : inner ℂ (vacuum X) ψ = 0) :
    ‖ψ‖ ^ 2 ≤ rayleigh (number X) ψ := by
  rw [vacuum_ket,ket_inner] at h
  rw [number_form,EuclideanSpace.norm_sq_eq]
  apply sum_le_sum
  intro s _
  by_cases he : s = ∅
  · simp [he,h]
  · have hs : (1 : ℝ) ≤ s.card := by
      exact_mod_cast one_le_card.mpr (nonempty_iff_ne_empty.mpr he)
    exact le_mul_of_one_le_left (sq_nonneg _) hs

theorem sector_min (n : ℕ) {Δ : ℝ} (hΔ : -(1/2) < Δ) (h : ℝ) {k : ℕ} (hk : k ≤ filled n) :
    (∀ ψ : Wave (Site n), number (Site n) ψ = (k : ℂ) • ψ →
      (polarized n Δ h - (hs Δ - h) * k) * ‖ψ‖ ^ 2 ≤ rayleigh (ham n Δ h) ψ) ∧
    ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ number (Site n) ψ = (k : ℂ) • ψ ∧
      ψ ∈ Level (ham n Δ h) (polarized n Δ h - (hs Δ - h) * k) := by
  constructor
  · intro ψ hn
    have ht : ψ ∈ Level (number (Site n)) (k : ℝ) := by
      rw [Level,Module.End.mem_eigenspace_iff,Complex.ofReal_natCast]
      exact hn
    rw [ray_ham,ray_eigen ht]
    linarith [cost_nonneg hΔ ψ]
  · obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show k ≤ (palette n 0).card by rwa [card_palette])
    refine ⟨tile 0 t,tile_ne ht,?_,?_⟩
    · rw [tile_number,hc]
    · rw [Level,Module.End.mem_eigenspace_iff,ham_tile,hc]

theorem sat_iff (n : ℕ) {Δ : ℝ} (hΔ : -(1/2) < Δ) (h : ℝ) :
    Lower (ham n Δ h) (polarized n Δ h) ↔ hs Δ ≤ h := by
  constructor
  · intro hl
    obtain ⟨ψ,hψ,_,he⟩ :=
      (sector_min n hΔ h (show 1 ≤ filled n by have := filled_lb n; omega)).2
    have hb := hl ψ
    rw [ray_eigen he,Nat.cast_one,mul_one] at hb
    by_contra! hh
    exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right (by linarith)
      (sq_pos_of_pos (norm_pos_iff.mpr hψ)))
  · intro hh ψ
    rw [ray_ham]
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (number_nonneg ψ)
    linarith [cost_nonneg hΔ ψ]

theorem above_unique (n : ℕ) {Δ h : ℝ} (hΔ : -(1/2) < Δ) (hh : hs Δ < h) :
    Level (ham n Δ h) (polarized n Δ h) = Submodule.span ℂ {vacuum (Site n)} := by
  apply le_antisymm
  · intro ψ he
    have ht := ray_eigen he
    rw [ray_ham] at ht
    apply number_zero
    by_contra hn
    have hp := (number_nonneg ψ).lt_of_ne (Ne.symm hn)
    linarith [cost_nonneg hΔ ψ, mul_pos (sub_pos.mpr hh) hp]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (vacuum_eigen n Δ h)

theorem above_gap {n : ℕ} {Δ h : ℝ} (hΔ : -(1/2) < Δ) (hh : hs Δ < h)
    {ψ : Wave (Site n)} (hp : inner ℂ (vacuum (Site n)) ψ = 0) :
    (polarized n Δ h + (h - hs Δ)) * ‖ψ‖ ^ 2 ≤ rayleigh (ham n Δ h) ψ := by
  rw [ray_ham]
  linarith [cost_nonneg hΔ ψ, mul_le_mul_of_nonneg_left (number_one hp) (sub_pos.mpr hh).le]

theorem above_sharp (n : ℕ) {Δ : ℝ} (hΔ : -(1/2) < Δ) (h : ℝ) :
    ∃ ψ : Wave (Site n), ψ ≠ 0 ∧ inner ℂ (vacuum (Site n)) ψ = 0 ∧
      ψ ∈ Level (ham n Δ h) (polarized n Δ h + (h - hs Δ)) := by
  obtain ⟨ψ,hψ,hn,he⟩ :=
    (sector_min n hΔ h (show 1 ≤ filled n by have := filled_lb n; omega)).2
  rw [Nat.cast_one,one_smul] at hn
  rw [Nat.cast_one,mul_one,sub_sub_eq_add_sub] at he
  refine ⟨ψ,hψ,?_,?_⟩
  · rw [vacuum_ket,ket_inner,← hn,number_apply]
    simp
  · rwa [← add_sub_assoc]

end Kagome
