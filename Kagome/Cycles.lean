module

public import Kagome.Model
public import Mathlib.Data.Finset.NoncommProd

/-!
# Cycle expansion by elimination

A symmetric tensor is stored by multisets of labels. A direction for a
path is a difference of coordinate derivatives. Bounds on repeated
derivatives turn into ordinary integral path lengths. Elimination and
reconstruction use products of disjoint cuts in the dual graph.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Jet

/-!
Coefficients of a symmetric tensor of order k, indexed by multisets of labels.
They are derivatives at the origin (including multiplicities). Differentiation
adds a label. Multiplying by a linear form sums over the slots of a coefficient.
-/

abbrev Tensor (J : Type) := Multiset J → ℂ
abbrev Action (J : Type) := Module.End ℂ (Tensor J)

variable {I J K : Type} {P Q : Tensor J} {k : ℕ}

def Pure (k : ℕ) (P : Tensor J) : Prop := ∀ m, P m ≠ 0 → m.card = k

theorem Pure.zero (k : ℕ) : Pure k (0 : Tensor J) := by
  intro m h
  exact (h rfl).elim

theorem Pure.add (hp : Pure k P) (hq : Pure k Q) : Pure k (P+Q) := by
  intro m h
  by_contra hn
  exact h (show P m + Q m = 0 by
    rw [not_ne_iff.mp (mt (hp m) hn),not_ne_iff.mp (mt (hq m) hn),add_zero])

theorem Pure.sub (hp : Pure k P) (hq : Pure k Q) : Pure k (P-Q) := by
  intro m h
  by_contra hn
  exact h (show P m - Q m = 0 by
    rw [not_ne_iff.mp (mt (hp m) hn),not_ne_iff.mp (mt (hq m) hn),sub_zero])

theorem Pure.smul (hp : Pure k P) (a : ℂ) : Pure k (a • P) := by
  intro m h
  exact hp m (fun h' => h (by simp [h']))

def D (i : J) : Action J where
  toFun P m := P (i ::ₘ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem D_apply (i : J) (P : Tensor J) (m : Multiset J) :
    D i P m = P (i ::ₘ m) := rfl

theorem D_comm (i j : J) : Commute (D i) (D j) := by
  show D i * D j = D j * D i
  ext P m
  simp only [mul_apply_eq_comp,D_apply,Multiset.cons_swap]

def diff (i j : J) : Action J := D i - D j

theorem diff_comm (i j x y : J) : Commute (diff i j) (diff x y) :=
  ((D_comm i x).sub_right (D_comm i y)).sub_left
    ((D_comm j x).sub_right (D_comm j y))

def pull (f : I → J) : Tensor J →ₗ[ℂ] Tensor I where
  toFun P m := P (m.map f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (f : I → J) (P : Tensor J) (m : Multiset I) :
    pull f P m = P (m.map f) := rfl

theorem Pure.pull (hp : Pure k P) (f : I → J) : Pure k (Jet.pull f P) := by
  intro m h
  simpa only [Multiset.card_map] using hp (m.map f) h

theorem pull_comp (f : I → J) (g : J → K) (R : Tensor K) :
    pull f (pull g R) = pull (g ∘ f) R := by
  funext m
  simp

theorem pull_D (f : I → J) (i : I) (P : Tensor J) :
    pull f (D (f i) P) = D i (pull f P) := by
  funext m
  simp

theorem pull_diff (f : I → J) (i j : I) (P : Tensor J) :
    pull f (diff (f i) (f j) P) = diff i j (pull f P) := by
  simp only [diff,LinearMap.sub_apply,map_sub,pull_D]

theorem pull_eq (f g : I → J) (h : ∀ i, D (f i) P = D (g i) P) : pull f P = pull g P := by
  funext m
  change P (m.map f) = P (m.map g)
  suffices ∀ t, P (m.map f + t) = P (m.map g + t) by simpa using this 0
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    intro t
    simp only [Multiset.map_cons, Multiset.cons_add]
    rw [← D_apply (f i) P,h, D_apply]
    simpa only [Multiset.add_cons] using ih (g i ::ₘ t)

theorem Pure.D {i : J} (hp : Pure (k+1) P) : Pure k (Jet.D i P) := by
  intro m h
  exact Nat.succ.inj ((Multiset.card_cons i m).symm.trans (hp _ h))

theorem Pure.diff {i j : J} (hp : Pure (k+1) P) : Pure k (Jet.diff i j P) :=
  hp.D.sub hp.D

theorem Pure.D_zero {i : J} (hp : Pure 0 P) : Jet.D i P = 0 := by
  funext m
  by_contra h
  have t := hp (i ::ₘ m) h
  simp at t

def unit (J : Type) : Tensor J := fun m => if m = 0 then 1 else 0

theorem pure_unit : Pure 0 (unit J) := by
  intro m hm
  by_cases h : m = 0
  · simp [h]
  · simp [unit,h] at hm

theorem pure_zero (hp : Pure 0 P) : P = P 0 • unit J := by
  funext m
  by_cases h : m = 0
  · simp [h,unit]
  · have hz : P m = 0 := by
      by_contra hn
      exact h (Multiset.card_eq_zero.mp (hp m hn))
    simp [unit,h,hz]

variable [DecidableEq J]

def mulForm (w : J → ℂ) : Action J where
  toFun P m := (m.map fun i => w i * P (m.erase i)).sum
  map_add' P Q := by
    funext m
    simp only [Pi.add_apply, mul_add,Multiset.sum_map_add]
  map_smul' c P := by
    funext m
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_left_comm _ c,Multiset.sum_map_mul_left]

theorem mulForm_apply (w : J → ℂ) (P : Tensor J) (m : Multiset J) :
    mulForm w P m = (m.map fun i => w i * P (m.erase i)).sum := rfl

theorem mulForm_zero (w : J → ℂ) (P : Tensor J) : mulForm w P 0 = 0 := by
  simp [mulForm_apply]

theorem mulForm_witness {w : J → ℂ} {m : Multiset J} (h : mulForm w P m ≠ 0) :
    ∃ i ∈ m, w i ≠ 0 ∧ P (m.erase i) ≠ 0 := by
  by_contra! hn
  apply h
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
  by_cases hz : w i = 0
  · simp [hz]
  · simp [hn i hi hz]

theorem Pure.mulForm (hp : Pure k P) (w : J → ℂ) : Pure (k+1) (Jet.mulForm w P) := by
  intro m h
  obtain ⟨i,hi,_,hm⟩ := mulForm_witness h
  rw [← Multiset.cons_erase hi,Multiset.card_cons,hp _ hm]

theorem D_mulForm (i : J) (w : J → ℂ) (P : Tensor J) :
    D i (mulForm w P) = w i • P + mulForm w (D i P) := by
  funext m
  simp only [D_apply,mulForm_apply,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 2
  apply Multiset.map_congr rfl
  intro j hj
  by_cases h : i = j
  · subst j
    rw [Multiset.erase_cons_head,Multiset.cons_erase hj]
  · rw [Multiset.erase_cons_tail _ h]

theorem diff_mulForm (i j : J) (w : J → ℂ) (P : Tensor J) :
    diff i j (mulForm w P) = (w i - w j) • P + mulForm w (diff i j P) := by
  simp only [diff,LinearMap.sub_apply,D_mulForm,map_sub,sub_smul]
  abel

theorem pull_mulForm [DecidableEq I] (f : I → J) (w : J → ℂ) (P : Tensor J) :
    pull f (mulForm w P) = mulForm (w ∘ f) (pull f P) := by
  funext m
  simp only [pull_apply,mulForm_apply,Multiset.map_map,Function.comp_apply]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i hi
  simp [Multiset.map_erase_of_mem f m hi]

def variableAt (i : J) : Action J := mulForm fun j => if j = i then 1 else 0

theorem variableAt_apply (i : J) (P : Tensor J) (m : Multiset J) :
    variableAt i P m = (m.count i : ℂ) * P (m.erase i) := by
  rw [variableAt, mulForm_apply, Multiset.sum_map_eq_nsmul_single i]
  · simp [nsmul_eq_mul]
  · intro j hj _
    simp [hj]

def divide (i : J) : Action J where
  toFun P m := P (i ::ₘ m) / ((m.count i : ℂ) + 1)
  map_add' P Q := by funext m; simp [add_div]
  map_smul' c P := by funext m; simp [mul_div_assoc]

theorem divide_apply (i : J) (P : Tensor J) (m : Multiset J) :
    divide i P m = P (i ::ₘ m) / ((m.count i : ℂ) + 1) := rfl

theorem Pure.divide (i : J) (hp : Pure (k+1) P) : Pure k (Jet.divide i P) := by
  intro m h
  apply (hp.D (i := i)) m
  intro he
  exact h (by rw [divide_apply, ← D_apply i P,he,zero_div])

theorem variable_divide (i : J) (h : ∀ m, P m ≠ 0 → i ∈ m) : variableAt i (divide i P) = P := by
  funext m
  rw [variableAt_apply,divide_apply]
  by_cases hi : i ∈ m
  · rw [Multiset.cons_erase hi]
    have hc := Multiset.count_cons_self i (m.erase i)
    rw [Multiset.cons_erase hi] at hc
    rw [hc,Nat.cast_add,Nat.cast_one]
    apply mul_div_cancel₀
    exact_mod_cast Nat.succ_ne_zero (Multiset.count i (m.erase i))
  · rw [Multiset.count_eq_zero.mpr hi,Nat.cast_zero,zero_mul,not_ne_iff.mp (mt (h m) hi)]

end Kagome.Jet

namespace Kagome.Jet

/-! Directional degree, including the triangle inequality and exact removal of a factor. -/

variable {J : Type} {A B M : Action J} {P Q : Tensor J} {k d e : ℕ}

def Cap (A : Action J) (d : ℕ) (P : Tensor J) : Prop := (A ^ (d+1)) P = 0

def Top (A : Action J) (d : ℕ) (P : Tensor J) : Prop := Cap A d P ∧ (A ^ d) P ≠ 0

def order (A : Action J) (P : Tensor J) : ℕ :=
  if h : ∃ d, Cap A d P then Nat.find h else 0

theorem Cap.pow_zero (h : Cap A d P) (he : d < e) : (A ^ e) P = 0 := by
  unfold Cap at h
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le he
  rw [hs, Nat.add_comm,pow_add,mul_apply_eq_comp,h,map_zero]

theorem Cap.mono (h : Cap A d P) (he : d ≤ e) : Cap A e P :=
  h.pow_zero (by omega)

theorem Cap.add (hp : Cap A d P) (hq : Cap A d Q) : Cap A d (P + Q) := by
  unfold Cap at *
  rw [map_add,hp,hq,add_zero]

theorem Cap.sub (hp : Cap A d P) (hq : Cap A d Q) : Cap A d (P - Q) := by
  unfold Cap at *
  rw [map_sub,hp,hq,sub_zero]

theorem Cap.smul (hp : Cap A d P) (c : ℂ) : Cap A d (c • P) := by
  unfold Cap at *
  rw [map_smul,hp,smul_zero]

theorem Cap.neg (hp : Cap A d P) : Cap (-A) d P := by
  unfold Cap at *
  rw [← neg_one_mul A, (Commute.neg_one_left A).mul_pow,mul_apply_eq_comp,hp,map_zero]

theorem Cap.combine (ha : Cap A d P) (hb : Cap B e P) (h : Commute A B) :
    Cap (A + B) (d+e) P := by
  unfold Cap
  rw [h.add_pow,LinearMap.sum_apply]
  apply sum_eq_zero
  intro m _
  rw [← (Nat.cast_commute _ _).eq,mul_apply_eq_comp]
  suffices (A ^ m * B ^ (d + e + 1 - m)) P = 0 by rw [this,map_zero]
  by_cases hm : d < m
  · rw [((h.pow_left m).pow_right _).eq,mul_apply_eq_comp,ha.pow_zero hm,map_zero]
  · rw [mul_apply_eq_comp,hb.pow_zero (by omega),map_zero]

theorem Cap.order_le (h : Cap A d P) : order A P ≤ d := by
  have ex : ∃ t, Cap A t P := ⟨d,h⟩
  rw [order,dite_eq_left ex]
  exact Nat.find_min' ex h

theorem Cap.exact (h : Cap A d P) : Cap A (order A P) P := by
  have ex : ∃ t, Cap A t P := ⟨d,h⟩
  rw [order,dite_eq_left ex]
  exact Nat.find_spec ex

theorem Cap.top (h : Cap A d P) (hne : P ≠ 0) : Top A (order A P) P := by
  refine ⟨h.exact,?_⟩
  generalize he : order A P = m
  cases m with
  | zero => simpa using hne
  | succ m =>
    intro hm
    have ht := Cap.order_le (show Cap A m P from hm)
    omega

theorem Top.le (h : Top A d P) (he : Cap A e P) : d ≤ e := by
  by_contra! ht
  exact h.2 (he.pow_zero ht)

theorem Top.eq (h : Top A d P) : order A P = d := by
  exact le_antisymm h.1.order_le (h.le h.1.exact)

theorem Pure.cap_D (hp : Pure k P) (i : J) : Cap (Jet.D i) k P := by
  induction k generalizing P with
  | zero => simpa [Cap] using hp.D_zero (i := i)
  | succ k ih =>
    unfold Cap
    rw [pow_succ,mul_apply_eq_comp]
    exact ih hp.D

theorem Pure.cap_diff (hp : Pure k P) (i j : J) : Cap (Jet.diff i j) k P := by
  induction k generalizing P with
  | zero => simp [Cap,Jet.diff,hp.D_zero (i := i),hp.D_zero (i := j)]
  | succ k ih =>
    unfold Cap
    rw [pow_succ,mul_apply_eq_comp]
    exact ih hp.diff

theorem pull_power {I : Type} (f : I → J) (A : Action J) (B : Action I)
    (h : ∀ R, pull f (A R) = B (pull f R)) (d : ℕ) (P : Tensor J) :
    pull f ((A ^ d) P) = (B ^ d) (pull f P) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ',pow_succ' B,mul_apply_eq_comp,mul_apply_eq_comp,h,ih]

theorem Cap.pull {I : Type} {B : Action I} (h : Cap A d P) (f : I → J)
    (hh : ∀ R, Jet.pull f (A R) = B (Jet.pull f R)) : Cap B d (Jet.pull f P) := by
  unfold Cap at *
  rw [← pull_power f _ _ hh,h,map_zero]

theorem Cap.pull_diff {I : Type} (f : I → J) {i j : I}
    (h : Cap (diff (f i) (f j)) d P) : Cap (diff i j) d (Jet.pull f P) :=
  h.pull f (Jet.pull_diff f i j)

def Gap (P : Tensor J) (i j : J) : ℕ := order (diff i j) P

theorem Pure.gap_bound (h : Pure k P) (i j : J) : Cap (Jet.diff i j) (Gap P i j) P :=
  (h.cap_diff i j).exact

theorem cap_zero_iff {i j : J} : Cap (diff i j) 0 P ↔ D i P = D j P := by
  simp [Cap,diff,sub_eq_zero]

theorem gap_eq_zero (h : Pure k P) {i j : J} : Gap P i j = 0 ↔ D i P = D j P := by
  constructor
  · intro t
    exact cap_zero_iff.mp (t ▸ h.gap_bound i j)
  · intro t
    exact Nat.eq_zero_of_le_zero (Cap.order_le (cap_zero_iff.mpr t))

theorem gap_self (h : Pure k P) (i : J) : Gap P i i = 0 :=
  (gap_eq_zero h).mpr rfl

theorem gap_symm (h : Pure k P) (i j : J) : Gap P i j = Gap P j i := by
  have aux (x y : J) : Gap P x y ≤ Gap P y x := by
    have t := (h.gap_bound y x).neg
    rw [show -diff y x = diff x y by unfold diff; abel] at t
    exact t.order_le
  exact le_antisymm (aux i j) (aux j i)

theorem gap_triangle (h : Pure k P) (i j l : J) :
    Gap P i l ≤ Gap P i j + Gap P j l := by
  have t := (h.gap_bound i j).combine (h.gap_bound j l) (diff_comm _ _ _ _)
  rw [show diff i j + diff j l = diff i l by unfold diff; abel] at t
  exact t.order_le

variable {c : ℂ}

def Leibniz (A M : Action J) (c : ℂ) : Prop := ∀ P, A (M P) = c • P + M (A P)

theorem Leibniz.pow (h : Leibniz A M c) (P : Tensor J) (d : ℕ) :
    (A ^ (d+1)) (M P) = ((d+1 : ℕ) : ℂ) • c • (A ^ d) P + M ((A ^ (d+1)) P) := by
  induction d with
  | zero => simp [h P]
  | succ d ih =>
    rw [pow_succ' A (d+1),mul_apply_eq_comp,mul_apply_eq_comp,ih,map_add,map_smul,map_smul,h]
    rw [← mul_apply_eq_comp,← pow_succ',Nat.cast_succ (d+1),add_smul,one_smul,add_assoc]

theorem Cap.mul_step (h : Cap A d P) (hl : Leibniz A M c) : Cap A (d+1) (M P) := by
  unfold Cap at *
  rw [hl.pow, pow_succ' A (d+1),mul_apply_eq_comp,h,map_zero,map_zero,smul_zero,smul_zero,add_zero]

theorem Cap.mul_flat (h : Cap A d P) (hl : Leibniz A M 0) : Cap A d (M P) := by
  unfold Cap at *
  rw [hl.pow,h,map_zero,zero_smul,smul_zero,add_zero]

theorem Top.mul_step (h : Top A d P) (hl : Leibniz A M c) (hc : c ≠ 0) :
    Top A (d+1) (M P) := by
  refine ⟨h.1.mul_step hl,?_⟩
  have hh : (A ^ (d+1)) P = 0 := h.1
  rw [hl.pow,hh,map_zero,add_zero]
  exact smul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) (smul_ne_zero hc h.2)

theorem Leibniz.flat (hl : Leibniz A M 0) (d : ℕ) (P : Tensor J) :
    (A ^ d) (M P) = M ((A ^ d) P) := by
  cases d with
  | zero => simp
  | succ d => rw [hl.pow,zero_smul,smul_zero,zero_add]

theorem Top.mul_flat (h : Top A d P) (hl : Leibniz A M 0) (hinj : Function.Injective M) :
    Top A d (M P) := by
  refine ⟨h.1.mul_flat hl,?_⟩
  rw [hl.flat]
  exact fun hz => h.2 (hinj (hz.trans (map_zero M).symm))

variable [DecidableEq J]

theorem variableAt_inj (i : J) : Function.Injective (variableAt i) := by
  intro P Q h
  funext m
  have ht := congrFun h (i ::ₘ m)
  rw [variableAt_apply,variableAt_apply,Multiset.count_cons_self,Multiset.erase_cons_head] at ht
  exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (m.count i)) ht

theorem gap_mul (hp : Pure k P) (hne : P ≠ 0) (i x y : J) :
    Gap (variableAt i P) x y = Gap P x y + if (x = i ↔ y = i) then 0 else 1 := by
  have ht := (hp.cap_diff x y).top hne
  let w : J → ℂ := fun j => if j = i then 1 else 0
  have hl : Leibniz (diff x y) (variableAt i) (w x - w y) := diff_mulForm x y w
  split
  next he =>
    rw [show w x - w y = 0 by simp only [w,he,sub_self]] at hl
    exact (ht.mul_flat hl (variableAt_inj i)).eq
  next he =>
    have hc : w x - w y ≠ 0 := by
      unfold w
      split <;> split <;> norm_num
      all_goals tauto
    exact (ht.mul_step hl hc).eq

end Kagome.Jet

namespace Kagome.Jet

/-!
Rooted paths carry edge numbers increasing away from the root. Two paths
may share an initial segment. A path to a new point takes an initial segment
of the path that maximizes depth minus distance to the point.
-/

abbrev Path := Finset ℕ

def Hops (s t : Path) := (s \ t).card + (t \ s).card

def Fork (s t : Path) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ∈ s → j ∈ s → i ≤ j → j ∈ t → i ∈ t

def Initial (u s : Path) : Prop := u ⊆ s ∧ Fork s u

variable {s t u v : Path}

theorem hops_comm (s t : Path) : Hops s t = Hops t s := Nat.add_comm _ _

@[simp] theorem hops_self (s : Path) : Hops s s = 0 := by simp [Hops]

theorem hops_eq_zero : Hops s t = 0 ↔ s = t := by
  constructor
  · intro h
    simp [Hops,sdiff_eq_empty_iff_subset] at h
    exact Subset.antisymm h.1 h.2
  · rintro rfl
    exact hops_self _

theorem hops_card (s t : Path) :
    Hops s t + 2 * (s ∩ t).card = s.card + t.card := by
  have h := card_sdiff_add_card_inter s t
  have g := card_sdiff_add_card_inter t s
  rw [inter_comm] at g
  unfold Hops
  omega

theorem hops_le {d : ℕ} (h : s ⊆ t) (hd : t.card ≤ s.card + d) : Hops s t ≤ d := by
  have r := hops_card s t
  rw [inter_eq_left.mpr h] at r
  omega

theorem Initial.refl (s : Path) : Initial s s :=
  ⟨Subset.rfl,fun _ _ h _ _ _ => h⟩

theorem Initial.empty (s : Path) : Initial ∅ s :=
  ⟨empty_subset _,fun _ _ _ _ _ h => (notMem_empty _ h).elim⟩

theorem Initial.exists (s : Path) {k : ℕ} (h : k ≤ s.card) :
    ∃ u, Initial u s ∧ u.card = k := by
  induction s using Finset.induction_on_max with
  | empty =>
    simp at h
    exact ⟨∅, Initial.refl _, h.symm⟩
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    by_cases he : k = (insert a s).card
    · exact ⟨_,Initial.refl _,he.symm⟩
    rw [card_insert_of_notMem hn] at h he
    obtain ⟨u,⟨hu,hr⟩,hc⟩ := ih (by omega)
    refine ⟨u,⟨hu.trans (subset_insert _ _),?_⟩,hc⟩
    intro i j hi _ hij hj
    rcases mem_insert.mp hi with rfl|hi
    · exact (not_lt.mpr hij (ha j (hu hj))).elim
    · exact hr hi (hu hj) hij hj

theorem Initial.comparable (h : Initial u s) (g : Initial v s) : u ⊆ v ∨ v ⊆ u := by
  by_cases hx : u ⊆ v
  · exact Or.inl hx
  obtain ⟨i,hi,hiv⟩ := not_subset.mp hx
  right
  intro j hj
  rcases le_total j i with hji|hij
  · exact h.2 (g.1 hj) (h.1 hi) hji hi
  · exact (hiv (g.2 (h.1 hi) (g.1 hj) hij hj)).elim

theorem Initial.mono (h : Initial u s) (g : Initial v s) (hc : u.card ≤ v.card) :
    u ⊆ v := by
  rcases h.comparable g with r|r
  · exact r
  · exact (eq_of_subset_of_card_le r hc).symm.subset

theorem Initial.fork (h : Initial u s) (g : Initial v t) (w : Fork s t) : Fork u v := by
  intro i j hi hj hij hjv
  exact g.2 (w (h.1 hi) (h.1 hj) hij (g.1 hjv)) (g.1 hjv) hij hjv

theorem initial_inter (w : Fork s t) : Initial (s ∩ t) s := by
  refine ⟨inter_subset_left,?_⟩
  intro i j hi hj hij hj'
  exact mem_inter.mpr ⟨hi,w hi hj hij (mem_inter.mp hj').2⟩

theorem Initial.change (h : Initial u s) (g : u ⊆ t) (w : Fork t s) : Initial u t :=
  ⟨g,(Initial.refl t).fork h w⟩

theorem trim_hops {d a b : ℕ} (hu : Initial u s) (hv : Initial v t)
    (w : Fork s t) (w' : Fork t s) (h : Hops s t ≤ a + d + b)
    (hs : u.card = s.card - a) (ht : v.card = t.card - b)
    (hl : u.card ≤ v.card + d) (hr : v.card ≤ u.card + d) :
    Hops u v ≤ d := by
  by_cases he : u ⊆ v
  · exact hops_le he hr
  by_cases hf : v ⊆ u
  · rw [hops_comm]
    exact hops_le hf hl
  have hne : ¬ u ⊆ t := fun g =>
    ((hu.change g w').comparable hv).elim he hf
  have hnf : ¬ v ⊆ s := fun g =>
    ((hv.change g w).comparable hu).elim hf he
  have h₁ : (s ∩ t).card < u.card := lt_of_not_ge fun hh =>
    hne ((hu.mono (initial_inter w) hh).trans inter_subset_right)
  have h₂ : (t ∩ s).card < v.card := lt_of_not_ge fun hh =>
    hnf ((hv.mono (initial_inter w') hh).trans inter_subset_right)
  have ha := (initial_inter w).mono hu h₁.le
  have hb := (initial_inter w').mono hv h₂.le
  rw [inter_comm t s] at hb h₂
  have hc := card_le_card (subset_inter ha hb)
  have hd := hops_card u v
  have heq := hops_card s t
  omega

theorem Initial.omits_last (hu : Initial u s) {i : ℕ} (hi : i ∈ s)
    (hm : ∀ j ∈ s, j ≤ i) (hc : u.card < s.card) : i ∉ u := by
  intro h
  exact (not_le.mpr hc) (card_le_card (show s ⊆ u from
    fun _ hj => hu.2 hj hi (hm _ hj) h))

structure Metric (J : Type) where
  dist : J → J → ℕ
  self : ∀ i, dist i i = 0
  symm : ∀ i j, dist i j = dist j i
  triangle : ∀ i j k, dist i k ≤ dist i j + dist j k

def Branches {J : Type} (p : J → Path) : Prop := ∀ x y, Fork (p x) (p y)

def Short {J : Type} (d : Metric J) (p : J → Path) : Prop :=
  ∀ x y, Hops (p x) (p y) ≤ d.dist x y

variable {I J : Type} [Fintype I] [Nonempty I]

def Center (d : Metric J) (f : I → J) (p : I → Path) (x : J) (i : I) (u : Path) : Prop :=
  Initial u (p i) ∧ u.card = (p i).card - d.dist x (f i) ∧
  ∀ j, (p j).card - d.dist x (f j) ≤ u.card

theorem center_exists (d : Metric J) (f : I → J) (p : I → Path) (x : J) :
    ∃ i u, Center d f p x i u := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (p i).card - d.dist x (f i)) univ_nonempty
  obtain ⟨u,hu,hc⟩ := Initial.exists (p i) (Nat.sub_le _ (d.dist x (f i)))
  exact ⟨i,u,hu,hc,fun j => (hi j (mem_univ _)).trans hc.ge⟩

theorem extend_paths (d : Metric J) (f : I → J) (p : I → Path)
    (hp : Branches p) (hd : ∀ x y, Hops (p x) (p y) ≤ d.dist (f x) (f y)) :
    ∃ q, Branches q ∧ Short d q ∧ (∀ i, q (f i) = p i) ∧
      (∀ x, ∃ i, Initial (q x) (p i) ∧ (q x).card = (p i).card - d.dist x (f i)) := by
  choose a q h using center_exists d f p
  have hb : Branches q := fun x y =>
    (h x).1.fork (h y).1 (hp _ _)
  have hl (x y) : (q x).card ≤ (q y).card + d.dist x y := by
    have hc := (h x).2.1
    have ha := (h y).2.2 (a x)
    have ht := d.triangle y x (f (a x))
    rw [d.symm y x] at ht
    omega
  refine ⟨q,hb,?_,?_,fun x => ⟨a x,(h x).1,(h x).2.1⟩⟩
  · intro x y
    refine trim_hops (h x).1 (h y).1 (hp _ _) (hp _ _) ?_ (h x).2.1 (h y).2.1
      (hl x y) (by rw [d.symm]; exact hl y x)
    apply (hd _ _).trans
    have g := d.triangle (f (a x)) x y
    rw [d.symm (f (a x)) x] at g
    exact (d.triangle _ y _).trans (Nat.add_le_add_right g _)
  · intro i
    apply hops_eq_zero.mp
    have ht : Initial (p i) (p i) := Initial.refl _
    have hh := (h (f i)).2.2 i
    rw [d.self,Nat.sub_zero] at hh
    have hh' : (q (f i)).card ≤ (p i).card := by
      have h₁ := hops_card (p (a (f i))) (p i)
      have h₂ := card_le_card (inter_subset_right (s₁ := p (a (f i))) (s₂ := p i))
      have h₃ := hd (a (f i)) i
      rw [d.symm] at h₃
      have h₄ := (h (f i)).2.1
      omega
    apply Nat.eq_zero_of_le_zero
    refine trim_hops (h (f i)).1 ht (hp _ _) (hp _ _) ?_ (h (f i)).2.1
      (Nat.sub_zero _).symm hh' hh
    rw [d.symm, Nat.add_zero]
    exact hd _ _

end Kagome.Jet

namespace Kagome.Jet

/-! Products of nested or disjoint linear forms indexed by rooted tree edges. -/

variable {I J : Type}

def bit (p : J → Path) (b : ℕ) (i : J) : ℂ := if b ∈ p i then 1 else 0

theorem bit_ne {p : J → Path} {b : ℕ} {i : J} : bit p b i ≠ 0 ↔ b ∈ p i := by
  by_cases h : b ∈ p i <;> simp [bit,h]

def lengthOn (p : J → Path) (r : Path) (i j : J) : ℕ :=
  ∑ b ∈ r, if (b ∈ p i ↔ b ∈ p j) then 0 else 1

theorem lengthOn_eq {p : J → Path} {r : Path} (h : ∀ i, p i ⊆ r) (i j : J) :
    lengthOn p r i j = Hops (p i) (p j) := by
  have a : (r.filter fun b => b ∈ p i \ p j) = p i \ p j :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (sdiff_subset.trans (h i)))
  have b : (r.filter fun b => b ∈ p j \ p i) = p j \ p i :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (sdiff_subset.trans (h j)))
  unfold Hops lengthOn
  rw [← a,← b,card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ p i <;> by_cases hy : x ∈ p j <;> simp [hx,hy]

variable [DecidableEq J]

inductive Product (p : J → Path) : Path → Tensor J → Prop where
  | nil : Product p ∅ (unit J)
  | step {b : ℕ} {r : Path} {P : Tensor J} (hb : b ∉ r) (hp : Product p r P) :
      Product p (insert b r) (mulForm (bit p b) P)

variable {p q : J → Path} {r : Path} {P : Tensor J}

theorem Product.pure (h : Product p r P) : Pure r.card P := by
  induction h with
  | nil => exact pure_unit
  | step hn _ ih =>
    rw [card_insert_of_notMem hn]
    exact ih.mulForm _

theorem Product.D_zero (h : Product p r P) {o : J} (ho : p o = ∅) : D o P = 0 := by
  induction h with
  | nil => exact pure_unit.D_zero
  | step _ _ ih => simp [D_mulForm,bit,ho,ih]

theorem Product.cap (h : Product p r P) (i j : J) :
    Cap (diff i j) (lengthOn p r i j) P := by
  induction h with
  | nil => simpa [lengthOn] using pure_unit.cap_diff i j
  | @step b r P hn _ ih =>
    have h₁ : lengthOn p (insert b r) i j =
        (if (b ∈ p i ↔ b ∈ p j) then 0 else 1) + lengthOn p r i j :=
      sum_insert hn
    rw [h₁]
    split
    next he =>
      rw [zero_add]
      have g : bit p b i - bit p b j = 0 := by simp only [bit,he,sub_self]
      exact ih.mul_flat (g ▸ (show Leibniz (diff i j) (mulForm (bit p b))
        (bit p b i - bit p b j) from diff_mulForm _ _ _))
    · rw [Nat.add_comm]
      exact ih.mul_step (diff_mulForm i j (bit p b))

theorem Product.covers (h : Product p r P) {m : Multiset J} (hm : P m ≠ 0) :
    ∀ b ∈ r, ∃ i ∈ m, b ∈ p i := by
  induction h generalizing m with
  | nil => simp
  | @step b r P hn _ ih =>
    obtain ⟨x,hx,hw,ht⟩ := mulForm_witness hm
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨x,hx,bit_ne.mp hw⟩
    · obtain ⟨i,hi,he⟩ := ih ht a ha
      exact ⟨i,Multiset.erase_subset _ _ hi,he⟩

theorem Product.transfer [DecidableEq I] (h : Product p r P) {f : J → I} {t : I → Path}
    (eq : ∀ x, t (f x) = p x) : ∃ Q, Product t r Q ∧ pull f Q = P := by
  induction h with
  | nil =>
    refine ⟨_,Product.nil,?_⟩
    funext m
    simp [unit]
  | @step b r P hn _ ih =>
    obtain ⟨Q,hq,hp⟩ := ih
    have hw : bit t b ∘ f = bit p b := by funext x; simp [bit,eq]
    refine ⟨_,Product.step hn hq,?_⟩
    rw [pull_mulForm,hw,hp]

theorem Product.pull [DecidableEq I] (h : Product p r P) (f : I → J) :
    Product (p ∘ f) r (Jet.pull f P) := by
  induction h with
  | nil =>
    have hv : Jet.pull f (unit J) = unit I := by funext m; simp [unit]
    rw [hv]
    exact Product.nil
  | step hn _ ih =>
    rw [pull_mulForm]
    exact Product.step hn ih

theorem Product.congr (h : Product p r P)
    (he : ∀ b ∈ r, ∀ x, b ∈ q x ↔ b ∈ p x) : Product q r P := by
  induction h with
  | nil => exact Product.nil
  | @step b r P hn _ ih =>
    have ht : bit p b = bit q b := by
      funext x
      simp only [bit,he b (mem_insert_self _ _) x]
    rw [ht]
    exact Product.step hn (ih fun a ha => he a (mem_insert_of_mem ha))

structure Tree (o : J) (d : Metric J) (k : ℕ) (P : Tensor J) where
  path : J → Path
  edges : Path
  root : path o = ∅
  size : edges.card = k
  subset : ∀ i, path i ⊆ edges
  branches : Branches path
  short : Short d path
  prod : Product path edges P

variable {o : J} {d : Metric J} {k : ℕ}

structure Allowed (o : J) (d : Metric J) (k : ℕ) (P : Tensor J) : Prop where
  pure : Pure k P
  root : D o P = 0
  bound : ∀ i j, Cap (diff i j) (d.dist i j) P

theorem Tree.allowed (h : Tree o d k P) : Allowed o d k P := by
  refine ⟨h.size ▸ h.prod.pure, h.prod.D_zero h.root,?_⟩
  intro i j
  apply (h.prod.cap i j).mono
  rw [lengthOn_eq h.subset]
  exact h.short i j

def treeSpan (o : J) (d : Metric J) (k : ℕ) : Submodule ℂ (Tensor J) :=
  Submodule.span ℂ {P | Nonempty (Tree o d k P)}

theorem Tree.mem (h : Tree o d k P) : P ∈ treeSpan o d k :=
  Submodule.subset_span (show P ∈ {P | Nonempty (Tree o d k P)} from ⟨h⟩)

omit [DecidableEq J] in
theorem Allowed.zero : Allowed o d k 0 :=
  ⟨Pure.zero _,map_zero _,fun _ _ => map_zero _⟩

omit [DecidableEq J] in
theorem Allowed.sub {Q : Tensor J} (h : Allowed o d k P) (g : Allowed o d k Q) :
    Allowed o d k (P-Q) :=
  ⟨h.pure.sub g.pure, by rw [map_sub,h.root,g.root,sub_zero],
    fun i j => (h.bound i j).sub (g.bound i j)⟩

omit [DecidableEq J] in
theorem Allowed.add {Q : Tensor J} (h : Allowed o d k P) (g : Allowed o d k Q) :
    Allowed o d k (P+Q) :=
  ⟨h.pure.add g.pure, by rw [map_add,h.root,g.root,add_zero],
    fun i j => (h.bound i j).add (g.bound i j)⟩

omit [DecidableEq J] in
theorem Allowed.smul (a : ℂ) (h : Allowed o d k P) : Allowed o d k (a • P) :=
  ⟨h.pure.smul a, by rw [map_smul,h.root,smul_zero],fun i j => (h.bound i j).smul a⟩

theorem span_allowed (h : P ∈ treeSpan o d k) : Allowed o d k P := by
  induction h using Submodule.span_induction with
  | mem P h => exact (Classical.choice h).allowed
  | zero => exact Allowed.zero
  | add P Q _ _ hp hq => exact hp.add hq
  | smul a P _ hp => exact hp.smul a

end Kagome.Jet

namespace Kagome.Jet

/-! Collapse points at distance zero by replacing them with their common distance profile. -/

variable {I J : Type}

def Metric.induce (d : Metric J) (f : I → J) : Metric I where
  dist i j := d.dist (f i) (f j)
  self _ := d.self _
  symm _ _ := d.symm _ _
  triangle _ _ _ := d.triangle _ _ _

def Metric.separated (d : Metric J) : Prop := ∀ i j, d.dist i j = 0 → i = j

def degreeMetric {P : Tensor J} {k : ℕ} (hp : Pure k P) : Metric J where
  dist := Gap P
  self := gap_self hp
  symm := gap_symm hp
  triangle := gap_triangle hp

variable {d : Metric J} {c : Metric I} {o : J} {u : I} {k : ℕ} {P : Tensor J}

theorem Allowed.pull (h : Allowed o d k P) (f : I → J) (h₀ : d.dist (f u) o = 0) :
    Allowed u (d.induce f) k (Jet.pull f P) := by
  refine ⟨h.pure.pull f,?_,fun i j => Cap.pull_diff f (h.bound (f i) (f j))⟩
  have ht := h.bound (f u) o
  rw [h₀,cap_zero_iff] at ht
  rw [← pull_D,ht,h.root,map_zero]

variable [DecidableEq I] [DecidableEq J]

theorem span_pull (h : P ∈ treeSpan o d k) (f : I → J) (hf : f u = o)
    (hl : ∀ x y, d.dist (f x) (f y) ≤ c.dist x y) :
    pull f P ∈ treeSpan u c k := by
  induction h using Submodule.span_induction with
  | mem P h =>
    obtain ⟨t⟩ := h
    exact Tree.mem {
      path := t.path ∘ f
      edges := t.edges
      root := by simp [hf,t.root]
      size := t.size
      subset := fun x => t.subset _
      branches := fun _ _ => t.branches _ _
      short := fun i j => (t.short _ _).trans (hl i j)
      prod := t.prod.pull f }
  | zero => simp
  | add P Q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul a P _ hp => rw [map_smul]; exact Submodule.smul_mem _ a hp

def Complete (k : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {o : J} {d : Metric J} {P : Tensor J},
    Allowed o d k P → P ∈ treeSpan o d k

def SepComplete (k : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {o : J} {d : Metric J} {P : Tensor J},
    d.separated → Allowed o d k P → P ∈ treeSpan o d k

theorem sep_complete (h : SepComplete k) : Complete k := by
  intro J _ _ o d P hp
  let I := Set.range d.dist
  let g : J → I := fun x => ⟨d.dist x,x,rfl⟩
  let f : I → J := fun x => x.property.choose
  have hf (x : I) : d.dist (f x) = x.val := x.property.choose_spec
  have hfg (i : J) : d.dist (f (g i)) = d.dist i := hf (g i)
  have hz (i : J) : d.dist (f (g i)) i = 0 := by rw [hfg,d.self]
  have hsep : (d.induce f).separated := by
    intro x y he
    change d.dist (f x) (f y) = 0 at he
    apply Subtype.ext
    rw [← hf,← hf]
    funext i
    have a := d.triangle (f x) (f y) i
    have b := d.triangle (f y) (f x) i
    rw [d.symm (f y) (f x)] at b
    omega
  let _ : Fintype I := Fintype.ofFinite I
  have hq := h hsep (hp.pull (u := g o) f (hz o))
  have hl (x y) : (d.induce f).dist (g x) (g y) ≤ d.dist x y := by
    change d.dist (f (g x)) (f (g y)) ≤ _
    rw [hfg,d.symm,hfg,d.symm]
  have ht := span_pull (u := o) (c := d) hq g rfl hl
  have hd (x : J) : D ((f ∘ g) x) P = D (id x) P := by
    have a := hp.bound (f (g x)) x
    rw [hz,cap_zero_iff] at a
    exact a
  rw [pull_comp,pull_eq _ _ hd,show pull id P = P by funext m; simp] at ht
  exact ht

end Kagome.Jet

namespace Kagome.Jet

/-! Attaching one new terminal edge, unique to its prescribed label. -/

variable {J : Type} [DecidableEq J] {o : J} {k : ℕ} {P : Tensor J} {d c : Metric J}
  {S : Finset J} {r : Path} {p : J → Path} {b : ℕ}

def Leaf (p : J → Path) (a : J) : Prop :=
  ∃ b ∈ p a, (∀ j ∈ p a, j ≤ b) ∧ ∀ x, b ∈ p x → x = a

def Marked (o : J) (d : Metric J) (k : ℕ) (S : Finset J) (P : Tensor J) : Prop :=
  ∃ t : Tree o d k P, ∀ i ∈ S, Leaf t.path i

def markedSpan (o : J) (d : Metric J) (k : ℕ) (S : Finset J) :=
  Submodule.span ℂ {P | Marked o d k S P}

def sprout (a : J) (b : ℕ) (p : J → Path) (x : J) : Path :=
  if x = a then insert b (p x) else p x

theorem sprout_mem {a x : J} {i : ℕ} :
    i ∈ sprout a b p x ↔ (x = a ∧ i = b) ∨ i ∈ p x := by
  by_cases h : x = a <;> simp [sprout,h]

theorem sprout_old {a x : J} {i : ℕ} (h : i ≠ b) :
    i ∈ sprout a b p x ↔ i ∈ p x := by simp [sprout_mem,h]

theorem sprout_subset (h : ∀ x, p x ⊆ r) (a : J) (b : ℕ) (x : J) :
    sprout a b p x ⊆ insert b r := by
  intro i hi
  rcases sprout_mem.mp hi with ⟨_,rfl⟩|g
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (h x g)

theorem sprout_branches (hp : Branches p) (a : J)
    (hb : ∀ x, ∀ i ∈ p x, i < b) : Branches (sprout a b p) := by
  intro x y i j hi hj hij hjy
  by_cases h : j = b
  · subst j
    have eq (z : J) (hz : b ∈ sprout a b p z) : z = a :=
      ((sprout_mem.mp hz).resolve_right (fun g => lt_irrefl b (hb z b g))).1
    rw [← (eq x hj).trans (eq y hjy).symm]
    exact hi
  have hj' := (sprout_old h).mp hj
  have hi' := ne_of_lt (hij.trans_lt (hb x _ hj'))
  exact (sprout_old hi').mpr
    (hp x y ((sprout_old hi').mp hi) hj' hij ((sprout_old h).mp hjy))

theorem sprout_hops (h : ∀ x, p x ⊆ r) (a : J) (hb : b ∉ r) (x y : J) :
    Hops (sprout a b p x) (sprout a b p y) =
    Hops (p x) (p y) + if (x = a ↔ y = a) then 0 else 1 := by
  rw [← lengthOn_eq (sprout_subset h a b),← lengthOn_eq h]
  have q (z : J) : b ∈ sprout a b p z ↔ z = a := by
    have ht : b ∉ p z := fun g => hb (h z g)
    simp [sprout_mem,ht]
  unfold lengthOn
  rw [sum_insert hb,add_comm]
  simp only [q]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≠ b := fun e => hb (e ▸ hi)
  simp only [sprout_old hn]

theorem sprout_marked (h : Marked o c k S P) {a : J} (ha : a ≠ o) (hs : a ∉ S)
    (hd : ∀ x y, c.dist x y + (if (x = a ↔ y = a) then 0 else 1) ≤ d.dist x y) :
    Marked o d (k+1) (insert a S) (variableAt a P) := by
  obtain ⟨t,ht⟩ := h
  let b := t.edges.sup id + 1
  have hx (i : ℕ) (hi : i ∈ t.edges) : i < b :=
    Nat.lt_succ_of_le (le_sup (f := id) hi)
  have hb : b ∉ t.edges := fun h => lt_irrefl _ (hx b h)
  have hf (x : J) (i : ℕ) (hi : i ∈ t.path x) := hx i (t.subset x hi)
  let q := sprout a b t.path
  have he (i : ℕ) (hi : i ∈ t.edges) (x : J) : i ∈ q x ↔ i ∈ t.path x :=
    sprout_old (hx i hi).ne
  have hw : bit q b = fun j => if j = a then 1 else 0 := by
    funext x
    have hn : b ∉ t.path x := fun g => hb (t.subset _ g)
    simp [q,bit,sprout_mem,hn]
  have hk : Product q (insert b t.edges) (variableAt a P) := by
    unfold variableAt
    rw [← hw]
    exact Product.step hb (t.prod.congr he)
  have hl : Short d q := by
    intro x y
    rw [sprout_hops t.subset a hb]
    exact (Nat.add_le_add_right (t.short x y) _).trans (hd x y)
  refine ⟨{ path := q
            edges := insert b t.edges
            root := by simp [q,sprout,ha.symm,t.root]
            size := by rw [card_insert_of_notMem hb,t.size]
            subset := sprout_subset t.subset a b
            branches := sprout_branches t.branches a hf
            short := hl
            prod := hk },?_⟩
  change ∀ i ∈ insert a S, Leaf q i
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · refine ⟨b,sprout_mem.mpr (Or.inl ⟨rfl,rfl⟩),?_,?_⟩
    · intro j hj
      rcases sprout_mem.mp hj with ⟨_,rfl⟩|hj
      · exact le_rfl
      · exact (hf _ _ hj).le
    · intro x hh
      exact ((sprout_mem.mp hh).resolve_right (fun g => lt_irrefl _ (hf _ _ g))).1
  · obtain ⟨z,hz,hmax,hu⟩ := ht i hi
    have hn : i ≠ a := by rintro rfl; contradiction
    have hiq : q i = t.path i := ite_eq_right hn
    refine ⟨z,(he z (t.subset _ hz) i).mpr hz,?_,fun x h => hu x ((he z (t.subset _ hz) x).mp h)⟩
    rwa [hiq]

end Kagome.Jet

namespace Kagome.Jet

/-! Peel off prescribed single-coordinate factors before reducing the tensor order. -/

variable {J : Type} [DecidableEq J] {o : J} {k : ℕ} {P : Tensor J} {d c : Metric J}
  {S : Finset J}

def Essential (S : Finset J) (P : Tensor J) : Prop :=
  ∀ m, P m ≠ 0 → ∀ i ∈ S, i ∈ m

theorem Essential.no_root (h : Essential S P) (hne : P ≠ 0) (hr : D o P = 0) :
    o ∉ S := by
  intro hm
  apply hne
  funext m
  by_contra hn
  have ht := h m hn o hm
  change P m ≠ 0 at hn
  exact hn (by rw [← Multiset.cons_erase ht, ← D_apply o P,hr]; rfl)

theorem divide_ne {i : J} (h : Essential (insert i S) P) (hne : P ≠ 0) : divide i P ≠ 0 := by
  have ht : variableAt i (divide i P) = P :=
    variable_divide i (fun m hm => h m hm _ (mem_insert_self _ _))
  exact fun he => hne (by rw [← ht,he,map_zero])

theorem Essential.tail {i : J} (h : Essential (insert i S) P) (hi : i ∉ S) :
    Essential S (divide i P) := by
  intro m hm j hj
  have hp : P (i ::ₘ m) ≠ 0 := fun he => hm (by rw [divide_apply,he,zero_div])
  exact (Multiset.mem_cons.mp (h _ hp j (mem_insert_of_mem hj))).resolve_left
    (fun he => hi (he ▸ hj))

theorem divide_root {i : J} (hr : D o P = 0) : D o (divide i P) = 0 := by
  funext m
  rw [D_apply,divide_apply,Multiset.cons_swap,← D_apply o P,hr]
  simp

theorem mark_empty (h : P ∈ treeSpan o d k) : P ∈ markedSpan o d k ∅ := by
  refine Submodule.span_mono ?_ h
  intro Q hq
  obtain ⟨t⟩ := hq
  exact ⟨t,by simp⟩

theorem mark_add {i : J} (h : P ∈ markedSpan o c k S) (ha : i ≠ o) (hs : i ∉ S)
    (hd : ∀ x y, c.dist x y + (if (x = i ↔ y = i) then 0 else 1) ≤ d.dist x y) :
    variableAt i P ∈ markedSpan o d (k+1) (insert i S) := by
  induction h using Submodule.span_induction with
  | mem Q h =>
    exact Submodule.subset_span
      (show Marked o d (k+1) (insert i S) (variableAt i Q) from sprout_marked h ha hs hd)
  | zero => simp
  | add P Q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul a P _ hp => rw [map_smul]; exact Submodule.smul_mem _ a hp

theorem peel [Fintype J] {K : ℕ} (ih : ∀ m, m < K → Complete m)
    (hp : Allowed o d k P) (hne : P ≠ 0) (he : Essential S P)
    (hl : k ≤ K) (hc : S = ∅ → k < K) : P ∈ markedSpan o d k S := by
  induction S using Finset.induction_on generalizing d k P with
  | empty => exact mark_empty (ih _ (hc rfl) hp)
  | @insert i S hi tail =>
    have ho : i ≠ o := by
      intro h
      exact he.no_root hne hp.root (h ▸ mem_insert_self _ _)
    have hq := divide_ne he hne
    have hmu : variableAt i (divide i P) = P :=
      variable_divide i (fun m hm => he m hm _ (mem_insert_self _ _))
    cases k with
    | zero =>
      have hz := hp.pure.D_zero (i := i)
      exact (hq (by funext m; rw [divide_apply,← D_apply i P,hz]; simp)).elim
    | succ k =>
      have hpu := Pure.divide i hp.pure
      let c := degreeMetric hpu
      have hu : Allowed o c k (divide i P) :=
        ⟨hpu,divide_root hp.root,hpu.gap_bound⟩
      have hspan := tail hu hq (he.tail hi) (by omega) (by omega)
      have hd (x y : J) : c.dist x y + (if (x = i ↔ y = i) then 0 else 1) ≤ d.dist x y := by
        change Gap _ _ _ + _ ≤ _
        rw [← gap_mul hpu hq i x y,hmu]
        exact (hp.bound x y).order_le
      exact hmu ▸ mark_add hspan ho hi hd

end Kagome.Jet

namespace Kagome.Jet

/-! Extend the tree without giving a prescribed leaf any additional preimage. -/

variable {I J : Type} [DecidableEq I] [DecidableEq J] {o : I} {k : ℕ} {P : Tensor I}
  {d : Metric J} {S : Finset I} {f : I → J}

omit [DecidableEq I] [DecidableEq J] in
theorem extend_leaf {p : I → Path} {q : J → Path} (hd : d.separated)
    (he : ∀ x, ∃ i, Initial (q x) (p i) ∧ (q x).card = (p i).card - d.dist x (f i))
    {b : ℕ} {a : I} (hb : b ∈ p a) (hl : ∀ j ∈ p a, j ≤ b) (hx : ∀ i, b ∈ p i → i = a)
    {x : J} (h : b ∈ q x) : x = f a := by
  obtain ⟨i,hi,hc⟩ := he x
  obtain rfl := hx i (hi.1 h)
  apply hd
  by_contra hn
  have : 0 < (p i).card := card_pos.mpr ⟨b,hb⟩
  exact hi.omits_last hb hl (by omega) h

section
variable [Fintype I]

theorem lift_marked (hd : d.separated) (h : Marked o (d.induce f) k S P) :
    ∃ Q, Q ∈ treeSpan (f o) d k ∧ pull f Q = P ∧ Essential (S.image f) Q := by
  obtain ⟨t,ht⟩ := h
  let _ : Nonempty I := ⟨o⟩
  obtain ⟨q,hq,hl,hf,he⟩ := extend_paths d f t.path t.branches t.short
  obtain ⟨Q,hQ,hP⟩ := t.prod.transfer hf
  have hs (x) : q x ⊆ t.edges := by
    obtain ⟨i,hi,_⟩ := he x
    exact hi.1.trans (t.subset i)
  refine ⟨Q, Tree.mem ⟨q,t.edges,(hf o).trans t.root,t.size,hs,hq,hl,hQ⟩,hP,?_⟩
  intro m hm y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,hmx,hu⟩ := ht i hi
  obtain ⟨x,hx,hqx⟩ := hQ.covers hm b (t.subset _ hb)
  exact (extend_leaf hd he hb hmx hu hqx) ▸ hx

theorem lift_span (hd : d.separated) (h : P ∈ markedSpan o (d.induce f) k S) :
    ∃ Q, Q ∈ treeSpan (f o) d k ∧ pull f Q = P ∧ Essential (S.image f) Q := by
  induction h using Submodule.span_induction with
  | mem P h => exact lift_marked hd h
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _,fun _ h => (h rfl).elim⟩
  | add P R _ _ hp hr =>
    obtain ⟨Q,hq,rfl,he⟩ := hp
    obtain ⟨T,ht,rfl,hg⟩ := hr
    refine ⟨Q+T, Submodule.add_mem _ hq ht,map_add _ _ _,?_⟩
    intro m hm
    by_cases h : Q m = 0
    · exact hg m (fun t => hm (by simp [h,t]))
    · exact he m h
  | smul a P _ hp =>
    obtain ⟨Q,hq,rfl,he⟩ := hp
    exact ⟨a • Q,Submodule.smul_mem _ _ hq,map_smul _ _ _,
      fun m hm => he m (fun t => hm (by simp [t]))⟩

end

def Inside (S : Finset I) (m : Multiset I) : Prop := ∀ i ∈ m, i ∈ S

omit [DecidableEq I] in
theorem Inside.mono {T : Finset I} {m : Multiset I} (h : Inside S m) (hst : S ⊆ T) :
    Inside T m := fun i hi => hst (h i hi)

omit [DecidableEq I] in
theorem Inside.image {m : Multiset I} (h : Inside S m) (f : I → J) :
    Inside (S.image f) (m.map f) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hj
  exact mem_image_of_mem _ (h _ hi)

omit [DecidableEq I] in
theorem Inside.preimage {m : Multiset J} (h : Inside (S.image f) m) :
    ∃ t : Multiset I, Inside S t ∧ t.map f = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0,by simp [Inside],by simp⟩
  | cons x m ih =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (h x (Multiset.mem_cons_self _ _))
    obtain ⟨t,ht,rfl⟩ := ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
    refine ⟨i ::ₘ t,?_,Multiset.map_cons _ _ _⟩
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact ht j hj

theorem Inside.lift {m : Multiset I} (h : Inside S m) :
    ∃ t : Multiset ↥S, t.map Subtype.val = m := by
  have he : Inside (S.attach.image Subtype.val) m := by rwa [attach_image_val]
  obtain ⟨t,_,ht⟩ := he.preimage
  exact ⟨t,ht⟩

theorem root_away (ho : D o P = 0) {m : Multiset I} (h : P m ≠ 0) : o ∉ m := by
  intro he
  apply h
  rw [← Multiset.cons_erase he,← D_apply o P,ho]
  rfl

end Kagome.Jet

namespace Kagome.Jet

/-! Eliminate a minimal coordinate restriction. The base labels stay available
in every restriction. In the periodic argument these include winding labels. -/

variable {J : Type} [DecidableEq J] {B S T : Finset J} {P Q : Tensor J}

def required (B S : Finset J) : Finset ↥S := S.attach.filter fun i => i.val ∉ B

theorem required_image (B S : Finset J) :
    (required B S).image Subtype.val = S \ B := by
  ext x
  simp only [mem_image,Finset.mem_sdiff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.property,(mem_filter.mp hi).2⟩
  · rintro ⟨hx,hb⟩
    exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_attach _ _,hb⟩,rfl⟩

def restrictTo (S : Finset J) : Tensor J →ₗ[ℂ] Tensor ↥S := pull Subtype.val

theorem restrict_ne : restrictTo S P ≠ 0 ↔ ∃ m, Inside S m ∧ P m ≠ 0 := by
  constructor
  · intro h
    by_contra! hn
    apply h
    funext t
    apply hn (t.map Subtype.val)
    intro i hi
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hi
    exact x.property
  · rintro ⟨m,hm,h⟩ he
    obtain ⟨t,rfl⟩ := hm.lift
    exact h (congrFun he t)

theorem restrict_agree (h : restrictTo S P = restrictTo S Q)
    {m : Multiset J} (hm : Inside S m) : P m = Q m := by
  obtain ⟨t,rfl⟩ := hm.lift
  exact congrFun h t

variable [Fintype J]

def live (B : Finset J) (P : Tensor J) : Finset (Finset J) :=
  univ.filter fun S => B ⊆ S ∧ restrictTo S P ≠ 0

theorem live_iff : S ∈ live B P ↔ B ⊆ S ∧ restrictTo S P ≠ 0 := by simp [live]

theorem live_nonempty (B : Finset J) (h : P ≠ 0) : (live B P).Nonempty := by
  obtain ⟨m,hm⟩ := Function.ne_iff.mp h
  exact ⟨univ,live_iff.mpr ⟨subset_univ _,restrict_ne.mpr ⟨m,fun _ _ => mem_univ _,hm⟩⟩⟩

theorem minimum_essential (h : S ∈ live B P)
    (hm : ∀ T ∈ live B P, S.card ≤ T.card) :
    Essential (required B S) (restrictTo S P) := by
  intro t ht i hi
  have h₁ := (live_iff.mp h).1
  have h₂ : i.val ∉ B := (mem_filter.mp hi).2
  by_contra hn
  have hl : S.erase i.val ∈ live B P := by
    apply live_iff.mpr
    constructor
    · intro j hj
      exact mem_erase.mpr ⟨fun he => h₂ (he ▸ hj),h₁ hj⟩
    · refine restrict_ne.mpr ⟨t.map Subtype.val,?_,ht⟩
      intro j hj
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hj
      exact mem_erase.mpr ⟨fun he => hn ((Subtype.ext he : x = i) ▸ hx),x.property⟩
  exact (not_le.mpr (card_erase_lt_of_mem i.property)) (hm _ hl)

theorem live_shrink (hl : S ∈ live B P) (ha : restrictTo S Q = restrictTo S P)
    (he : Essential (S \ B) Q) : (live B (P-Q)).card < (live B P).card := by
  have hn : S ∉ live B (P-Q) := by simp [live_iff,ha]
  refine card_lt_card ⟨?_,fun h => hn (h hl)⟩
  intro T ht
  obtain ⟨hb,ht⟩ := live_iff.mp ht
  apply live_iff.mpr
  refine ⟨hb,?_⟩
  by_contra hz
  have hq : restrictTo T Q ≠ 0 := fun g => ht (by rw [map_sub,hz,g,sub_zero])
  obtain ⟨m,hm,h⟩ := restrict_ne.mp hq
  have hs : S ⊆ T := by
    intro i hi
    by_cases hf : i ∈ B
    · exact hb hf
    · exact hm i (he m h i (mem_sdiff.mpr ⟨hi,hf⟩))
  obtain ⟨t,hh,hh'⟩ := restrict_ne.mp (live_iff.mp hl).2
  exact (restrict_ne.mpr ⟨t,hh.mono hs,hh'⟩) hz

theorem eliminate (B : Finset J) (G : Tensor J → Prop) (U : Submodule ℂ (Tensor J))
    (step : ∀ (R : Tensor J) (T : Finset J), G R → B ⊆ T → restrictTo T R ≠ 0 →
      Essential (required B T) (restrictTo T R) →
      ∃ Q ∈ U, G (R-Q) ∧ restrictTo T Q = restrictTo T R ∧ Essential (T \ B) Q)
    (hp : G P) : P ∈ U := by
  suffices ∀ l : ℕ, ∀ R, G R → (live B R).card = l → R ∈ U by
    exact this _ P hp rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro R hR hc
    by_cases hz : R = 0
    · exact hz ▸ U.zero_mem
    obtain ⟨T,hT,hm⟩ := exists_min_image _ Finset.card (live_nonempty B hz)
    obtain ⟨h₁,h₂⟩ := live_iff.mp hT
    obtain ⟨Q,hq,hsub,hres,he⟩ := step R T hR h₁ h₂ (minimum_essential hT hm)
    have ht := ih _ ((live_shrink hT hres he).trans_eq hc) (R-Q) hsub rfl
    simpa using U.add_mem ht hq

end Kagome.Jet

namespace Kagome.Jet

/-! Integer-distance tree expansion for homogeneous symmetric tensors. -/

variable {J : Type} [DecidableEq J] {o : J} {k : ℕ} {P : Tensor J} {d : Metric J}

theorem empty_product (o : J) (d : Metric J) : unit J ∈ treeSpan o d 0 := by
  exact Tree.mem {
    path := fun _ => ∅
    edges := ∅
    root := rfl
    size := rfl
    subset := fun _ => Subset.rfl
    branches := fun _ _ => (Initial.refl ∅).2
    short := fun _ _ => by simp
    prod := Product.nil }

theorem essential_ne {S : Finset J} (hk : 0 < k) (hp : Pure k P) (ho : D o P = 0)
    (hne : restrictTo S P ≠ 0) : required {o} S ≠ ∅ := by
  obtain ⟨m,hi,hn⟩ := restrict_ne.mp hne
  have hc : 0 < m.card := (hp _ hn).symm ▸ hk
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  have hxo : x ≠ o := by rintro rfl; exact root_away ho hn hx
  apply Finset.nonempty_iff_ne_empty.mp
  exact ⟨⟨x,hi x hx⟩,mem_filter.mpr ⟨mem_attach _ _,mt mem_singleton.mp hxo⟩⟩

theorem complete (k : ℕ) : Complete k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply sep_complete
    intro J _ _ o d P hd hp
    by_cases hz : k = 0
    · subst k
      rw [pure_zero hp.pure]
      exact Submodule.smul_mem _ _ (empty_product _ _)
    refine eliminate {o} (Allowed o d k) (treeSpan o d k) ?_ hp
    intro R S hR ho hne he
    let u : ↥S := ⟨o,ho (mem_singleton_self _)⟩
    have ha := hR.pull (u := u) Subtype.val (d.self o)
    have hq := peel ih ha hne he le_rfl
      (fun h => (essential_ne (Nat.pos_of_ne_zero hz) hR.pure hR.root hne h).elim)
    obtain ⟨Q,hQ,hres,hess⟩ := lift_span hd hq
    rw [required_image] at hess
    exact ⟨Q,hQ,hR.sub (span_allowed hQ),hres,hess⟩

/-- Each nonzero tensor is in the span of rooted tree products obeying its
own directional degree bounds. Equal directions are allowed. -/
theorem expansion [Fintype J] (h : Pure k P) (h₀ : D o P = 0) :
    P ∈ treeSpan o (degreeMetric h) k :=
  complete k ⟨h,h₀,h.gap_bound⟩

/-- One product of full size with nonzero coefficient at a specified multiset. -/
theorem tree_witness [Fintype J] (h : Pure k P) (h₀ : D o P = 0)
    {m : Multiset J} (hm : P m ≠ 0) :
    ∃ Q : Tensor J, Nonempty (Tree o (degreeMetric h) k Q) ∧ Q m ≠ 0 := by
  by_contra! g
  apply hm
  have ht := expansion h h₀
  generalize degreeMetric h = d at ht g
  clear h₀ h hm
  induction ht using Submodule.span_induction with
  | mem Q hQ => exact g Q hQ
  | zero => rfl
  | add _ _ _ _ hp hq => simp [hp,hq]
  | smul _ _ _ hp => simp [hp]

end Kagome.Jet

namespace Kagome.Jet

/-!
Change generating directions by taking arbitrary linear combinations of
commuting coordinate derivatives. No invertibility assumption is needed.
-/

variable {I J K : Type} {P : Tensor J} {A B : Action J} {k : ℕ}

def directions (J : Type) : Submodule ℂ (Action J) := Submodule.span ℂ (Set.range D)

theorem D_mem (i : J) : D i ∈ directions J := Submodule.subset_span (Set.mem_range_self i)

theorem diff_mem (i j : J) : diff i j ∈ directions J :=
  Submodule.sub_mem _ (D_mem i) (D_mem j)

theorem span_comm (ha : A ∈ directions J) (hb : B ∈ directions J) : Commute A B := by
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨i,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem B hb => obtain ⟨j,rfl⟩ := hb; exact D_comm _ _
    | zero => exact Commute.zero_right _
    | add _ _ _ _ h g => exact h.add_right g
    | smul c M _ h =>
      show D i * (c • M) = (c • M) * D i
      rw [smul_mul_assoc,mul_smul_comm,h.eq]
  | zero => exact Commute.zero_left _
  | add _ _ _ _ h g => exact h.add_left g
  | smul c M _ h =>
    show c • M * B = B * (c • M)
    rw [smul_mul_assoc,mul_smul_comm,h.eq]

theorem Pure.lower (hp : Pure (k+1) P) (ha : A ∈ directions J) : Pure k (A P) := by
  induction ha using Submodule.span_induction with
  | mem A ha => obtain ⟨i,rfl⟩ := ha; exact hp.D
  | zero => exact Pure.zero _
  | add _ _ _ _ h g => exact h.add g
  | smul c _ _ h => exact h.smul c

theorem Pure.kill (hp : Pure 0 P) (ha : A ∈ directions J) : A P = 0 := by
  induction ha using Submodule.span_induction with
  | mem A ha => obtain ⟨i,rfl⟩ := ha; exact hp.D_zero
  | zero => rfl
  | add _ _ _ _ h g => rw [LinearMap.add_apply,h,g,add_zero]
  | smul c _ _ h => rw [LinearMap.smul_apply,h,smul_zero]

theorem Pure.cap (hp : Pure k P) (ha : A ∈ directions J) : Cap A k P := by
  induction k generalizing P with
  | zero => simpa [Cap] using hp.kill ha
  | succ k ih =>
    unfold Cap
    rw [pow_succ,mul_apply_eq_comp]
    exact ih (hp.lower ha)

theorem cap_after (hp : Cap A k P) (h : Commute A B) : Cap A k (B P) := by
  unfold Cap at *
  rw [← mul_apply_eq_comp,(h.pow_left _).eq,mul_apply_eq_comp,hp,map_zero]

theorem cap_agree (hp : Cap A k P) (h : Commute A B) (he : A P = B P) : Cap B k P := by
  have aux (d : ℕ) : (A^d) P = (B^d) P := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ A,mul_apply_eq_comp,he,← mul_apply_eq_comp,(h.pow_left _).eq,
        mul_apply_eq_comp,ih,← mul_apply_eq_comp,← pow_succ']
  unfold Cap at *
  rwa [← aux]

theorem Cap.scale (hp : Cap A k P) (a : ℂ) : Cap (a • A) k P := by
  unfold Cap at *
  rw [smul_pow,LinearMap.smul_apply,hp,smul_zero]

theorem Cap.unscale {a : ℂ} (hp : Cap (a • A) k P) (ha : a ≠ 0) : Cap A k P := by
  simpa only [inv_smul_smul₀ ha] using hp.scale a⁻¹

theorem Cap.sum {t : Finset I} {f : I → Action J} {d : I → ℕ}
    (hf : ∀ i, f i ∈ directions J) (h : ∀ i ∈ t, Cap (f i) (d i) P) :
    Cap (∑ i ∈ t, f i) (∑ i ∈ t, d i) P := by
  induction t using Finset.induction_on with
  | empty => simp [Cap]
  | insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).combine (ih (fun j hj => h j (mem_insert_of_mem hj)))
      (span_comm (hf i) (Submodule.sum_mem _ fun j _ => hf j))

def contract (A : I → Action J) (h : ∀ i, A i ∈ directions J) (m : Multiset I) : Action J :=
  (m.map A).noncommProd (by
    intro a ha b hb _
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    exact span_comm (h i) (h j))

variable {F : I → Action J}

@[simp] theorem contract_nil (hf : ∀ i, F i ∈ directions J) : contract F hf 0 = 1 := by
  simp [contract]

theorem contract_cons (hf : ∀ i, F i ∈ directions J) (i : I) (m : Multiset I) :
    contract F hf (i ::ₘ m) = contract F hf m * F i := by
  simp only [contract,Multiset.map_cons,Multiset.noncommProd_cons']

def changeVars (F : I → Action J) (hf : ∀ i, F i ∈ directions J) : Tensor J →ₗ[ℂ] Tensor I where
  toFun P m := (contract F hf m P) 0
  map_add' P Q := by funext m; simp
  map_smul' a P := by funext m; simp

@[simp] theorem change_zero (hf : ∀ i, F i ∈ directions J) (P : Tensor J) :
    changeVars F hf P 0 = P 0 := by
  change (contract F hf 0 P) 0 = _
  rw [contract_nil,one_apply_eq_self]

theorem D_change (hf : ∀ i, F i ∈ directions J) (i : I) (P : Tensor J) :
    D i (changeVars F hf P) = changeVars F hf (F i P) := by
  funext m
  change contract F hf (i ::ₘ m) P 0 = contract F hf m (F i P) 0
  rw [contract_cons,mul_apply_eq_comp]

theorem Pure.change (hp : Pure k P) (hf : ∀ i, F i ∈ directions J) :
    Pure k (changeVars F hf P) := by
  intro m
  induction m using Multiset.induction_on generalizing k P with
  | empty => simpa using hp 0
  | cons i t ih =>
    rw [← D_apply i (changeVars F hf P),D_change,Multiset.card_cons]
    cases k with
    | zero => simp [hp.kill (hf i)]
    | succ k =>
      intro h
      rw [ih (hp.lower (hf i)) h]

theorem pull_change [DecidableEq I] (g : K → I) (hf : ∀ i, F i ∈ directions J)
    (P : Tensor J) :
    pull g (changeVars F hf P) = changeVars (F ∘ g) (fun i => hf (g i)) P := by
  funext m
  change (contract F hf (m.map g) P) 0 = _
  simp only [changeVars,LinearMap.coe_mk,AddHom.coe_mk,contract, Multiset.map_map]

end Kagome.Jet
