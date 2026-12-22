module

public import Kagome.Cycles
public import Kagome.Magnons

/-!
# From the incidence equations to cuts and periods

Recover the wave from tensor coefficients. In a plane window use potentials
on faces. On the torus retain two periods. The minimal-support restriction
and removal of its forced factors keep track of the residual degree.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Jet

/-! The tensor of a number sector and the null relations of a three-site triangle. -/

variable {X : Type} [DecidableEq X] {n k : ℕ}

def coefficients (k : ℕ) : Wave X →ₗ[ℂ] Tensor X where
  toFun ψ m := if m.card = k ∧ m.Nodup then ψ m.toFinset else 0
  map_add' ψ φ := by
    funext m
    simp only [PiLp.add_apply,Pi.add_apply]
    split <;> simp
  map_smul' a ψ := by funext m; simp

theorem coefficients_apply (k : ℕ) (ψ : Wave X) (m : Multiset X) :
    coefficients k ψ m = if m.card = k ∧ m.Nodup then ψ m.toFinset else 0 := rfl

theorem coefficients_pure (k : ℕ) (ψ : Wave X) : Pure k (coefficients k ψ) := by
  intro m h
  by_contra he
  simp [coefficients_apply,he] at h

theorem coefficients_val (ψ : Wave X) (s : Finset X) (h : s.card = k) :
    coefficients k ψ s.val = ψ s := by
  simp [coefficients_apply,s.nodup,h]

theorem coefficients_D (k : ℕ) (ψ : Wave X) (e : X) :
    D e (coefficients (k+1) ψ) = coefficients k (ann e ψ) := by
  funext m
  rw [D_apply,coefficients_apply,coefficients_apply,ann_apply]
  by_cases h : e ∈ m <;> simp [h,Multiset.nodup_cons]

theorem edge_cap (k : ℕ) (ψ : Wave X) (e : X) : Cap (D e) 1 (coefficients k ψ) := by
  unfold Cap
  rw [show (1:ℕ) + 1 = 2 from rfl, sq, mul_apply_eq_comp]
  funext m
  simp [coefficients_apply, Multiset.nodup_cons]

def Flat (P : Tensor (Site n)) (v : Vertex n) : Prop :=
  (D (tri v 0) + D (tri v 1) + D (tri v 2)) P = 0

theorem coefficients_flat {ψ : Wave (Site n)} {v : Vertex n} (h : incidence v ψ = 0)
    (k : ℕ) : Flat (coefficients k ψ) v := by
  unfold Flat
  cases k with
  | zero =>
    have hd (i : Site n) := (coefficients_pure 0 ψ).D_zero (i := i)
    simp [hd]
  | succ k =>
    rw [incidence, Fin.sum_univ_three,LinearMap.add_apply,LinearMap.add_apply] at h
    simp only [LinearMap.add_apply,coefficients_D,← map_add,h,map_zero]

def component (k : ℕ) (ψ : Wave X) : Wave X :=
  WithLp.toLp 2 fun s => if s.card = k then ψ s else 0

omit [DecidableEq X] in
theorem component_apply (k : ℕ) (ψ : Wave X) (s : Finset X) :
    component k ψ s = if s.card = k then ψ s else 0 := rfl

theorem component_val (k : ℕ) (ψ : Wave X) (s : Finset X) :
    coefficients k ψ s.val = component k ψ s := by
  simp [coefficients_apply,s.nodup,component_apply]

theorem component_number [Fintype X] (k : ℕ) (ψ : Wave X) :
    number X (component k ψ) = (k : ℂ) • component k ψ := by
  apply PiLp.ext
  intro s
  rw [number_apply,PiLp.smul_apply,smul_eq_mul,component_apply]
  split
  next h => rw [h]
  · simp

theorem ann_component (k : ℕ) (ψ : Wave X) (e : X) :
    ann e (component (k+1) ψ) = component k (ann e ψ) := by
  apply PiLp.ext
  intro s
  rw [ann_apply,component_apply,component_apply,ann_apply]
  by_cases h : e ∈ s
  · simp [h]
  · simp [h,card_insert_of_notMem h]

omit [DecidableEq X] in
theorem change_unit {I : Type} {F : I → Action X} (hf : ∀ i, F i ∈ directions X) :
    changeVars F hf (unit X) = unit I := by
  rw [pure_zero (pure_unit.change hf),change_zero]
  simp [unit]

theorem change_mulForm {I : Type} [DecidableEq I] {F : I → Action X}
    (hf : ∀ i, F i ∈ directions X) {w : X → ℂ} {z : I → ℂ}
    (hl : ∀ i, Leibniz (F i) (mulForm w) (z i)) (P : Tensor X) :
    changeVars F hf (mulForm w P) = mulForm z (changeVars F hf P) := by
  funext m
  induction m using Multiset.induction_on generalizing P with
  | empty => simp [mulForm_zero]
  | cons i m ih =>
    rw [← D_apply i (changeVars F hf (mulForm w P)),D_change,
      ← D_apply i (mulForm z _),D_mulForm,D_change,hl i,map_add,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply,ih]

end Kagome.Jet

namespace Kagome.Jet

/-! Exact recovery on all physical coordinates realized by a potential. -/

variable {X I : Type} {P : Tensor X} {k : ℕ}
  {L : Tensor X →ₗ[ℂ] Tensor I} {T : I → Action X} {A : Action X} {B : Action I}

def Represents (L : Tensor X →ₗ[ℂ] Tensor I) (A : Action X) (B : Action I) : Prop :=
  ∀ R, B (L R) = L (A R)

theorem Represents.coord (ht : ∀ i, T i ∈ directions X) (i : I) :
    Represents (changeVars T ht) (T i) (D i) := D_change ht i

theorem Represents.sub {C : Action X} {E : Action I}
    (h : Represents L A B) (g : Represents L C E) :
    Represents L (A-C) (B-E) :=
  fun R => by rw [LinearMap.sub_apply,h,g,LinearMap.sub_apply,map_sub]

theorem Represents.add {C : Action X} {E : Action I}
    (h : Represents L A B) (g : Represents L C E) :
    Represents L (A+C) (B+E) :=
  fun R => by rw [LinearMap.add_apply,h,g,LinearMap.add_apply,map_add]

theorem Represents.smul (h : Represents L A B) (a : ℂ) :
    Represents L (a • A) (a • B) :=
  fun R => by rw [LinearMap.smul_apply,h,LinearMap.smul_apply,map_smul]

theorem Represents.zero (L : Tensor X →ₗ[ℂ] Tensor I) : Represents L 0 0 :=
  fun _ => (map_zero L).symm

theorem Represents.cap (h : Represents L A B) (ha : Cap A k P) : Cap B k (L P) := by
  have aux (d : ℕ) : (B^d) (L P) = L ((A^d) P) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',pow_succ' A,mul_apply_eq_comp,mul_apply_eq_comp,ih,h]
  unfold Cap at *
  rw [aux,ha,map_zero]

def Realizes (L : Tensor X →ₗ[ℂ] Tensor I) (P : Tensor X) (e : X) (B : Action I) : Prop :=
  ∃ A ∈ directions X, Represents L A B ∧ A P = D e P

theorem Realizes.cap {e : X} (h : Realizes L P e B) (he : Cap (D e) k P) :
    Cap B k (L P) := by
  obtain ⟨A,hA,ht,ha⟩ := h
  exact ht.cap (cap_agree he (span_comm (D_mem _) hA) ha.symm)

theorem Realizes.inherit {e : X} (h : Realizes L P e B) (ha : A ∈ directions X) :
    Realizes L (A P) e B := by
  obtain ⟨C,hC,ht,hc⟩ := h
  refine ⟨C,hC,ht,?_⟩
  rw [← mul_apply_eq_comp,(span_comm hC ha).eq,mul_apply_eq_comp,hc,
    ← mul_apply_eq_comp,(span_comm ha (D_mem e)).eq,mul_apply_eq_comp]

theorem recover_at {U : X → Action I} (hu : ∀ e, U e ∈ directions I)
    (hl : ∀ R, L R 0 = R 0) {m : Multiset X}
    (h : ∀ e ∈ m, Realizes L P e (U e)) : changeVars U hu (L P) m = P m := by
  induction m using Multiset.induction_on generalizing P with
  | empty => rw [change_zero,hl]
  | cons e m ih =>
    obtain ⟨A,hA,ht,ha⟩ := h e (Multiset.mem_cons_self _ _)
    rw [← D_apply e (changeVars U hu (L P)),D_change,ht,ha]
    exact ih fun x hx => (h x (Multiset.mem_cons_of_mem hx)).inherit (D_mem e)

theorem recover {U : X → Action I} (hu : ∀ e, U e ∈ directions I)
    (hl : ∀ R, L R 0 = R 0) (h : ∀ e, Realizes L P e (U e)) : changeVars U hu (L P) = P :=
  funext fun _ => recover_at hu hl fun e _ => h e

/-- Every physical edge in a nonvanishing coefficient crosses its own tree cut. -/
theorem crossing [DecidableEq I] [DecidableEq X] {U : X → Action I}
    (hu : ∀ e, U e ∈ directions I) {p : I → Path} {r : Path} {Q : Tensor I}
    (h : Product p r Q) (z : ℕ → X → ℂ)
    (hl : ∀ b ∈ r, ∀ x, Leibniz (U x) (mulForm (bit p b)) (z b x))
    {m : Multiset X} (hn : changeVars U hu Q m ≠ 0) (hm : m.Nodup) :
    ∃ f : X → ℕ, (∀ x ∈ m, f x ∈ r ∧ z (f x) x ≠ 0) ∧ Set.InjOn f {x | x ∈ m} := by
  induction h generalizing m with
  | nil =>
    rw [change_unit hu] at hn
    have he : m = 0 := by by_contra he; simp [unit,he] at hn
    subst m
    exact ⟨fun _ => 0,by simp,by simp⟩
  | @step b r Q hb h ih =>
    rw [change_mulForm hu (hl b (mem_insert_self _ _))] at hn
    obtain ⟨x,hx,hz,ht⟩ := mulForm_witness hn
    have hn' : (m.erase x).Nodup := hm.erase _
    obtain ⟨f,hf,hi⟩ := ih (fun i h => hl i (mem_insert_of_mem h)) ht hn'
    have hp (y : X) (hy : y ∈ m) (hne : y ≠ x) : y ∈ m.erase x :=
      (Multiset.mem_erase_of_ne hne).mpr hy
    refine ⟨fun y => if y = x then b else f y,?_,?_⟩
    · intro y hy
      by_cases he : y = x
      · subst y; simp [hz]
      · have g := hf y (hp y hy he)
        exact by simpa only [ite_eq_right he] using And.intro (mem_insert_of_mem (b := b) g.1) g.2
    · intro i h₁ j h₂ eq
      dsimp only at eq
      by_cases h : i = x <;> by_cases g : j = x
      · exact h.trans g.symm
      · rw [ite_eq_left h,ite_eq_right g] at eq
        exact (hb (eq ▸ (hf j (hp j h₂ g)).1)).elim
      · rw [ite_eq_right h,ite_eq_left g] at eq
        exact (hb (eq ▸ (hf i (hp i h₁ h)).1)).elim
      · rw [ite_eq_right h,ite_eq_right g] at eq
        exact hi (hp i h₁ h) (hp j h₂ g) eq

end Kagome.Jet

namespace Kagome.Jet

/-! Integrate the incidence equations along two axes. Coordinates increase in
the directions (1,0) and (0,-1). Both steps advance the colour by one. -/

variable {n : ℕ}

def walk (z : Face n) (i j : ℕ) : Face n := (z.1 + i,z.2 - j)

@[simp] theorem walk_zero (z : Face n) : walk z 0 0 = z := by simp [walk]

theorem step0 (z : Face n) (i j : ℕ) : walk z (i+1) j = walk z i j + dir 0 := by
  simp [walk,dir,add_assoc]

theorem step1 (z : Face n) (i j : ℕ) : walk z i (j+1) = walk z i j + dir 1 := by
  simp [walk,dir,sub_eq_add_neg,add_assoc,add_comm]

theorem step2 (z : Face n) (i j : ℕ) : walk z (i+1) (j+1) + dir 2 = walk z i j := by
  rw [step1,step0,add_assoc,add_assoc,← add_assoc (dir 0),close_dir,add_zero]

theorem walk_sum (z : Face n) (i j a b : ℕ) :
    walk (walk z i j) a b = walk z (i+a) (j+b) := by
  simp [walk,sub_eq_add_neg,add_assoc,add_comm]

def cell (z : Face n) (i j : ℕ) (a : Fin 3) : Site n := (walk z i j,a)

def pathSum (z : Face n) (i j : ℕ) : Action (Site n) :=
  (∑ t ∈ range i, D (cell z t 0 0)) + ∑ t ∈ range j, D (cell z i t 1)

theorem pathSum_mem (z : Face n) (i j : ℕ) : pathSum z i j ∈ directions (Site n) :=
  Submodule.add_mem _ (Submodule.sum_mem _ fun _ _ => D_mem _)
    (Submodule.sum_mem _ fun _ _ => D_mem _)

@[simp] theorem pathSum_zero (z : Face n) : pathSum z 0 0 = 0 := by simp [pathSum]

theorem pathSum_1 (z : Face n) (i j : ℕ) :
    pathSum z i (j+1) = pathSum z i j + D (cell z i j 1) := by
  rw [pathSum,pathSum,sum_range_succ,add_assoc]

theorem pathSum_0_bottom (z : Face n) (i : ℕ) :
    pathSum z (i+1) 0 = pathSum z i 0 + D (cell z i 0 0) := by
  simp [pathSum,sum_range_succ]

variable {P : Tensor (Site n)} {z : Face n} {i j : ℕ}

theorem lower_square (h : Flat P (walk z i j,false)) :
    D (cell z i j 0) P + D (cell z (i+1) j 1) P + D (cell z (i+1) (j+1) 2) P = 0 := by
  have e : walk z i j - dir 2 = walk z (i+1) (j+1) :=
    sub_eq_iff_eq_add.mpr (step2 z i j).symm
  rw [Flat,LinearMap.add_apply,LinearMap.add_apply] at h
  have h₀ : tri (walk z i j,false) 0 = cell z i j 0 := rfl
  have h₁ : tri (walk z i j,false) 1 = cell z (i+1) j 1 := by rw [cell,step0]; rfl
  have h₂ : tri (walk z i j,false) 2 = cell z (i+1) (j+1) 2 := by rw [cell,← e]; rfl
  rwa [h₀,h₁,h₂] at h

theorem upper_square (h : Flat P (walk z i (j+1),true)) :
    D (cell z i (j+1) 0) P + D (cell z (i+1) (j+1) 2) P + D (cell z i j 1) P = 0 := by
  rw [Flat,LinearMap.add_apply,LinearMap.add_apply] at h
  have h₀ : tri (walk z i (j+1),true) 0 = cell z i (j+1) 0 := rfl
  have h₁ : tri (walk z i (j+1),true) 1 = cell z (i+1) (j+1) 2 := by rw [cell,step0]; rfl
  have h₂ : tri (walk z i (j+1),true) 2 = cell z i j 1 := by
    change (walk z i (j+1) - dir 1,1) = _
    rw [step1,add_sub_cancel_right]
    rfl
  rwa [h₀,h₁,h₂] at h

def Square (P : Tensor (Site n)) (z : Face n) (i j : ℕ) : Prop :=
  Flat P (walk z i j,false) ∧ Flat P (walk z i (j+1),true)

theorem closed_square (h : Square P z i j) :
    D (cell z i j 0) P + D (cell z (i+1) j 1) P =
    D (cell z i j 1) P + D (cell z i (j+1) 0) P := by
  apply add_right_cancel (b := D (cell z (i+1) (j+1) 2) P)
  rw [lower_square h.1, add_comm (D (cell z i j 1) P),add_assoc, add_comm (D (cell z i j 1) P),
    ← add_assoc,upper_square h.2]

theorem pathSum_0 (h : ∀ t < j, Square P z i t) :
    pathSum z (i+1) j P = pathSum z i j P + D (cell z i j 0) P := by
  induction j with
  | zero => rw [pathSum_0_bottom, LinearMap.add_apply]
  | succ j ih =>
    rw [pathSum_1,pathSum_1,LinearMap.add_apply,LinearMap.add_apply,
      ih (fun t ht => h _ (Nat.lt_succ_of_lt ht)),add_assoc,
      closed_square (h j (Nat.lt_succ_self j)),add_assoc]

theorem pathSum_2 (h : ∀ t ≤ j, Square P z i t) :
    pathSum z i j P = pathSum z (i+1) (j+1) P + D (cell z (i+1) (j+1) 2) P := by
  rw [pathSum_1,LinearMap.add_apply,pathSum_0 (fun t ht => h t ht.le),add_assoc,add_assoc,
    ← add_assoc (D (cell z i j 0) P),lower_square (h _ le_rfl).1,add_zero]

end Kagome.Jet

namespace Kagome.Jet

/-! An occupation with nonzero amplitude in a window admits disjoint
cuts on that window. This formulation allows boundary paths to leave it. -/

variable {n : ℕ} {k : ℕ}

def Cross (A : Finset (Face n)) (e : Site n) : Prop := ¬ (e.1 ∈ A ↔ tip e ∈ A)

def cut (p : Face n → Path) (b : ℕ) := univ.filter fun i => b ∈ p i

def delta (e : Site n) := diff (tip e) e.1

theorem delta_mem (e : Site n) : delta e ∈ directions (Face n) := diff_mem _ _

theorem cut_cross {p : Face n → Path} {b : ℕ} {e : Site n} :
    Cross (cut p b) e ↔ bit p b (tip e) - bit p b e.1 ≠ 0 := by
  by_cases h : b ∈ p e.1 <;> by_cases g : b ∈ p (tip e) <;> simp [bit,cut,Cross,h,g]

theorem cut_unique {p : Face n → Path} {r : Path} {b c : ℕ} {e : Site n}
    (hb : b ∈ r) (hc : c ∈ r) (h : ∀ i, p i ⊆ r)
    (hd : Hops (p (tip e)) (p e.1) ≤ 1)
    (h₁ : Cross (cut p b) e) (h₂ : Cross (cut p c) e) : b = c := by
  let t := r.filter fun j => ¬ (j ∈ p (tip e) ↔ j ∈ p e.1)
  have ht : t.card ≤ 1 := by
    rw [← lengthOn_eq h] at hd
    unfold t
    rw [card_filter]
    simp only [ite_not]
    exact hd
  apply card_le_one.mp ht
  · exact mem_filter.mpr ⟨hb,by simpa [cut,Cross,iff_comm] using h₁⟩
  · exact mem_filter.mpr ⟨hc,by simpa [cut,Cross,iff_comm] using h₂⟩

/-- The cuts are indexed by actual occupied edges. Distinct ones have
no common boundary edge in the observation region E. -/
def Packed (E : Site n → Prop) (s : Finset (Site n)) : Prop :=
  ∃ A : Site n → Finset (Face n), (∀ e ∈ s, Cross (A e) e) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ e, E e → Cross (A i) e → Cross (A j) e → i = j

theorem packed_from_potential {ψ : Wave (Site n)} {E : Site n → Prop}
    {s : Finset (Site n)} (he : ∀ e ∈ s, E e) (hψ : ψ s ≠ 0)
    {T : Face n → Action (Site n)} (ht : ∀ i, T i ∈ directions (Site n))
    {o : Face n} (ho : T o = 0)
    (hr : ∀ e, E e → Realizes (changeVars T ht) (coefficients s.card ψ) e (delta e)) :
    Packed E s := by
  let Q := changeVars T ht (coefficients s.card ψ)
  have hp : Pure s.card Q := (coefficients_pure _ ψ).change ht
  have h₀ : D o Q = 0 := by rw [show Q = _ from rfl, D_change,ho]; simp
  let L : Tensor (Face n) →ₗ[ℂ] Tensor (Site n) := changeVars delta delta_mem
  have ha : L Q s.val ≠ 0 := by
    have hh : ∀ e ∈ s.val, Realizes (changeVars T ht) (coefficients s.card ψ) e (delta e) :=
      fun e h => hr e (he e h)
    unfold L Q
    rw [recover_at delta_mem (change_zero ht) hh,coefficients_val ψ s rfl]
    exact hψ
  let d := degreeMetric hp
  have hex : ∃ R, Nonempty (Tree o d s.card R) ∧ L R s.val ≠ 0 := by
    by_contra! h
    apply ha
    have hg : Q ∈ treeSpan o d s.card := expansion hp h₀
    suffices ∀ R ∈ treeSpan o d s.card, L R s.val = 0 from this Q hg
    intro R hR
    induction hR using Submodule.span_induction with
    | mem R hR => exact h R hR
    | zero => simp
    | add _ _ _ _ hi hj => simp [hi,hj]
    | smul _ _ _ hi => simp [hi]
  obtain ⟨R,⟨tr⟩,hR⟩ := hex
  have short (e : Site n) (h : E e) :
      Hops (tr.path (tip e)) (tr.path e.1) ≤ 1 :=
    (tr.short _ _).trans ((hr e h).cap (edge_cap _ _ _)).order_le
  obtain ⟨f,hf,hinj⟩ := crossing delta_mem tr.prod
    (fun b e => bit tr.path b (tip e) - bit tr.path b e.1)
    (fun b _ e => diff_mulForm _ _ _) hR s.nodup
  refine ⟨fun e => cut tr.path (f e),fun e h => cut_cross.mpr (hf e h).2,?_⟩
  intro i hi j hj e h h₁ h₂
  exact hinj hi hj (cut_unique (hf _ hi).1 (hf _ hj).1 tr.subset (short _ h) h₁ h₂)

theorem incidence_comm (e : Site n) (v : Vertex n) :
    incidence v * ann e = ann e * incidence v := by
  simp only [incidence,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => ann_comm _ _

theorem window_shrink {s t : Finset (Site n)} {V : Vertex n → Prop}
    {ψ : Wave (Site n)} (h : t ⊆ s) (hs : ψ s ≠ 0)
    (hz : ∀ v, V v → incidence v ψ = 0) :
    ∃ φ : Wave (Site n), φ t ≠ 0 ∧ ∀ v, V v → incidence v φ = 0 := by
  induction s using Finset.strongInductionOn generalizing ψ with
  | _ s ih =>
    by_cases he : t = s
    · exact ⟨ψ,he ▸ hs,hz⟩
    obtain ⟨e,he,ht⟩ := not_subset.mp (fun q => he (Subset.antisymm h q))
    have hr : t ⊆ s.erase e := by
      intro f hf
      exact mem_erase.mpr ⟨fun eq => ht (eq ▸ hf),h hf⟩
    refine ih _ (erase_ssubset he) hr (ψ := ann e ψ) ?_ ?_
    · rwa [ann_out (notMem_erase _ _),insert_erase he]
    · intro v hv
      rw [← mul_apply_eq_comp,incidence_comm,mul_apply_eq_comp,hz v hv,map_zero]

end Kagome.Jet

namespace Kagome.Jet

/-! The local packing lemma on every embedded rectangular chart. -/

variable {n M : ℕ} {z : Face n} {P : Tensor (Site n)}

def row (z x : Face n) : ℕ := (x.1-z.1).val
def col (z x : Face n) : ℕ := (z.2-x.2).val

theorem row_lt (z x : Face n) : row z x < side n := ZMod.val_lt _
theorem col_lt (z x : Face n) : col z x < side n := ZMod.val_lt _

theorem walk_chart (z x : Face n) : walk z (row z x) (col z x) = x := by
  simp [row,col,walk]

theorem row_walk (z : Face n) {i : ℕ} (hi : i < side n) (j : ℕ) : row z (walk z i j) = i := by
  simp [row,walk,ZMod.val_natCast_of_lt hi]

theorem col_walk (z : Face n) (i : ℕ) {j : ℕ} (hj : j < side n) : col z (walk z i j) = j := by
  simp [col,walk,ZMod.val_natCast_of_lt hj]

def chart (z x : Face n) : Action (Site n) := pathSum z (row z x) (col z x)

theorem chart_mem (z x : Face n) : chart z x ∈ directions (Site n) := pathSum_mem _ _ _

@[simp] theorem chart_root (z : Face n) : chart z z = 0 := by simp [chart,row,col]

theorem chart_walk {i j : ℕ} (hi : i < side n) (hj : j < side n) :
    chart z (walk z i j) = pathSum z i j := by rw [chart,row_walk _ hi,col_walk _ _ hj]

def Patch (z : Face n) (M : ℕ) (e : Site n) : Prop :=
  ∃ i < M, ∃ j < M, e = cell z i j 0 ∨ e = cell z i j 1 ∨ e = cell z (i+1) (j+1) 2

def Window (z : Face n) (M : ℕ) (v : Vertex n) : Prop :=
  ∃ i < M, ∃ j < M, v = (walk z i j,false) ∨ v = (walk z i (j+1),true)

theorem chart_edge (hm : M < side n) (h : ∀ v, Window z M v → Flat P v)
    {e : Site n} (he : Patch z M e) :
    chart z (tip e) P = chart z e.1 P + D e P := by
  obtain ⟨i,hi,j,hj,he⟩ := he
  have ht (t : ℕ) (h₁ : t ≤ j) : Square P z i t :=
    ⟨h _ ⟨i,hi,t,h₁.trans_lt hj,Or.inl rfl⟩,h _ ⟨i,hi,t,h₁.trans_lt hj,Or.inr rfl⟩⟩
  have h₁ := hi.trans hm
  have h₂ := hj.trans hm
  have ha : i+1 < side n := by omega
  have hb : j+1 < side n := by omega
  rcases he with rfl|rfl|rfl
  · have t : tip (cell z i j 0) = walk z (i+1) j := (step0 _ _ _).symm
    rw [t,chart_walk ha h₂,show (cell z i j 0).1 = walk z i j from rfl,chart_walk h₁ h₂]
    exact pathSum_0 fun t ht' => ht t ht'.le
  · have t : tip (cell z i j 1) = walk z i (j+1) := (step1 _ _ _).symm
    rw [t,chart_walk h₁ hb,show (cell z i j 1).1 = walk z i j from rfl,chart_walk h₁ h₂]
    rw [pathSum_1,LinearMap.add_apply]
  · have t : tip (cell z (i+1) (j+1) 2) = walk z i j := step2 _ _ _
    rw [t,chart_walk h₁ h₂,show (cell z (i+1) (j+1) 2).1 = walk z (i+1) (j+1) from rfl,chart_walk ha hb]
    exact pathSum_2 ht

theorem packing (hm : M < side n) {ψ : Wave (Site n)}
    (h : ∀ v, Window z M v → incidence v ψ = 0)
    {s t : Finset (Site n)} (hs : ψ s ≠ 0) (ht : t ⊆ s) (he : ∀ e ∈ t, Patch z M e) :
    Packed (Patch z M) t := by
  obtain ⟨φ,hφ,hz⟩ := window_shrink ht hs h
  apply packed_from_potential he hφ (chart_mem z) (chart_root z)
  intro e hed
  refine ⟨chart z (tip e) - chart z e.1,
    Submodule.sub_mem _ (chart_mem z _) (chart_mem z _),
    (Represents.coord _ _).sub (Represents.coord _ _),?_⟩
  rw [LinearMap.sub_apply,chart_edge hm (fun v h => coefficients_flat (hz v h) _) hed,
    add_sub_cancel_left]

end Kagome.Jet

namespace Kagome.Jet

/-! Subtract the two average circulations. The corrected potential is periodic
on a flat tensor, with no choice of a cut in the physical bonds. -/

variable {n : ℕ} {P : Tensor (Site n)} {i j : ℕ}

def periods (n : ℕ) (b : Bool) : Action (Site n) :=
  (side n : ℂ)⁻¹ • if b then pathSum 0 0 (side n) else pathSum 0 (side n) 0

def gauge (n i j : ℕ) : Action (Site n) :=
  pathSum 0 i j - (i : ℂ) • periods n false - (j : ℂ) • periods n true

def globalPot (x : Face n) : Action (Site n) := gauge n (row 0 x) (col 0 x)

theorem periods_mem (n : ℕ) (b : Bool) : periods n b ∈ directions (Site n) := by
  apply Submodule.smul_mem
  split <;> apply pathSum_mem

theorem globalPot_mem (x : Face n) : globalPot x ∈ directions (Site n) :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (pathSum_mem _ _ _)
    (Submodule.smul_mem _ _ (periods_mem _ _))) (Submodule.smul_mem _ _ (periods_mem _ _))

@[simp] theorem globalPot_root (n : ℕ) : globalPot (0 : Face n) = 0 := by
  simp [globalPot,gauge,row,col]

theorem side_ne (n : ℕ) : (side n : ℂ) ≠ 0 := by
  exact_mod_cast (by unfold side; omega : side n ≠ 0)

@[simp] theorem walk_side₁ (z : Face n) (j : ℕ) :
    walk z (side n) j = walk z 0 j := by simp [walk]

@[simp] theorem walk_side₂ (z : Face n) (i : ℕ) :
    walk z i (side n) = walk z i 0 := by simp [walk]

theorem path_side₁ (n j : ℕ) :
    pathSum (0 : Face n) (side n) j = pathSum 0 0 j + pathSum 0 (side n) 0 := by
  simp [pathSum,cell,add_comm]

theorem flat_all (h : ∀ v, Flat P v) (z : Face n) (i j : ℕ) : Square P z i j :=
  ⟨h _,h _⟩

theorem path_side₂ (h : ∀ v, Flat P v) (i : ℕ) :
    pathSum 0 i (side n) P = pathSum 0 i 0 P + pathSum 0 0 (side n) P := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pathSum_0 (fun _ _ => flat_all h _ _ _),ih,pathSum_0_bottom,LinearMap.add_apply]
    simp [cell,add_right_comm]

theorem gauge_side₁ (n j : ℕ) : gauge n (side n) j = gauge n 0 j := by
  unfold gauge
  have hw : (side n : ℂ) • periods n false = pathSum 0 (side n) 0 :=
    smul_inv_smul₀ (side_ne _) _
  rw [path_side₁,hw,Nat.cast_zero,zero_smul,sub_zero,add_sub_cancel_right]

theorem gauge_side₂ (h : ∀ v, Flat P v) (i : ℕ) :
    gauge n i (side n) P = gauge n i 0 P := by
  unfold gauge
  have hw : (side n : ℂ) • periods n true = pathSum 0 0 (side n) :=
    smul_inv_smul₀ (side_ne _) _
  rw [hw,Nat.cast_zero,zero_smul,sub_zero,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.sub_apply,path_side₂ h]
  abel

theorem global_walk (h : ∀ v, Flat P v) (hi : i ≤ side n) (hj : j ≤ side n) :
    globalPot (walk 0 i j) P = gauge n i j P := by
  have hp : 0 < side n := by unfold side; omega
  rcases hi.eq_or_lt with rfl|hi
  · rw [walk_side₁,gauge_side₁]
    rcases hj.eq_or_lt with rfl|hj
    · rw [walk_side₂,gauge_side₂ h]
      simp [gauge]
    · rw [globalPot,row_walk _ hp,col_walk _ _ hj]
  · rcases hj.eq_or_lt with rfl|hj
    · rw [walk_side₂,gauge_side₂ h,globalPot,row_walk _ hi,col_walk _ _ hp]
    · rw [globalPot,row_walk _ hi,col_walk _ _ hj]

theorem gauge_step₀ (h : ∀ v, Flat P v) (i j : ℕ) :
    (gauge n (i+1) j - gauge n i j + periods n false) P = D (cell 0 i j 0) P := by
  simp only [gauge,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Nat.cast_succ,
    add_smul,one_smul]
  rw [pathSum_0 (fun _ _ => flat_all h _ _ _)]
  abel

theorem gauge_step₁ (P : Tensor (Site n)) (i j : ℕ) :
    (gauge n i (j+1) - gauge n i j + periods n true) P = D (cell 0 i j 1) P := by
  simp only [gauge,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Nat.cast_succ,
    add_smul,one_smul,pathSum_1]
  abel

theorem gauge_step₂ (h : ∀ v, Flat P v) (i j : ℕ) :
    (gauge n i j - gauge n (i+1) (j+1) - (periods n false + periods n true)) P =
    D (cell 0 (i+1) (j+1) 2) P := by
  simp only [gauge,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Nat.cast_succ,
    add_smul,one_smul]
  rw [pathSum_2 (fun _ _ => flat_all h _ _ _)]
  abel

theorem lift_walk (x : Face n) : ∃ i < side n, ∃ j < side n, walk 0 i j = x :=
  ⟨_,row_lt 0 x,_,col_lt 0 x,walk_chart 0 x⟩

theorem global_step₀ (h : ∀ v, Flat P v) (x : Face n) :
    (globalPot (n := n) (x + dir 0) - globalPot x + periods n false) P = D (x,0) P := by
  obtain ⟨i,hi,j,hj,rfl⟩ := lift_walk x
  rw [← step0,LinearMap.add_apply,LinearMap.sub_apply,
    global_walk h hi hj.le,global_walk h hi.le hj.le]
  exact gauge_step₀ h i j

theorem global_step₁ (h : ∀ v, Flat P v) (x : Face n) :
    (globalPot (n := n) (x + dir 1) - globalPot x + periods n true) P = D (x,1) P := by
  obtain ⟨i,hi,j,hj,rfl⟩ := lift_walk x
  rw [← step1,LinearMap.add_apply,LinearMap.sub_apply,
    global_walk h hi.le hj,global_walk h hi.le hj.le]
  exact gauge_step₁ P i j

theorem global_step₂ (h : ∀ v, Flat P v) (x : Face n) :
    (globalPot (n := n) (x + dir 2) - globalPot x - (periods n false + periods n true)) P = D (x,2) P := by
  obtain ⟨i,hi,j,hj,ht⟩ := lift_walk (x + dir 2)
  have hx : x = walk 0 (i+1) (j+1) := add_right_cancel (ht.symm.trans (step2 _ _ _).symm)
  rw [← ht,hx,LinearMap.sub_apply,LinearMap.sub_apply,
    global_walk h hi.le hj.le,global_walk h hi hj]
  exact gauge_step₂ h i j

end Kagome.Jet

namespace Kagome.Jet

/-! Face labels and two independent winding labels. The three edge
directions carry increments X, Y and −X−Y, respectively. -/

abbrev Label (n : ℕ) := Face n ⊕ Bool

variable {n k : ℕ}

def axes {J : Type} (X Y : Action J) (i : Fin 3) : Action J :=
  if i = 0 then X else if i = 1 then Y else -(X+Y)

theorem axes_mem {J : Type} {X Y : Action J} (hx : X ∈ directions J) (hy : Y ∈ directions J)
    (i : Fin 3) : axes X Y i ∈ directions J := by
  unfold axes
  split
  · exact hx
  split
  · exact hy
  exact Submodule.neg_mem _ (Submodule.add_mem _ hx hy)

def periodD (n : ℕ) (b : Bool) : Action (Label n) := D (Sum.inr b)

def wind (n : ℕ) := axes (periodD n false) (periodD n true)

def along (x y : Face n) : Action (Label n) := diff (Sum.inl y) (Sum.inl x)

def step (e : Site n) : Action (Label n) := along e.1 (tip e) + wind n e.2

theorem wind_mem (n : ℕ) (a : Fin 3) : wind n a ∈ directions (Label n) :=
  axes_mem (D_mem _) (D_mem _) a

theorem along_mem (x y : Face n) : along x y ∈ directions (Label n) :=
  diff_mem _ _

theorem step_mem (e : Site n) : step e ∈ directions (Label n) :=
  Submodule.add_mem _ (along_mem _ _) (wind_mem _ _)

def inputs (n : ℕ) : Label n → Action (Site n) := Sum.elim globalPot (periods n)

theorem inputs_mem (n : ℕ) (i : Label n) : inputs n i ∈ directions (Site n) := by
  cases i
  · exact globalPot_mem _
  · exact periods_mem _ _

def encode (n : ℕ) := changeVars (inputs n) (inputs_mem n)
def decode (n : ℕ) := changeVars step (step_mem (n := n))

theorem represents_along (x y : Face n) :
    Represents (encode n) (globalPot y - globalPot x) (along x y) :=
  (Represents.coord (inputs_mem n) (Sum.inl y)).sub (Represents.coord _ (Sum.inl x))

theorem represents_wind (n : ℕ) (a : Fin 3) :
    Represents (encode n) (axes (periods n false) (periods n true) a) (wind n a) := by
  have hx : Represents (encode n) (periods n false) (periodD n false) :=
    Represents.coord (inputs_mem n) (Sum.inr false)
  have hy : Represents (encode n) (periods n true) (periodD n true) :=
    Represents.coord (inputs_mem n) (Sum.inr true)
  unfold wind axes
  split
  · exact hx
  split
  · exact hy
  intro R
  rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,hx.add hy R]

theorem realizes_step {P : Tensor (Site n)} (h : ∀ v, Flat P v) (e : Site n) :
    Realizes (encode n) P e (step e) := by
  refine ⟨globalPot (tip e) - globalPot e.1 + axes (periods n false) (periods n true) e.2,
    Submodule.add_mem _ (Submodule.sub_mem _ (globalPot_mem _) (globalPot_mem _))
      (axes_mem (periods_mem _ _) (periods_mem _ _) _),
    (represents_along _ _).add (represents_wind _ _),?_⟩
  rcases e with ⟨x,a⟩
  fin_cases a
  · exact global_step₀ h x
  · exact global_step₁ h x
  · have g := global_step₂ h x
    rw [sub_eq_add_neg _ (periods n false + periods n true)] at g
    exact g

structure Periodic (k : ℕ) (P : Tensor (Label n)) : Prop where
  pure : Pure k P
  root : D (Sum.inl 0) P = 0
  cap : ∀ e : Site n, Cap (step e) 1 P

theorem encoded {ψ : Wave (Site n)} (h : ∀ v, incidence v ψ = 0) (k : ℕ) :
    Periodic k (encode n (coefficients k ψ)) ∧
    decode n (encode n (coefficients k ψ)) = coefficients k ψ := by
  have hf (v : Vertex n) : Flat (coefficients k ψ) v := coefficients_flat (h v) k
  refine ⟨⟨(coefficients_pure k ψ).change (inputs_mem n),?_,
    fun e => (realizes_step hf e).cap (edge_cap _ _ _)⟩,
    recover (step_mem (n := n)) (change_zero (inputs_mem n)) (realizes_step hf)⟩
  rw [encode,D_change]
  have h₀ : inputs n (Sum.inl 0) = 0 := globalPot_root _
  rw [h₀, LinearMap.zero_apply, map_zero]

theorem Periodic.sub {P Q : Tensor (Label n)} (h : Periodic k P) (g : Periodic k Q) :
    Periodic k (P-Q) :=
  ⟨h.pure.sub g.pure,by rw [map_sub,h.root,g.root,sub_zero],fun e => (h.cap e).sub (g.cap e)⟩

theorem along_add (x y z : Face n) : along x y + along y z = along x z := by
  unfold along diff
  abel

@[simp] theorem along_self (x : Face n) : along x x = 0 := by simp [along,diff]

theorem wind_sum (n : ℕ) : wind n 0 + wind n 1 + wind n 2 = 0 := by
  simp [wind,axes]

end Kagome.Jet

namespace Kagome.Jet

/-! The three directions X,Y,−X−Y detect a homogeneous binary tensor
with total directional degree at least twice the tensor order. -/

variable {J : Type} {A B M : Action J} {a b : ℂ} {k : ℕ} {P : Tensor J}

theorem Leibniz.add (h : Leibniz A M a) (g : Leibniz B M b) : Leibniz (A+B) M (a+b) := by
  intro R
  rw [LinearMap.add_apply,LinearMap.add_apply,h,g,add_smul,map_add]
  abel

theorem Leibniz.sub (h : Leibniz A M a) (g : Leibniz B M b) : Leibniz (A-B) M (a-b) := by
  intro R
  rw [LinearMap.sub_apply,LinearMap.sub_apply,h,g,sub_smul,map_sub]
  abel

theorem Leibniz.neg (h : Leibniz A M a) : Leibniz (-A) M (-a) := by
  intro R
  rw [LinearMap.neg_apply,LinearMap.neg_apply,h,neg_smul,map_neg]
  abel

theorem Leibniz.smul (c : ℂ) (h : Leibniz A M a) : Leibniz (c • A) M (c * a) := by
  intro R
  rw [LinearMap.smul_apply,LinearMap.smul_apply,h,smul_add,map_smul,smul_smul]

theorem Leibniz.mono (h : Leibniz A M a) (hm : Function.Injective M)
    (ha : A ∈ directions J) (hp : Pure k P) (hn : P ≠ 0) :
    order A (M P) = order A P + if a = 0 then 0 else 1 := by
  have ht := (hp.cap ha).top hn
  by_cases hz : a = 0
  · subst a
    exact (ht.mul_flat h hm).eq.trans (by simp)
  · rw [ite_eq_right hz]
    exact (ht.mul_step h hz).eq

theorem variable_rule [DecidableEq J] (i j : J) :
    Leibniz (D i) (variableAt j) (if i = j then 1 else 0) :=
  D_mulForm i (fun x => if x = j then 1 else 0)

theorem iter_D (i : J) (k : ℕ) (P : Tensor J) (m : Multiset J) :
    (D i ^ k) P m = P (Multiset.replicate k i + m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,D_apply,ih,Multiset.replicate_succ,
      Multiset.cons_add,Multiset.add_cons]

def ternary (P : Tensor Bool) :=
  order (D false) P + order (D true) P + order (-(D false + D true)) P

theorem ternary_add {R : Tensor Bool} (hp : Pure k R) (hn : R ≠ 0) (i : Bool) :
    ternary (variableAt i R) = ternary R + 2 := by
  have h₁ := variable_rule false i
  have h₂ := variable_rule true i
  have h₃ := (h₁.add h₂).neg
  have hmem := Submodule.neg_mem _ (Submodule.add_mem _ (D_mem false) (D_mem true))
  unfold ternary
  have hi := variableAt_inj i
  rw [h₁.mono hi (D_mem _) hp hn,h₂.mono hi (D_mem _) hp hn,h₃.mono hi hmem hp hn]
  cases i <;> simp <;> omega

theorem one_label {R : Tensor Bool} (hp : Pure k R) {i : Bool}
    (ht : order (D i) R < k) {m : Multiset Bool} (hm : R m ≠ 0) : (!i) ∈ m := by
  by_contra he
  have h : ∀ a ∈ m, a = i := by
    intro a ha
    cases a <;> cases i <;> simp_all only [Bool.not_true,Bool.not_false] <;> tauto
  have ht' := (hp.cap_D i).exact.pow_zero ht
  apply hm
  have hv := congrFun ht' 0
  rw [iter_D,add_zero,← hp m hm,← Multiset.eq_replicate_card.mpr h] at hv
  exact hv

theorem ternary_bound {R : Tensor Bool} (hp : Pure k R) (hn : R ≠ 0) :
    2 * k ≤ ternary R := by
  induction k generalizing R with
  | zero => omega
  | succ k ih =>
    by_cases h : ∃ i : Bool, order (D i) R < k+1
    · obtain ⟨i,ht⟩ := h
      have he : variableAt (!i) (divide (!i) R) = R :=
        variable_divide _ fun _ hm => one_label hp ht hm
      have hne : divide (!i) R ≠ 0 := fun g => hn (by rw [← he,g,map_zero])
      have h₁ := hp.divide (!i)
      have h₂ := ternary_add h₁ hne (!i)
      rw [he] at h₂
      have h₃ := ih h₁ hne
      omega
    · push Not at h
      unfold ternary
      have := h true
      have := h false
      omega

end Kagome.Jet

namespace Kagome.Jet

/-! Maximal winding derivatives and their surviving face tensor. -/

variable {J : Type} {P : Tensor J} {m : Multiset J} {k n : ℕ}

def sectionAt (m : Multiset J) : Action J where
  toFun P t := P (t+m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem section_apply (m : Multiset J) (P : Tensor J) (t : Multiset J) :
    sectionAt m P t = P (t+m) := rfl

@[simp] theorem section_nil (P : Tensor J) : sectionAt 0 P = P := by ext; simp

theorem section_comm {A : Action J} (h : A ∈ directions J) (m : Multiset J) :
    Commute A (sectionAt m) := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨i,rfl⟩ := h
    show D i * sectionAt m = sectionAt m * D i
    ext R t
    simp
  | zero => exact Commute.zero_left _
  | add _ _ _ _ ih jh => exact ih.add_left jh
  | smul c T _ ih =>
    show c • T * _ = _ * (c • T)
    rw [smul_mul_assoc,mul_smul_comm,ih.eq]

theorem Pure.sectionAt (hp : Pure k P) (m : Multiset J) :
    Pure (k-m.card) (Jet.sectionAt m P) := by
  intro t h
  have he := hp (t+m) h
  rw [Multiset.card_add] at he
  omega

theorem Pure.section_le (hp : Pure k P) (h : Jet.sectionAt m P ≠ 0) : m.card ≤ k := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp h
  have he := hp (t+m) ht
  rw [Multiset.card_add] at he
  omega

def takeWind (n : ℕ) (t : Multiset Bool) : Action (Label n) :=
  sectionAt (t.map Sum.inr)

def Free (Q : Tensor (Label n)) : Prop := ∀ b, periodD n b Q = 0

structure Leading (Q : Tensor (Label n)) (t : Multiset Bool) : Prop where
  ne : takeWind n t Q ≠ 0
  free : Free (takeWind n t Q)

variable {Q : Tensor (Label n)} {t : Multiset Bool}

theorem takeWind_le (hp : Pure k Q) (h : takeWind n t Q ≠ 0) : t.card ≤ k := by
  simpa only [Multiset.card_map] using hp.section_le (m := t.map Sum.inr) h

theorem leading_exists (hp : Pure k Q) (hn : Q ≠ 0) : ∃ t, Leading Q t := by
  let s := (range (k+1)).filter fun m => ∃ t : Multiset Bool, t.card = m ∧ takeWind n t Q ≠ 0
  have h₀ : takeWind n 0 Q ≠ 0 := by simpa [takeWind]
  have hne : s.Nonempty := ⟨0,mem_filter.mpr
    ⟨mem_range.mpr (by omega),0,rfl,h₀⟩⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image s id hne
  obtain ⟨t,rfl,ht⟩ := (mem_filter.mp hm).2
  refine ⟨t,ht,?_⟩
  intro b
  by_contra h
  have hb : takeWind n (b ::ₘ t) Q ≠ 0 := by
    rw [show takeWind n (b ::ₘ t) Q = periodD n b (takeWind n t Q) from ?_]
    · exact h
    funext r
    simp [takeWind,periodD]
  have a := takeWind_le hp hb
  have g := hmax _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),b ::ₘ t,rfl,hb⟩)
  simp at g

theorem ternary_section (hp : Pure k Q) (h : takeWind n t Q ≠ 0) :
    2 * t.card ≤ order (wind n 0) Q + order (wind n 1) Q + order (wind n 2) Q := by
  obtain ⟨m,hm⟩ := Function.ne_iff.mp h
  let f : Bool → Label n := Sum.inr
  let L : Tensor (Label n) →ₗ[ℂ] Tensor Bool := (pull f).comp (sectionAt m)
  have hne : L Q t ≠ 0 := by
    change Q (t.map f + m) ≠ 0
    rw [add_comm]
    exact hm
  have he : t.card + m.card = k := by
    simpa only [Multiset.card_add, Multiset.card_map] using hp (t.map f + m) hne
  have hl : Pure t.card (L Q) := by
    have r := (hp.sectionAt m).pull f
    rw [show k - m.card = t.card by omega] at r
    exact r
  have repr (b : Bool) : Represents L (periodD n b) (D b) := by
    intro R
    change D b (pull f (sectionAt m R)) = pull f (sectionAt m (D (f b) R))
    rw [← pull_D,← mul_apply_eq_comp,(section_comm (D_mem _) m).eq,mul_apply_eq_comp]
  have h₂ : Represents L (wind n 2) (-(D false + D true)) := by
    intro R
    change (-(D false + D true)) (L R) = L ((-(periodD n false + periodD n true)) R)
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,(repr false).add (repr true) R]
  have goal := ternary_bound hl (fun g => hne (by rw [g];rfl))
  exact goal.trans (Nat.add_le_add
    (Nat.add_le_add
      ((repr false).cap (hp.cap (wind_mem n 0)).exact).order_le
      ((repr true).cap (hp.cap (wind_mem n 1)).exact).order_le)
    (h₂.cap (hp.cap (wind_mem n 2)).exact).order_le)

end Kagome.Jet

namespace Kagome.Jet

/-! Paths on the triangular lattice, retaining arbitrary winding increments. -/

variable {n k : ℕ} {x y z : Face n} {A B : Action (Label n)} {P : Tensor (Label n)}

def harmonic (n : ℕ) := Submodule.span ℂ (Set.range (periodD n))

theorem period_mem (n : ℕ) (b : Bool) : periodD n b ∈ harmonic n :=
  Submodule.subset_span (Set.mem_range_self _)

theorem wind_harmonic (n : ℕ) (i : Fin 3) : wind n i ∈ harmonic n := by
  unfold wind axes
  split
  · exact period_mem _ _
  split
  · exact period_mem _ _
  exact Submodule.neg_mem _ (Submodule.add_mem _ (period_mem _ _) (period_mem _ _))

theorem harmonic_dirs (n : ℕ) : harmonic n ≤ directions (Label n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact D_mem _

theorem harmonic_free (h : A ∈ harmonic n) (hp : Free P) : A P = 0 := by
  induction h using Submodule.span_induction with
  | mem A h => obtain ⟨b,rfl⟩ := h; exact hp b
  | zero => rfl
  | add _ _ _ _ hi hj => rw [LinearMap.add_apply,hi,hj,add_zero]
  | smul _ _ _ hi => rw [LinearMap.smul_apply,hi,smul_zero]

theorem harmonic_leibniz (h : A ∈ harmonic n) (x : Face n) :
    Leibniz A (variableAt (Sum.inl x)) 0 := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨b,rfl⟩ := h
    exact variable_rule (Sum.inr b) (Sum.inl x)
  | zero => intro R; simp
  | add _ _ _ _ hi hj => simpa using hi.add hj
  | smul a _ _ hi => simpa using hi.smul a

def Transit (x y : Face n) (A : Action (Label n)) : Prop := A - along x y ∈ harmonic n

theorem Transit.direct (x y : Face n) : Transit x y (along x y) := by simp [Transit]

theorem Transit.zero (x : Face n) : Transit x x 0 := by simp [Transit]

theorem Transit.step (e : Site n) : Transit e.1 (tip e) (Jet.step e) := by
  rw [Transit, Jet.step, add_sub_cancel_left]
  exact wind_harmonic _ _

theorem Transit.mem (h : Transit x y A) : A ∈ directions (Label n) := by
  have t := Submodule.add_mem _ (harmonic_dirs n h) (along_mem x y)
  rwa [sub_add_cancel] at t

theorem Transit.add (h : Transit x y A) (g : Transit y z B) : Transit x z (A+B) := by
  rw [Transit,← along_add x y z,add_sub_add_comm]
  exact Submodule.add_mem _ h g

theorem Transit.neg (h : Transit x y A) : Transit y x (-A) := by
  rw [Transit,show -A - along y x = -(A - along x y) by unfold along diff; abel]
  exact Submodule.neg_mem _ h

theorem Transit.free (h : Transit x y A) (hp : Free P) : A P = along x y P :=
  sub_eq_zero.mp (harmonic_free h hp)

theorem Transit.leibniz (h : Transit x y A) (a : Face n) :
    Leibniz A (variableAt (Sum.inl a))
      ((if y = a then 1 else 0) - (if x = a then 1 else 0)) := by
  have hh := (harmonic_leibniz h a).add
    ((variable_rule (Sum.inl y) (Sum.inl a)).sub (variable_rule (Sum.inl x) (Sum.inl a)))
  have he : A - along x y + (D (Sum.inl y) - D (Sum.inl x)) = A := sub_add_cancel _ _
  simpa only [he,zero_add,Sum.inl.injEq] using hh

theorem crossOrder {i : Face n} (h : Transit x y A) (hp : Pure k P) (hn : P ≠ 0) :
    order A (variableAt (Sum.inl i) P) =
      order A P + if (x = i ↔ y = i) then 0 else 1 := by
  rw [(h.leibniz i).mono (variableAt_inj _) h.mem hp hn]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx,hy]

theorem transit_bound (hp : Pure k P) (x y : Face n) :
    ∃ d, ∃ A, Transit x y A ∧ Cap A d P :=
  ⟨k,_,Transit.direct x y,hp.cap (along_mem _ _)⟩

end Kagome.Jet

namespace Kagome.Jet

/-! Select a minimal face support without removing the two periods. -/

variable {n k : ℕ} {P : Tensor (Label n)} {T : Finset (Label n)} {x y : Face n}
  {A : Action (Label n)}

def base (n : ℕ) : Finset (Label n) := {Sum.inl 0,Sum.inr false,Sum.inr true}

def marks (T : Finset (Label n)) : Finset (Face n) :=
  univ.filter fun x => Sum.inl x ∈ T ∧ x ≠ 0

theorem marks_mem : x ∈ marks T ↔ Sum.inl x ∈ T ∧ x ≠ 0 := by simp [marks]

theorem marks_set (T : Finset (Label n)) : (marks T).image Sum.inl = T \ base n := by
  ext a
  cases a with
  | inl x => simp [marks,base]
  | inr b => cases b <;> simp [base]

def mask (T : Finset (Label n)) (x : Label n) : Label n :=
  if x ∈ T then x else Sum.inl 0

theorem mask_eq {i : Label n} (h : i ∈ T) : mask T i = i := ite_eq_left h

theorem root_mem (h : base n ⊆ T) : Sum.inl 0 ∈ T := h (by simp [base])

theorem wind_mem_base (h : base n ⊆ T) (b : Bool) : Sum.inr b ∈ T :=
  h (by cases b <;> simp [base])

theorem mask_ne (h : restrictTo T P ≠ 0) : pull (mask T) P ≠ 0 := by
  intro hz
  have he : mask T ∘ (Subtype.val : ↥T → Label n) = Subtype.val :=
    funext fun i => mask_eq i.property
  apply h
  rw [restrictTo,← he,← pull_comp,hz,map_zero]

theorem mask_root (h : base n ⊆ T) (hp : D (Sum.inl 0) P = 0) :
    D (Sum.inl 0) (pull (mask T) P) = 0 := by
  rw [← pull_D,mask_eq (root_mem h),hp,map_zero]

theorem mask_support (hp : D (Sum.inl 0) P = 0)
    {m : Multiset (Label n)} (hm : pull (mask T) P m ≠ 0) :
    Inside T m := by
  intro i hi
  by_contra hn
  have he : mask T i = Sum.inl 0 := ite_eq_right hn
  have hr : D i (pull (mask T) P) = 0 := by rw [← pull_D,he,hp,map_zero]
  exact root_away hr hm hi

theorem mask_essential (hp : D (Sum.inl 0) P = 0)
    (he : Essential (required (base n) T) (restrictTo T P)) :
    Essential (T \ base n) (pull (mask T) P) := by
  intro m hm a ha
  obtain ⟨t,rfl⟩ := (mask_support hp hm).lift
  have ht : restrictTo T P t ≠ 0 := by
    have heq : mask T ∘ (Subtype.val : ↥T → Label n) = Subtype.val :=
      funext fun i => mask_eq i.property
    rw [pull_apply,Multiset.map_map,heq] at hm
    exact hm
  let i : ↥T := ⟨a,(mem_sdiff.mp ha).1⟩
  have hi : i ∈ required (base n) T :=
    mem_filter.mpr ⟨mem_attach _ i,(mem_sdiff.mp ha).2⟩
  exact Multiset.mem_map.mpr ⟨i,he t ht i hi,rfl⟩

theorem mask_harmonic (h : base n ⊆ T) (ha : A ∈ harmonic n) :
    Represents (pull (mask T)) A A := by
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨b,rfl⟩ := ha
    intro Q
    rw [periodD,← pull_D,mask_eq (wind_mem_base h b)]
  | zero => exact Represents.zero _
  | add _ _ _ _ hi hj => exact hi.add hj
  | smul a _ _ hi => exact hi.smul a

theorem mask_transit (h : base n ⊆ T) (ha : Transit x y A)
    (hx : Sum.inl x ∈ T) (hy : Sum.inl y ∈ T) :
    Represents (pull (mask T)) A A := by
  have h₁ : Represents (pull (mask T)) (along x y) (along x y) := by
    intro Q
    rw [along,← pull_diff,mask_eq hx,mask_eq hy]
  simpa only [sub_add_cancel] using (mask_harmonic h ha).add h₁

structure Minimal (k : ℕ) (T : Finset (Label n)) (P : Tensor (Label n)) : Prop where
  per : Periodic k P
  incl : base n ⊆ T
  ne : restrictTo T P ≠ 0
  essential : Essential (required (base n) T) (restrictTo T P)

theorem Minimal.ess (h : Minimal k T P) :
    Essential ((marks T).image Sum.inl) (pull (mask T) P) := by
  rw [marks_set]
  exact mask_essential h.per.root h.essential

theorem Minimal.cap (h : Minimal k T P) (ha : A ∈ harmonic n)
    {d : ℕ} (hc : Cap A d P) : Cap A d (pull (mask T) P) :=
  (mask_harmonic h.incl ha).cap hc

end Kagome.Jet

namespace Kagome.Jet

/-! All transfers between distinct marked faces lose two degrees when
the forced product of variables is removed. Pure period directions lose none. -/

variable {n k : ℕ} {x y : Face n} {S : Finset (Face n)} {P Q R : Tensor (Label n)}
  {A : Action (Label n)} {T : Finset (Label n)}

def fee (S : Finset (Face n)) (x y : Face n) :=
  ∑ i ∈ S, if (x = i ↔ y = i) then 0 else 1

theorem fee_two (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : fee S x y = 2 := by
  have h : ({x,y} : Finset (Face n)) ⊆ S := by exact insert_subset hx (singleton_subset_iff.mpr hy)
  calc
    _ = ∑ i ∈ ({x,y} : Finset (Face n)), if (x = i ↔ y = i) then 0 else 1 := by
      symm
      refine sum_subset h ?_
      intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      simp [Ne.symm hi.1,Ne.symm hi.2]
    _ = _ := by simp [hne, hne.symm]

theorem remove_factors (hp : Pure k Q) (hne : Q ≠ 0)
    (he : Essential (S.image Sum.inl) Q) :
    ∃ R : Tensor (Label n), Pure (k-S.card) R ∧ R ≠ 0 ∧
      ∀ x y A, Transit x y A → order A Q = order A R + fee S x y := by
  induction S using Finset.induction_on generalizing k Q with
  | empty => exact ⟨Q,hp,hne,by simp [fee]⟩
  | @insert i S hi ih =>
    rw [image_insert] at he
    have hmu : variableAt (Sum.inl i) (divide (Sum.inl i) Q) = Q :=
      variable_divide _ fun m hm => he m hm _ (mem_insert_self _ _)
    have hq := divide_ne he hne
    cases k with
    | zero =>
      have hz := hp.D_zero (i := Sum.inl i)
      exact (hq (by funext m; rw [divide_apply,← D_apply (Sum.inl i) Q,hz]; simp)).elim
    | succ k =>
      have h₁ := hp.divide (Sum.inl i)
      obtain ⟨R,hr,hn,ht⟩ := ih h₁ hq (he.tail (by simp [hi]))
      rw [card_insert_of_notMem hi,Nat.succ_sub_succ_eq_sub]
      refine ⟨R,hr,hn,?_⟩
      intro x y A ha
      rw [← hmu,crossOrder ha h₁ hq,ht x y A ha,fee,fee,sum_insert hi]
      omega

def Discount (S : Finset (Face n)) (P R : Tensor (Label n)) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → ∀ ⦃A d⦄, Transit x y A → Cap A d P →
    order A R + 2 ≤ d

structure Reduced (k : ℕ) (T : Finset (Label n)) (P R : Tensor (Label n)) : Prop where
  minimal : Minimal k T P
  pure : Pure (k-(marks T).card) R
  nonzero : R ≠ 0
  cost : Discount (marks T) P R
  periods : ∀ i, order (wind n i) (pull (mask T) P) = order (wind n i) R

theorem Minimal.reduce (h : Minimal k T P) : ∃ R, Reduced k T P R := by
  obtain ⟨R,hr,hn,ht⟩ :=
    remove_factors (h.per.pure.pull (mask T)) (mask_ne h.ne) h.ess
  refine ⟨R,h,hr,hn,?_,?_⟩
  · intro x y hx hy hne A d ha hc
    have b := ((mask_transit h.incl ha (marks_mem.mp hx).1 (marks_mem.mp hy).1).cap hc).order_le
    rwa [ht x y A ha,fee_two hx hy hne] at b
  · intro i
    have ha : Transit (0 : Face n) 0 (wind n i) := by
      rw [Transit,along_self,sub_zero]
      exact wind_harmonic _ _
    rw [ht _ _ _ ha]
    simp [fee]

def Independent (S : Finset (Face n)) : Prop :=
  ∀ (e : Site n), e.1 ∈ S → tip e ∉ S

theorem Reduced.independent (h : Reduced k T P R) : Independent (marks T) := by
  intro e h₁ h₂
  have hne : e.1 ≠ tip e := fun g => color_ne e (congrArg color g.symm)
  have := h.cost h₁ h₂ hne (Transit.step e) (h.minimal.per.cap e)
  omega

theorem Reduced.total (h : Reduced k T P R) {t : Multiset Bool}
    (ht : Leading (pull (mask T) P) t) :
    2 * t.card ≤ order (wind n 0) R + order (wind n 1) R + order (wind n 2) R := by
  rw [← h.periods,← h.periods,← h.periods]
  exact ternary_section (h.minimal.per.pure.pull _) ht.ne

end Kagome.Jet
