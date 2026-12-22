module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Int.Interval
public import Kagome.Winding
public import Kagome.FiniteSpectra

/-!
# Local tests for a crystal

Introduce the periodic distance, local events and separated tests. A
short-shell argument assigns the six vertices needed to charge a crossing
of a cut, and detects spare vertices when the crossing is irregular.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! Periodic max distance and square windows. -/

variable {n r t : ℕ} {x y z : Face n}

def gapCoord (a b : Coord n) := (b-a).valMinAbs.natAbs

def rho (x y : Face n) := max (gapCoord x.1 y.1) (gapCoord x.2 y.2)

def box (x : Face n) (r : ℕ) := univ.filter fun y => rho x y ≤ r

@[simp] theorem box_mem : y ∈ box x r ↔ rho x y ≤ r := by simp [box]

theorem gap_symm (a b : Coord n) : gapCoord a b = gapCoord b a := by
  rw [gapCoord,gapCoord,← neg_sub,ZMod.natAbs_valMinAbs_neg]

theorem gap_tri (a b c : Coord n) : gapCoord a c ≤ gapCoord a b + gapCoord b c := by
  simpa only [gapCoord,show b-a+(c-b) = c-a by abel] using
    (ZMod.natAbs_valMinAbs_add_le (b-a) (c-b)).trans (Int.natAbs_add_le _ _)

@[simp] theorem rho_self (x : Face n) : rho x x = 0 := by
  simp [rho,gapCoord,ZMod.valMinAbs_zero]

theorem rho_symm (x y : Face n) : rho x y = rho y x := by
  rw [rho,rho,gap_symm x.1,gap_symm x.2]

theorem rho_tri (x y z : Face n) : rho x z ≤ rho x y + rho y z := by
  have := gap_tri x.1 y.1 z.1
  have := gap_tri x.2 y.2 z.2
  unfold rho
  omega

theorem near (hx : rho x y ≤ r) (hy : rho y z ≤ t) : rho x z ≤ r+t :=
  (rho_tri x y z).trans (Nat.add_le_add hx hy)

theorem rho_half (x y : Face n) : rho x y ≤ side n / 2 :=
  max_le (ZMod.natAbs_valMinAbs_le _) (ZMod.natAbs_valMinAbs_le _)

@[simp] theorem rho_shift (x y z : Face n) : rho (x+z) (y+z) = rho x y := by
  simp [rho,gapCoord]

theorem rho_translate (x y z : Face n) : rho (z+x) (z+y) = rho x y := by
  rw [add_comm z,add_comm z,rho_shift]

theorem rho_add (x y : Face n) : rho x (x+y) = rho 0 y := by
  simpa using rho_translate (0 : Face n) y x

theorem rho_sub (x y : Face n) : rho x (x-y) = rho 0 y := by
  rw [rho_symm,← rho_shift _ _ y,sub_add_cancel,rho_add]

theorem rho_dir (n : ℕ) (v : Fin 3) : rho (0 : Face n) (dir v) = 1 := by
  have h : (1 : Coord n).valMinAbs = 1 := by
    simpa using (ZMod.valMinAbs_natCast_of_le_half (a := 1) (n := side n)
      (by unfold side; omega))
  fin_cases v <;> simp [dir,rho,gapCoord,ZMod.valMinAbs_zero,ZMod.natAbs_valMinAbs_neg,h]

@[simp] theorem rho_step (x : Face n) (v : Fin 3) : rho x (x+dir v) = 1 := by
  rw [rho_add,rho_dir]

@[simp] theorem rho_back (x : Face n) (v : Fin 3) : rho x (x-dir v) = 1 := by
  rw [rho_sub,rho_dir]

@[simp] theorem rho_tip (e : Site n) : rho e.1 (tip e) = 1 := rho_step _ _

theorem rho_cell (v : Vertex n) (i : Fin 3) : rho v.1 (tri v i).1 ≤ 1 := by
  rcases v with ⟨x,b⟩
  cases b <;> fin_cases i <;> simp [tri]

def offset (x : Face n) (w : ℤ × ℤ) := x + ((w.1 : Coord n), (w.2 : Coord n))

def relative (x y : Face n) : ℤ × ℤ :=
  ((y.1-x.1).valMinAbs,(y.2-x.2).valMinAbs)

@[simp] theorem offset_relative (x y : Face n) : offset x (relative x y) = y := by
  simp [offset,relative,ZMod.coe_valMinAbs,Prod.ext_iff]

theorem relative_le (hx : rho x y ≤ r) :
    (relative x y).1.natAbs ≤ r ∧ (relative x y).2.natAbs ≤ r := max_le_iff.mp hx

theorem box_bound (x : Face n) (r : ℕ) : (box x r).card ≤ (2*r+1)^2 := by
  let u := Icc (-(r:ℤ)) (r:ℤ)
  have hu : u.card = 2*r+1 := by unfold u; rw [Int.card_Icc]; omega
  have h : box x r ⊆ (u ×ˢ u).image (offset x) := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := relative_le (box_mem.mp hy)
    exact mem_image.mpr ⟨relative x y,mem_product.mpr
      ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,offset_relative _ _⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (by rw [card_product,hu,sq]))

def axial (x : Face n) (i : ℕ) : Face n := x + ((i : Coord n),0)

theorem rho_axial (x : Face n) {i : ℕ} (hi : i ≤ side n / 2) : rho x (axial x i) = i := by
  rw [axial,rho_add,rho]
  simp [gapCoord,ZMod.valMinAbs_natCast_of_le_half hi,ZMod.valMinAbs_zero]

theorem sum_translate {R : Type*} [AddCommMonoid R] (f : Face n → R) (y : Face n) :
    ∑ x, f (x+y) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight y) f

end Kagome.Gap

namespace Kagome.Gap

/-! Transport along coordinate steps inside one square. -/

variable {n r : ℕ} {x y : Face n}

theorem abs_coord (n : ℕ) (i : ℤ) : (i : Coord n).valMinAbs.natAbs ≤ i.natAbs := by
  have h (k : ℕ) : (k : Coord n).valMinAbs.natAbs ≤ k := by
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  rcases i.natAbs_eq with he|he
  · conv_lhs => rw [he,Int.cast_natCast]
    exact h _
  · conv_lhs => rw [he,Int.cast_neg,ZMod.natAbs_valMinAbs_neg,Int.cast_natCast]
    exact h _

theorem offset_le (x : Face n) {i j : ℤ} (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) :
    rho x (offset x (i,j)) ≤ r := by
  rw [offset,rho_add,rho]
  simp only [gapCoord,Prod.fst_zero,Prod.snd_zero,sub_zero]
  exact max_le ((abs_coord _ _).trans hi) ((abs_coord _ _).trans hj)

theorem int_steps {P : ℤ → Prop} (h₀ : P 0)
    (h : ∀ i : ℤ, i.natAbs ≤ r → (i+1).natAbs ≤ r → (P i ↔ P (i+1)))
    (i : ℤ) (hi : i.natAbs ≤ r) : P i := by
  have hp (m : ℕ) (hm : m ≤ r) : P (m:ℤ) ∧ P (-(m:ℤ)) := by
    induction m with
    | zero => simpa using h₀
    | succ m ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have ht := h (-(m:ℤ)-1) (by omega) (by omega)
      rw [sub_add_cancel] at ht
      rw [Nat.cast_succ,neg_add]
      exact ⟨(h _ (by omega) (by omega)).mp ha, by convert ht.mpr hb using 1; omega⟩
  rcases i.natAbs_eq with g|g
  · exact (congrArg P g).mpr (hp _ hi).1
  · exact (congrArg P g).mpr (hp _ hi).2

theorem propagate {P : Face n → Prop} (h₀ : P x)
    (h : ∀ z v, rho x z ≤ r → rho x (z+dir v) ≤ r → (P z ↔ P (z+dir v)))
    (hy : rho x y ≤ r) : P y := by
  have ht (i : ℤ) (hi : i.natAbs ≤ r) : P (offset x (i,0)) := by
    refine int_steps (P := fun k => P (offset x (k,0))) ?_ ?_ i hi
    · rw [offset,Int.cast_zero,show ((0:Coord n),(0:Coord n)) = 0 from rfl,add_zero]; exact h₀
    intro k hk hl
    have eq : offset x (k+1,0) = offset x (k,0) + dir 0 := by simp [offset,dir,add_assoc]
    rw [eq]
    exact h _ _ (offset_le _ hk (by simp)) (eq ▸ offset_le _ hl (by simp))
  have hu (i j : ℤ) (hi : i.natAbs ≤ r) (hj : j.natAbs ≤ r) : P (offset x (i,j)) := by
    refine int_steps (P := fun k => P (offset x (i,k))) (ht _ hi) ?_ j hj
    intro k hk hl
    have eq : offset x (i,k+1) + dir 1 = offset x (i,k) := by
      simp [offset,dir,add_assoc]
    symm
    rw [← eq]
    exact h _ _ (offset_le _ hi hl) (eq.symm ▸ offset_le _ hi hk)
  obtain ⟨hi,hj⟩ := relative_le hy
  have hb := hu _ _ hi hj
  rw [Prod.mk.eta,offset_relative] at hb
  exact hb

theorem sum_box {R : Type*} [AddCommMonoid R] (r : ℕ) (f : Face n → R) :
    ∑ x, ∑ y ∈ box x r, f y = ∑ y, (box y r).card • f y := by
  simp only [box,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_const,sum_filter]
  exact sum_congr rfl (fun x _ => by rw [rho_symm])

theorem sum_box_le (r : ℕ) {f : Face n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x, ∑ y ∈ box x r, f y ≤ (2*(r:ℝ)+1)^2 * ∑ y, f y := by
  rw [sum_box,mul_sum]
  apply sum_le_sum
  intro y _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast box_bound y r) (hf _)

end Kagome.Gap

namespace Kagome.Gap

/-! The classical tests use only the six incident sites of a face.
A two-colour test needs one particle and forbids both other edge types
in a small neighbourhood. -/

variable {n r t : ℕ} {s : Finset (Site n)} {x y z : Face n} {e : Site n} {a b : Color}

def Incident (x : Face n) (e : Site n) := e.1 = x ∨ tip e = x

def Hit (s : Finset (Site n)) (x : Face n) := ∃ e ∈ s, Incident x e

def Pass (s : Finset (Site n)) (a : Color) (x : Face n) : Prop :=
  (∀ e ∈ s, Incident x e → touches a e) ∧ (color x = a → ∃! e, e ∈ s ∧ Incident x e)

def Good (s : Finset (Site n)) (a : Color) (x : Face n) (r : ℕ) :=
  ∀ y, rho x y ≤ r → Pass s a y

def Bad (x : Face n) (r : ℕ) (s : Finset (Site n)) := ∀ a, ¬ Good s a x r

def Common (a b : Color) (e : Site n) := touches a e ∧ touches b e

def Probe (z : Face n) (a b : Color) (s : Finset (Site n)) :=
  Hit s z ∧ ∀ e ∈ s, rho z e.1 ≤ 2 → Common a b e

theorem Incident.near (h : Incident x e) : rho x e.1 ≤ 1 := by
  rcases h with rfl|rfl
  · simp
  · rw [rho_symm,rho_tip]

theorem Incident.tip_near (h : Incident x e) : rho x (tip e) ≤ 1 := by
  rcases h with rfl|rfl <;> simp

theorem Incident.rim (h : Incident x e) : ∃ c, Kagome.rim x c = e := by
  obtain ⟨y,v⟩ := e
  rcases h with rfl|rfl
  · exact ⟨(false,v),rfl⟩
  · exact ⟨(true,v),by simp [Kagome.rim,tip]⟩

theorem rim_incident (x : Face n) (c : Choice) : Incident x (rim x c) := by
  obtain ⟨b,v⟩ := c
  cases b <;> simp [Incident,rim,tip]

theorem Incident.touches (h : Incident x e) (hx : color x = a) : Kagome.touches a e := by
  rcases h with rfl|rfl
  · exact .inl hx
  · exact .inr hx

theorem Incident.owner (h : Incident x e) (hx : color x = a) : Kagome.owner a e = x := by
  rcases h with rfl|rfl
  · exact ite_eq_left hx
  · exact ite_eq_right (fun g => color_ne e (hx.trans g.symm))

theorem incident_owner (a : Color) (e : Site n) : Incident (owner a e) e := by
  unfold owner
  split <;> simp [Incident]

theorem Fits_pass (h : Fits a s) (x : Face n) : Pass s a x := by
  refine ⟨fun e he _ => h.2.1 e he,?_⟩
  intro hx
  have hm : x ∈ s.image (owner a) := by rw [h.2.2];exact mem_palette.mpr hx
  obtain ⟨e,he,hx'⟩ := mem_image.mp hm
  exact ⟨e,⟨he,hx' ▸ incident_owner a e⟩,fun f hf => h.unique hf.1 he
    ((hf.2.owner hx).trans hx'.symm)⟩

theorem Pass.hit (h : Pass s a x) (hx : color x = a) : Hit s x :=
  (h.2 hx).exists

theorem Good.mono (h : Good s a x r) (ht : t ≤ r) : Good s a x t :=
  fun y hy => h y (hy.trans ht)

theorem Good.move (h : Good s a x r) (ht : rho x y + t ≤ r) : Good s a y t :=
  fun z hz => h _ ((rho_tri x y z).trans ((Nat.add_le_add_left hz _).trans ht))

theorem Good.particle (h : Good s a x r) (he : e ∈ s) (hx : rho x e.1 ≤ r) : touches a e :=
  (h _ hx).1 e he (.inl rfl)

theorem probe_of_good (ha : Good s a x r) (hb : Good s b x r)
    (hz : color z = a) (ht : rho x z + 2 ≤ r) : Probe z a b s := by
  refine ⟨(ha z (by omega)).hit hz,?_⟩
  intro e he h
  have he' := (rho_tri x z e.1).trans ((Nat.add_le_add_left h _).trans ht)
  exact ⟨ha.particle he he',hb.particle he he'⟩

theorem Common.third (h : Common a b e) (hne : a ≠ b) {c : Color} (hc : touches c e) :
    c = a ∨ c = b := by
  rcases h with ⟨ha,hb⟩
  unfold touches at *
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> grind

theorem Probe.excludes (h : Probe z a b s) (hne : a ≠ b) {c : Color}
    (hc : Pass s c z) : c = a ∨ c = b := by
  obtain ⟨e,he,hi⟩ := h.1
  exact (h.2 e he (hi.near.trans (by decide))).third hne (hc.1 e he hi)

theorem nearby_color (x : Face n) (a : Color) : ∃ z, rho x z ≤ 1 ∧ color z = a := by
  obtain ⟨i,hi⟩ := tri_color (x,false) a
  exact ⟨_,rho_cell (x,false) i,hi⟩

end Kagome.Gap

namespace Kagome.Gap

/-! Locality of conditioning on exterior occupations.
Freezing an exterior event commutes with a local annihilator. -/

variable {X : Type} [Fintype X] [DecidableEq X] {Y Z : Event X} {e : X}

def Blind (Y : Event X) (e : X) : Prop := ∀ s, Y (insert e s) ↔ Y s

omit [Fintype X] in
theorem Blind.ann (h : Blind Y e) (ψ : Wave X) :
    Kagome.ann e (select Y ψ) = select Y (Kagome.ann e ψ) := by
  apply PiLp.ext
  intro s
  by_cases he : e ∈ s <;> simp [ann_apply,select_apply,he,h s]

theorem ann_mass (ψ : Wave X) (e : X) :
    ‖ann e ψ‖^2 = weight ψ (fun s => e ∈ s) := by
  have h : inner ℂ ψ (occ e ψ) = inner ℂ (ann e ψ) (ann e ψ) := by
    rw [occ,cre,mul_apply_eq_comp,LinearMap.adjoint_inner_right]
  have hh : occ e = select (fun s => e ∈ s) := by
    ext φ s
    by_cases he : e ∈ s <;> simp [select_apply,occ_apply,he]
  rw [← ray_select,← hh,rayleigh,h,inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem ann_bound (ψ : Wave X) (h : ∀ s, Y s → e ∉ s) :
    ‖ann e ψ‖^2 ≤ ‖ψ‖^2 - weight ψ Y := by
  rw [ann_mass,wave_mass,le_sub_iff_add_le,weight,weight,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases g : Y s
  · simp [g,h s g]
  · by_cases he : e ∈ s <;> simp [g,he]

variable {n r : ℕ} {x z : Face n} {i : Site n} {a b : Color}

def Outside (x : Face n) (r : ℕ) (Y : Event (Site n)) : Prop :=
  ∀ e : Site n, rho x e.1 ≤ r → Blind Y e

theorem Outside.and {A B : Event (Site n)} (ha : Outside x r A) (hb : Outside x r B) :
    Outside x r (fun s => A s ∧ B s) :=
  fun e he s => and_congr (ha e he s) (hb e he s)

theorem pass_congr {s t : Finset (Site n)}
    (h : ∀ e, Incident z e → (e ∈ s ↔ e ∈ t)) : Pass s a z ↔ Pass t a z := by
  have g : ∀ e, (e ∈ s ∧ Incident z e) ↔ (e ∈ t ∧ Incident z e) := by
    intro e
    by_cases he : Incident z e
    · rw [h e he]
    · simp [he]
  have he : (fun e => e ∈ s ∧ Incident z e) = (fun e => e ∈ t ∧ Incident z e) :=
    funext fun e => propext (g e)
  unfold Pass
  rw [he]
  exact and_congr (forall_congr' fun e => by
    by_cases hi : Incident z e
    · rw [h _ hi]
    · simp [hi]) Iff.rfl

theorem blind_pass (a : Color) (h : 1 < rho z i.1) :
    Blind (fun s => Pass s a z) i := by
  intro s
  apply pass_congr
  intro e he
  have hn : e ≠ i := by rintro rfl; exact h.not_ge he.near
  simp [hn]

theorem blind_probe (z : Face n) (a b : Color) (h : 2 < rho z i.1) :
    Blind (Probe z a b) i := by
  intro s
  have hn : ¬ Incident z i := fun g => h.not_ge (g.near.trans (by decide))
  simp [Probe,Hit,hn,h.not_ge]

theorem Outside.inc {A : Event (Site n)} (ha : Outside x r A)
    {v : Vertex n} (hv : ∀ i, rho x (tri v i).1 ≤ r) (ψ : Wave (Site n)) :
    incidence v (select A ψ) = select A (incidence v ψ) := by
  simp only [incidence,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun i _ => (ha _ (hv i)).ann ψ

end Kagome.Gap

namespace Kagome.Gap

/-! Geometry of a two-colour probe. For each of three possible
occupied bonds use the triangle of the first orientation incident there. -/

variable {n : ℕ} {x z : Face n} {v : Vertex n} {s : Finset (Site n)}
  {e : Site n} {a b : Color} {i j : Fin 3}

def pivot (e : Site n) : Vertex n :=
  (if e.2 = 0 then e.1 else if e.2 = 1 then e.1 - dir 0 else e.1 + dir 2,false)

@[simp] theorem tri_pivot (e : Site n) : tri (pivot e) e.2 = e := by
  obtain ⟨x,i⟩ := e
  fin_cases i <;> simp [pivot,tri]

theorem rho_pivot (e : Site n) : rho e.1 (pivot e).1 ≤ 1 := by
  have h := rho_cell (pivot e) e.2
  rwa [tri_pivot,rho_symm] at h

theorem rho_triangle (v : Vertex n) (i j : Fin 3) : rho (tri v i).1 (tri v j).1 ≤ 1 := by
  rcases (show ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 by decide) i j with h|h|h
  · simp [h]
  · rw [h,← tri_tip,rho_tip]
  · rw [rho_symm,h,← tri_tip,rho_tip]

theorem pivot_bound (he : Incident z e) (i : Fin 3) :
    rho z (tri (pivot e) i).1 ≤ 2 :=
  near he.near (by simpa only [tri_pivot] using rho_triangle (pivot e) e.2 i)

theorem type_next (h : Common a b (tri v i)) (hn : a ≠ b) :
    ¬Common a b (tri v (i+1)) := by
  simp only [Common,touches,color_tip,tri_next] at *
  exact (show ∀ (a b u : Color),
    ((u=a ∨ u+1=a) ∧ (u=b ∨ u+1=b)) → a ≠ b →
    ¬((u+1=a ∨ u+1+1=a) ∧ (u+1=b ∨ u+1+1=b)) by decide) _ _ _ h hn

theorem type_unique (h : Common a b (tri v i)) (hn : a ≠ b)
    (g : Common a b (tri v j)) : i = j := by
  rcases (show ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 by decide) i j with h'|h'|h'
  · exact h'
  · subst j; exact (type_next h hn g).elim
  · subst i; exact (type_next g hn h).elim

def candidate (z : Face n) (a b : Color) (i : Fin 3) : Site n :=
  if b = a+1 then (z,i) else (z-dir i,i)

theorem candidate_incident (z : Face n) (a b : Color) (i : Fin 3) :
    Incident z (candidate z a b i) := by
  unfold candidate; split <;> simp [Incident,tip]

theorem candidate_type (hc : color z = a) (hne : a ≠ b) (i : Fin 3) :
    Common a b (candidate z a b i) := by
  refine ⟨(candidate_incident _ _ _ _).touches hc,?_⟩
  unfold candidate
  split
  next h => exact Or.inr (by simp [hc,h])
  next h =>
    left
    simp only [color_sub,hc,color_dir]
    exact (show ∀ a b : Color, a ≠ b → b ≠ a+1 → a-1=b by decide) a b hne h

theorem candidate_eq (hc : color z = a) (hne : a ≠ b) (he : Incident z e)
    (ht : Common a b e) : candidate z a b e.2 = e := by
  obtain ⟨x,i⟩ := e
  rcases he with rfl|rfl
  · have h : b = a+1 := by
      have g := ht.2
      simp only [touches,color_tip,hc,hne,false_or] at g
      exact g.symm
    exact ite_eq_left h
  · have h : b ≠ a+1 := by
      have g := ht.2
      rw [touches,hc] at g
      rw [color_tip] at hc
      exact (show ∀ a b u : Color, a ≠ b → u+1=a → u=b ∨ a=b → b ≠ a+1 by decide)
        a b _ hne hc g
    simp [candidate,h,tip]

theorem Probe.hit (h : Probe z a b s) (hc : color z = a) (hne : a ≠ b) :
    ∃ i, candidate z a b i ∈ s := by
  obtain ⟨e,he,hi⟩ := h.1
  exact ⟨e.2,by rw [candidate_eq hc hne hi (h.2 _ he (hi.near.trans (by decide)))];exact he⟩

theorem Probe.other (h : Probe z a b s) (hne : a ≠ b) (he : Incident z e) (ht : Common a b e)
    (hi : i ≠ e.2) : tri (pivot e) i ∉ s := by
  intro hg
  have h₁ : Common a b (tri (pivot e) e.2) := by rwa [tri_pivot]
  exact hi (type_unique (h.2 _ hg (pivot_bound he i)) hne h₁)

end Kagome.Gap

namespace Kagome.Gap

/-! A conditional contraction estimate. It is valid for an arbitrary
vector, with no independence or normalization hypothesis. -/

variable {n : ℕ} {z : Face n} {e : Site n} {a b : Color}

def alpha : ℝ := 18/19

theorem alpha_pos : 0 < alpha := by unfold alpha; norm_num

theorem alpha_lt : alpha < 1 := by unfold alpha; norm_num

theorem three_norm {X : Type} [Fintype X] (u v w : Wave X) :
    ‖u‖^2 ≤ 3 * (‖u+v+w‖^2 + ‖v‖^2 + ‖w‖^2) := by
  have h : ‖u‖ ≤ ‖u+v+w‖ + ‖v‖ + ‖w‖ := by
    have hv := norm_sub_le (u+v) v
    have hw := norm_sub_le (u+v+w) w
    rw [add_sub_cancel_right] at hv hw
    linarith
  have hs (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (hs _ _ _)

theorem incidence_turn (v : Vertex n) (i : Fin 3) (ψ : Wave (Site n)) :
    incidence v ψ = ann (tri v i) ψ + ann (tri v (i+1)) ψ + ann (tri v (i+2)) ψ := by
  rw [incidence,Fin.sum_univ_three,LinearMap.add_apply,LinearMap.add_apply]
  fin_cases i <;> norm_num [Fin.reduceFinMk] <;> abel

theorem one_probe (he : Incident z e) (ht : Common a b e) (hn : a ≠ b) (ψ : Wave (Site n)) :
    ‖ann e ψ‖^2 ≤ 3 * ‖incidence (pivot e) ψ‖^2 +
      6 * (‖ψ‖^2 - weight ψ (Probe z a b)) := by
  have hg (i : Fin 3) (hi : i ≠ e.2) :
      ‖ann (tri (pivot e) i) ψ‖^2 ≤ ‖ψ‖^2 - weight ψ (Probe z a b) :=
    ann_bound ψ fun _ h => h.other hn he ht hi
  have h₁ := hg (e.2+1) ((show ∀ i : Fin 3, i+1 ≠ i by decide) _)
  have h₂ := hg (e.2+2) ((show ∀ i : Fin 3, i+2 ≠ i by decide) _)
  rw [incidence_turn (pivot e) e.2,tri_pivot]
  exact (three_norm _ _ _).trans (by linarith only [h₁,h₂])

def station (z : Face n) (a b : Color) (i : Fin 3) := pivot (candidate z a b i)

theorem station_near (z : Face n) (a b : Color) (i : Fin 3) :
    rho z (station z a b i).1 ≤ 2 :=
  near (candidate_incident _ _ _ _).near (rho_pivot _)

theorem station_rim (z : Face n) (a b : Color) (i j : Fin 3) :
    rho z (tri (station z a b i) j).1 ≤ 2 :=
  pivot_bound (candidate_incident _ _ _ _) j

def probeCost (z : Face n) (a b : Color) (ψ : Wave (Site n)) (Y : Event (Site n)) :=
  ∑ i, weight (incidence (station z a b i) ψ) Y

theorem probeCost_nonneg (z : Face n) (a b : Color) (ψ : Wave (Site n)) (Y : Event (Site n)) :
    0 ≤ probeCost z a b ψ Y := sum_nonneg fun _ _ => weight_pos _ _

theorem probe_bound (hc : color z = a) (hn : a ≠ b) (ψ : Wave (Site n)) :
    weight ψ (Probe z a b) ≤ alpha * ‖ψ‖^2 + ∑ i, ‖incidence (station z a b i) ψ‖^2 := by
  have hcover := weight_cover ψ (u := univ) (E := fun i s => candidate z a b i ∈ s)
    (Y := Probe z a b) (by
      intro s hs
      obtain ⟨i,hi⟩ := hs.hit hc hn
      exact ⟨i,mem_univ _,hi⟩)
  simp only [← ann_mass] at hcover
  have h := hcover.trans (sum_le_sum (fun i _ =>
    one_probe (candidate_incident _ _ _ i) (candidate_type hc hn i) hn ψ))
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hp : 0 ≤ ∑ i, ‖incidence (station z a b i) ψ‖^2 := by positivity
  unfold alpha station at *
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hp]

theorem probe_cond (hc : color z = a) (hn : a ≠ b) (ψ : Wave (Site n))
    {Y : Event (Site n)} (hy : Outside z 2 Y) :
    weight ψ (fun s => Probe z a b s ∧ Y s) ≤ alpha * weight ψ Y + probeCost z a b ψ Y := by
  have h := probe_bound hc hn (select Y ψ)
  rw [weight_select,select_mass] at h
  simp only [fun i => hy.inc (station_rim z a b i) ψ,select_mass] at h
  exact h

end Kagome.Gap

namespace Kagome.Gap

/-! Separated probes lie on shells of radii 16j ± 1.
Iteration always keeps its error at the actual exterior condition. -/

variable {n j k m : ℕ} {a b : Color} {x : Face n}

def probeAt (x : Face n) (a : Color) (j : ℕ) :=
  (nearby_color (axial x (16*j)) a).choose

theorem probe_color (x : Face n) (a : Color) (j : ℕ) : color (probeAt x a j) = a :=
  (nearby_color _ _).choose_spec.2

theorem probe_step (x : Face n) (a : Color) (j : ℕ) :
    rho (axial x (16*j)) (probeAt x a j) ≤ 1 :=
  (nearby_color _ _).choose_spec.1

theorem probe_upper (x : Face n) (a : Color) (j : ℕ) : rho x (probeAt x a j) ≤ 16*j + 1 := by
  apply near _ (probe_step _ _ _)
  rw [axial,rho_add,rho]
  simp only [gapCoord,Prod.fst_zero,Prod.snd_zero,sub_zero,ZMod.valMinAbs_zero,
    Int.natAbs_zero,max_eq_left (Nat.zero_le _)]
  rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

theorem probe_lower (x : Face n) (a : Color) (hj : 16*j ≤ side n / 2) :
    16*j ≤ rho x (probeAt x a j) + 1 := by
  have h := rho_tri x (probeAt x a j) (axial x (16*j))
  rw [rho_axial x hj,rho_symm (probeAt _ _ _)] at h
  exact h.trans (Nat.add_le_add_left (probe_step _ _ _) _)

theorem probes_far (x : Face n) (a : Color) (hj : j < k) (hk : 16*k ≤ side n / 2) :
    4 < rho (probeAt x a j) (probeAt x a k) := by
  have := rho_tri x (probeAt x a j) (probeAt x a k)
  have := probe_upper x a j
  have := probe_lower x a hk
  omega

theorem iterate_contraction {f g : ℕ → ℝ} (h : ∀ j < m, f j ≤ alpha * f (j+1) + g j) :
    f 0 ≤ alpha^m * f m + ∑ j ∈ range m, alpha^j * g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ]
    have hh := mul_le_mul_of_nonneg_left (h _ (Nat.lt_succ_self m)) (pow_nonneg alpha_pos.le m)
    exact (ih (fun j hj => h _ (by omega))).trans (by linarith only [hh])

theorem probes (x : Face n) (hn : a ≠ b) (ψ : Wave (Site n))
    (E : ℕ → Event (Site n))
    (hc : ∀ j < m, ∀ s, E j s → Probe (probeAt x a j) a b s ∧ E (j+1) s)
    (ho : ∀ j < m, Outside (probeAt x a j) 2 (E (j+1))) :
    weight ψ (E 0) ≤ alpha^m * weight ψ (E m) +
      ∑ j ∈ range m, alpha^j * probeCost (probeAt x a j) a b ψ (E (j+1)) :=
  iterate_contraction (f := fun j => weight ψ (E j))
    (g := fun j => probeCost (probeAt x a j) a b ψ (E (j+1)))
    fun j hj => (weight_mono ψ (hc j hj)).trans (probe_cond (probe_color _ _ _) hn ψ (ho j hj))

def tailTests (x : Face n) (a b : Color) (m j : ℕ) (s : Finset (Site n)) :=
  ∀ k, j ≤ k → k < m → Probe (probeAt x a k) a b s

theorem tail_independent (x : Face n) (a b : Color)
    (hm : 16*m ≤ side n / 2) :
    Outside (probeAt x a j) 2 (tailTests x a b m (j+1)) := by
  intro e he s
  unfold tailTests
  refine forall_congr' fun k => imp_congr_right fun hk => imp_congr_right fun hk' => ?_
  have hg := probes_far x a (show j < k from hk) (by omega)
  have hd := rho_tri (probeAt x a k) e.1 (probeAt x a j)
  rw [rho_symm e.1,rho_symm (probeAt x a k) (probeAt x a j)] at hd
  exact blind_probe _ _ _ (by omega) s

theorem exact_tests (x : Face n) (hn : a ≠ b) (ψ : Wave (Site n))
    (hm : 16*m ≤ side n / 2)
    (hz : ∀ j < m, ∀ i, incidence (station (probeAt x a j) a b i) ψ = 0) :
    weight ψ (tailTests x a b m 0) ≤ alpha^m * ‖ψ‖^2 := by
  have h := probes (m := m) x hn ψ (tailTests x a b m)
    (fun j hj _ h => ⟨h _ le_rfl hj,fun k hk => h k (by omega)⟩)
    (fun _ _ => tail_independent x a b hm)
  have he (j) (hj : j ∈ range m) :
      alpha^j * probeCost (probeAt x a j) a b ψ (tailTests x a b m (j+1)) = 0 := by
    simp [probeCost,hz j (mem_range.mp hj),weight]
  rw [sum_eq_zero he,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (weight_le _ _) (pow_nonneg alpha_pos.le m))

end Kagome.Gap

namespace Kagome.Gap

/-! Count honeycomb vertices on a cut by counting mixed elementary
triangles. Any two cuts that visit a vertex share an edge there. -/

open Jet

variable {n : ℕ} {x : Face n} {v : Vertex n} {e : Site n} {f g : Face n → Bool}

def sides (f : Face n → Bool) (v : Vertex n) :=
  univ.filter fun i => f (tri v i).1 ≠ f (tip (tri v i))

def Mixed (f : Face n → Bool) (v : Vertex n) := (sides f v).Nonempty

def boundary (f : Face n → Bool) := univ.filter (Mixed f)

def stars (x : Face n) := univ.filter fun v : Vertex n => ∃ i, (tri v i).1 = x

theorem star_mem : v ∈ stars x ↔ ∃ i, (tri v i).1 = x := by simp [stars]

theorem star_center (x : Face n) (b : Bool) : (x,b) ∈ stars x :=
  star_mem.mpr ⟨0,rfl⟩

theorem star_near (h : v ∈ stars x) : rho x v.1 ≤ 1 := by
  obtain ⟨i,rfl⟩ := star_mem.mp h
  rw [rho_symm]
  exact rho_cell _ _

theorem incident_star (h : Incident x e) : pivot e ∈ stars x := by
  rcases h with rfl|rfl
  · exact star_mem.mpr ⟨e.2,by rw [tri_pivot]⟩
  · exact star_mem.mpr ⟨e.2+1,by rw [← tri_tip,tri_pivot]⟩

theorem star_cover (x : Face n) (v : Vertex n) :
    cover {x} v = if v ∈ stars x then 1 else 0 := by
  have hi : Independent {x} := by
    intro e he hf
    exact color_ne e (congrArg color
      ((mem_singleton.mp hf).trans (mem_singleton.mp he).symm))
  have hl := hi.cover_le v
  have hp : 0 < cover {x} v ↔ v ∈ stars x := by
    rw [cover_card,card_pos,star_mem]
    simp [Finset.Nonempty]
  split
  next h => exact le_antisymm hl (hp.mpr h)
  next h => exact Nat.eq_zero_of_not_pos (mt hp.mp h)

theorem star_card (x : Face n) : (stars x).card = 6 := by
  have h := sum_cover ({x} : Finset (Face n))
  simpa [star_cover] using h

theorem sides_count (f : Face n → Bool) (v : Vertex n) :
    (sides f v).card = ∑ i, change f (tri v i) := by
  rw [sides,card_filter]
  simp only [change,ne_eq,ite_not]

theorem side_options (f : Face n → Bool) (v : Vertex n) :
    (sides f v).card = 0 ∨ (sides f v).card = 2 := by
  rw [sides_count,Fin.sum_univ_three]
  simp only [change,tri_tip,show (0:Fin 3)+1 = 1 from rfl,
    show (1:Fin 3)+1 = 2 from rfl,show (2:Fin 3)+1 = 0 from rfl]
  cases f (tri v 0).1 <;> cases f (tri v 1).1 <;> cases f (tri v 2).1 <;> simp

theorem Mixed.card (h : Mixed f v) : (sides f v).card = 2 :=
  (side_options _ _).resolve_left (card_pos.mpr h).ne'

theorem Mixed.shared (h : Mixed f v) (hg : Mixed g v) :
    ∃ i, f (tri v i).1 ≠ f (tip (tri v i)) ∧ g (tri v i).1 ≠ g (tip (tri v i)) := by
  have hu := card_le_univ (sides f v ∪ sides g v)
  rw [Fintype.card_fin] at hu
  have he := card_union_add_card_inter (sides f v) (sides g v)
  rw [h.card,hg.card] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sides f v ∩ sides g v).card by omega)
  obtain ⟨hf,hg⟩ := mem_inter.mp hi
  exact ⟨i,(mem_filter.mp hf).2,(mem_filter.mp hg).2⟩

theorem mixed_of (f : Face n → Bool) (e : Site n) (h : f e.1 ≠ f (tip e)) :
    Mixed f (pivot e) :=
  ⟨e.2,mem_filter.mpr ⟨mem_univ _,by rwa [tri_pivot]⟩⟩

theorem single_star (h : Single f x) : stars x ⊆ boundary f := by
  intro v hv
  obtain ⟨i,hi⟩ := star_mem.mp hv
  exact mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr
    ⟨mem_univ _,h.separates _ (Or.inl hi)⟩⟩

theorem boundary_card (f : Face n → Bool) : (boundary f).card = perimeter f := by
  have h (v : Vertex n) :
      ∑ i, change f (tri v i) = 2 * (if Mixed f v then 1 else 0) := by
    rw [← sides_count]
    split
    next hm => exact hm.card
    next hm => exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hm)
  have he := sum_tri (change f)
  rw [sum_congr rfl (fun v _ => h v),← mul_sum,← card_filter] at he
  rw [boundary,perimeter]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (he.trans (two_mul _).symm)

end Kagome.Gap

namespace Kagome.Gap

/-! A quiet square shell carries a constant bit. Seven disjoint
shells suffice to find one whenever at most six triangles are mixed
near a crossed edge. -/

variable {n r : ℕ} {x y : Face n} {f : Face n → Bool}

def nearby (f : Face n → Bool) (x : Face n) :=
  (boundary f).filter fun v => rho x v.1 ≤ 24

def Quiet (f : Face n → Bool) (x : Face n) (r : ℕ) : Prop :=
  ∀ e : Site n, rho x e.1 = r → f e.1 = f (tip e)

theorem quiet_shell (h : (nearby f x).card ≤ 6) :
    ∃ r, 2 ≤ r ∧ r ≤ 20 ∧ Quiet f x r := by
  by_contra hn
  have ha (i : ℕ) (hi : i ∈ range 7) :
      ∃ v ∈ nearby f x, 3*i+1 ≤ rho x v.1 ∧ rho x v.1 ≤ 3*i+3 := by
    rw [mem_range] at hi
    have hg : ¬ Quiet f x (3*i+2) := fun g => hn ⟨_,by omega,by omega,g⟩
    unfold Quiet at hg
    push Not at hg
    obtain ⟨e,he,hf⟩ := hg
    have h₁ := rho_tri x (pivot e).1 e.1
    rw [rho_symm (pivot e).1] at h₁
    have h₂ := near (le_of_eq he) (rho_pivot e)
    have := rho_pivot e
    exact ⟨pivot e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mixed_of f e hf⟩,by omega⟩,
      by omega,by omega⟩
  choose! v hv hr using ha
  have hin : Set.InjOn v (↑(range 7) : Set ℕ) := by
    intro i hi j hj he
    have ht := hr i hi
    rw [he] at ht
    have := hr j hj
    omega
  have hc := card_le_card_of_injOn v (s := range 7) (t := nearby f x) hv hin
  rw [card_range] at hc
  omega

theorem coord_small {i : ℤ} (hi : i.natAbs ≤ side n / 2) :
    (i : Coord n).valMinAbs.natAbs = i.natAbs := by
  rcases i.natAbs_eq with g|g
  · conv_lhs => rw [g,Int.cast_natCast,ZMod.valMinAbs_natCast_of_le_half hi]
    exact Int.natAbs_natCast _
  · conv_lhs => rw [g,Int.cast_neg,ZMod.natAbs_valMinAbs_neg,Int.cast_natCast,
      ZMod.valMinAbs_natCast_of_le_half hi]
    exact Int.natAbs_natCast _

theorem offset_exact (x : Face n) {i j : ℤ} (h : max i.natAbs j.natAbs ≤ side n / 2) :
    rho x (offset x (i,j)) = max i.natAbs j.natAbs := by
  rw [offset,rho_add,rho]
  simp only [gapCoord,Prod.fst_zero,Prod.snd_zero,sub_zero]
  rw [coord_small (max_le_iff.mp h).1,coord_small (max_le_iff.mp h).2]

theorem Quiet.row (h : Quiet f x r) (hr : r ≤ side n / 2) {j : ℤ} (hj : j.natAbs = r)
    (i : ℤ) (hi : i.natAbs ≤ r) : f (offset x (i,j)) = f (offset x (0,j)) := by
  refine int_steps (P := fun m => f (offset x (m,j)) = f (offset x (0,j))) rfl ?_ i hi
  intro m hm _
  have he := h (offset x (m,j),0) (by
    change rho x (offset x (m,j)) = r
    rw [offset_exact _ (by omega)];omega)
  have eq : tip (offset x (m,j),0) = offset x (m+1,j) := by simp [tip,offset,dir,add_assoc]
  rw [eq] at he
  exact iff_of_eq (congrArg (· = f (offset x (0,j))) he)

theorem Quiet.col (h : Quiet f x r) (hr : r ≤ side n / 2) {i : ℤ} (hi : i.natAbs = r)
    (j : ℤ) (hj : j.natAbs ≤ r) : f (offset x (i,j)) = f (offset x (i,0)) := by
  refine int_steps (P := fun m => f (offset x (i,m)) = f (offset x (i,0))) rfl ?_ j hj
  intro m _ hm
  have he := h (offset x (i,m+1),1) (by
    change rho x (offset x (i,m+1)) = r
    rw [offset_exact _ (by omega)];omega)
  have eq : tip (offset x (i,m+1),1) = offset x (i,m) := by simp [tip,offset,dir,add_assoc]
  rw [eq] at he
  exact iff_of_eq (congrArg (· = f (offset x (i,0))) he.symm)

theorem Quiet.uniform (h : Quiet f x r) (hr : r ≤ side n / 2) (hy : rho x y = r) :
    f y = f (offset x (r,r)) := by
  let i := (relative x y).1
  let j := (relative x y).2
  have he : max i.natAbs j.natAbs = r := hy
  have ht : offset x (i,j) = y := offset_relative x y
  rw [← ht]
  have h₁ : (r:ℤ).natAbs = r := by simp
  rcases show i.natAbs = r ∨ j.natAbs = r by omega with hi|hj
  · rw [h.col hr hi j (by omega),← h.col hr hi r h₁.le,h.row hr h₁ i hi.le,
      h.row hr h₁ r h₁.le]
  · rw [h.row hr hj i (by omega),← h.row hr hj r h₁.le,h.col hr h₁ j hj.le,
      h.col hr h₁ r h₁.le]

end Kagome.Gap

namespace Kagome.Gap

/-! Close a sparse local cut across a quiet shell. The global
sharp bound then forces a single star. In every other case at least
one vertex remains unused after reserving six vertices. -/

open Jet

variable {n r : ℕ} {x y : Face n} {e : Site n} {f : Face n → Bool}

def closeCut (f : Face n → Bool) (x : Face n) (r : ℕ) (y : Face n) :=
  if rho x y ≤ r then f y else f (offset x (r,r))

theorem Quiet.out (h : Quiet f x r) (hr : r ≤ side n / 2) (hy : r ≤ rho x y) :
    closeCut f x r y = f (offset x (r,r)) := by
  unfold closeCut
  split
  next he => exact h.uniform hr (le_antisymm he hy)
  · rfl

theorem Quiet.inclusion (h : Quiet f x r) (hr : r ≤ side n / 2) (hm : r ≤ 20) :
    boundary (closeCut f x r) ⊆ nearby f x := by
  intro v hv
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
  have hg := (mem_filter.mp hi).2
  rw [tri_tip] at hg
  have hnear : ∃ j, rho x (tri v j).1 < r := by
    by_contra! ho
    exact hg ((h.out hr (ho i)).trans (h.out hr (ho (i+1))).symm)
  obtain ⟨j,hj⟩ := hnear
  have ht (l) : rho x (tri v l).1 ≤ r :=
    (near (show rho x (tri v j).1 ≤ r-1 by omega) (rho_triangle v j l)).trans (by omega)
  rw [closeCut,closeCut,ite_eq_left (ht i),ite_eq_left (ht (i+1))] at hg
  have hz : rho x v.1 ≤ r := by simpa [tri] using ht 0
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,by omega⟩
  rwa [tri_tip]

theorem sparse_star (hn : 40 ≤ side n) (he : f e.1 ≠ f (tip e))
    (h : (nearby f e.1).card ≤ 6) :
    ∃ x, Incident x e ∧ stars x ⊆ nearby f e.1 := by
  obtain ⟨r,hr,hb,hq⟩ := quiet_shell h
  let g := closeCut f e.1 r
  have hne : g e.1 ≠ g (tip e) := by simp [g,closeCut,show 1 ≤ r by omega,he]
  have hs : Function.Surjective g := by
    intro b
    rcases show b = g e.1 ∨ b = g (tip e) from
        (show ∀ x y b : Bool, x ≠ y → b = x ∨ b = y by decide) _ _ _ hne with t|t
    · exact ⟨_,t.symm⟩
    · exact ⟨_,t.symm⟩
  have hinc := hq.inclusion (by omega) hb
  have hg : perimeter g ≤ 6 := by
    rw [← boundary_card]
    exact (card_le_card hinc).trans h
  obtain ⟨x,hx⟩ := single_of_six hs hg
  refine ⟨x,?_,(single_star hx).trans hinc⟩
  rcases show g e.1 = g x ∨ g (tip e) = g x from
      (show ∀ x y b : Bool, x ≠ y → x = b ∨ y = b by decide) _ _ _ hne with g₁|g₂
  · exact Or.inl (hx _ g₁)
  · exact Or.inr (hx _ g₂)

theorem reserve (hn : 40 ≤ side n) (he : f e.1 ≠ f (tip e)) :
    ∃ t : Finset (Vertex n), t.card = 6 ∧ t ⊆ nearby f e.1 ∧
    ((∃ x, Incident x e ∧ t = stars x) ∨ (∃ v ∈ nearby f e.1, v ∉ t)) := by
  by_cases h : (nearby f e.1).card ≤ 6
  · obtain ⟨x,hx,hs⟩ := sparse_star hn he h
    exact ⟨_,star_card _,hs,Or.inl ⟨x,hx,rfl⟩⟩
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show 6 ≤ (nearby f e.1).card by omega)
  refine ⟨t,hc,ht,Or.inr ?_⟩
  exact not_subset.mp fun g => h ((card_le_card g).trans_eq hc)

end Kagome.Gap
