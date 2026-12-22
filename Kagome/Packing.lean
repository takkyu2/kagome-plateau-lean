module

public import Kagome.Counting

/-!
# Quantitative close packing

Track a defect or an available vertex in a local packing. Smoothly
weighted counts absorb contributions at the edges of the test windows.
Summing over all positions gives a global number inequality.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Gap

/-! An allocation reserves six distinct honeycomb vertices for
each observed particle. Any non-star allocation has a nearby vacancy. -/

open Jet

variable {n : ℕ} {t : Finset (Site n)} {A : Site n → Finset (Vertex n)}
  {x y : Face n} {e f : Site n} {v : Vertex n}

def used (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) := t.biUnion A

def AtFace (A : Site n → Finset (Vertex n)) (e : Site n) (x : Face n) :=
  Incident x e ∧ A e = stars x

structure Allocation (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) : Prop where
  six : ∀ e ∈ t, (A e).card = 6
  close : ∀ e ∈ t, ∀ v ∈ A e, rho e.1 v.1 ≤ 24
  unique : ∀ e ∈ t, ∀ f ∈ t, ∀ v, v ∈ A e → v ∈ A f → e = f
  rigid : ∀ e ∈ t, (∃ x, AtFace A e x) ∨
    (∃ v, rho e.1 v.1 ≤ 24 ∧ v ∉ used t A)

def tileCenters (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) :=
  univ.filter fun x => ∃ e ∈ t, AtFace A e x

theorem centers_mem : x ∈ tileCenters t A ↔ ∃ e ∈ t, AtFace A e x := by simp [tileCenters]

theorem Allocation.independent (h : Allocation t A) : Independent (tileCenters t A) := by
  intro a h₁ h₂
  obtain ⟨e,he,_,ha⟩ := centers_mem.mp h₁
  obtain ⟨f,hf,_,hb⟩ := centers_mem.mp h₂
  have eq := h.unique e he f hf (pivot a)
    (ha.symm ▸ incident_star (Or.inl rfl)) (hb.symm ▸ incident_star (Or.inr rfl))
  subst f
  have ho : stars a.1 = stars (tip a) := ha.symm.trans hb
  have hv : (tip a,true) ∈ stars a.1 := ho.symm ▸ star_center _ _
  obtain ⟨i,hi⟩ := star_mem.mp hv
  have hh : (tip a,false) ∈ stars a.1 := ho.symm ▸ star_center _ _
  obtain ⟨k,hk⟩ := star_mem.mp hh
  have g (b : Bool) (l : Fin 3) (hl : (tri (tip a,b) l).1 = a.1) : l = 2 := by
    have hw := congrArg color hl
    have hc := color_succ (color a.1)
    fin_cases l <;> simp [tri] at hw ⊢
    exact (hc.2.1 (by simpa [show (2:Color) = 1+1 from rfl,add_assoc] using hw)).elim
  rw [g _ _ hi] at hi
  rw [g _ _ hk] at hk
  have hd : (dir 1 : Face n) = dir 2 := sub_right_inj.mp (hi.trans hk.symm)
  have heq := congrArg (band n 1) hd
  rw [band_dir,show (2:Fin 3) = 1+1 from rfl,band_next] at heq
  exact neg_ne_zero.mpr (coord_one n) heq.symm

def bits (U : Finset (Face n)) (x : Face n) := decide (x ∈ U)

theorem bits_cross {U : Finset (Face n)} : bits U e.1 ≠ bits U (tip e) ↔ Cross U e := by
  simp [bits,Cross]

theorem allocate (hn : 40 ≤ side n) {E : Site n → Prop} (h : Packed E t)
    (hwin : ∀ e ∈ t, ∀ v : Vertex n, rho e.1 v.1 ≤ 24 → ∀ i, E (tri v i)) :
    ∃ A, Allocation t A := by
  obtain ⟨U,he,hu⟩ := h
  have hs (e) (h : e ∈ t) := reserve hn (bits_cross.mpr (he e h))
  choose! A hc ha hg using hs
  have unique (e) (he : e ∈ t) (f) (hf : f ∈ t) (v)
      (hi : v ∈ nearby (bits (U e)) e.1) (hj : v ∈ nearby (bits (U f)) f.1) :
      e = f := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    have h₁ : Mixed (bits (U e)) v := (mem_filter.mp hm).2
    have h₂ : Mixed (bits (U f)) v := (mem_filter.mp (mem_filter.mp hj).1).2
    obtain ⟨i,hx,hy⟩ := h₁.shared h₂
    exact hu e he f hf _ (hwin e he v hn i) (bits_cross.mp hx) (bits_cross.mp hy)
  refine ⟨A,hc,fun e he _ hv => (mem_filter.mp (ha e he hv)).2,
    fun e he f hf v hi hj => unique e he f hf v (ha _ he hi) (ha _ hf hj),?_⟩
  intro e he
  rcases hg e he with ha'|⟨v,hv,hv'⟩
  · exact Or.inl ha'
  right
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  intro hmem
  obtain ⟨f,hf,hv''⟩ := mem_biUnion.mp hmem
  exact hv' ((unique e he f hf v hv (ha _ hf hv'')).symm ▸ hv'')

end Kagome.Gap

namespace Kagome.Gap

/-! If every vertex in an enlarged neighbourhood receives a particle
assignment then every local assignment is an elementary hexagon and
all the hexagons have the same colour. -/

open Jet

def depth := radius + 128

variable {n : ℕ} {t s : Finset (Site n)} {A : Site n → Finset (Vertex n)}
  {S : Finset (Face n)} {x y : Face n} {e : Site n} {a b : Color}

def Dense (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) (x : Face n) :=
  ∀ v : Vertex n, rho x v.1 ≤ depth → v ∈ used t A

def Observed (s t : Finset (Site n)) (x : Face n) :=
  t ⊆ s ∧ ∀ e ∈ s, rho x e.1 ≤ radius+1 → e ∈ t

theorem full_patch {r : ℕ} (h : ∀ z, rho x z ≤ r+1 → Full S z) :
    ∃ a, ∀ y, rho x y ≤ r → (y ∈ S ↔ color y = a) := by
  obtain ⟨a,ha⟩ := paint_of_cover (h x (by simp) false)
  have travel (z : Face n) (v : Fin 3) (hz : rho x z ≤ r) (hz' : rho x (z+dir v) ≤ r)
      (b : Color) (hp : Paint S (z,false) b) : Paint S (z+dir v,false) b := by
    have hn := h _ (Nat.le_succ_of_le hz')
    fin_cases v
    · exact hp.zero (h _ (near hz' (rho_step _ _).le)) hn
    · exact hp.one hn
    · have h₁ := (h z (Nat.le_succ_of_le hz)).shift b false true hp
      have heq : z + dir 2 + dir 0 + dir 1 = z := by
        rw [add_assoc,add_assoc,add_comm (dir 2),close_dir,add_zero]
      obtain ⟨c,hc⟩ := paint_of_cover (hn false)
      have he := tri_cross_both (z + dir 2)
      rw [heq] at he
      rw [← hc.matching h₁ he]
      exact hc
  refine ⟨a,?_⟩
  intro y hy
  suffices Paint S (y,false) a from this 0
  refine propagate (P := fun z => Paint S (z,false) a) ha ?_ hy
  intro z v hz hz'
  refine ⟨travel z v hz hz' a,?_⟩
  intro hp
  obtain ⟨b,hb⟩ := paint_of_cover (h _ (Nat.le_succ_of_le hz) false)
  rwa [hp.matching (travel z v hz hz' b hb) (i:=0) (j:=0) rfl]

theorem Dense.star (hd : Dense t A x) (h : Allocation t A)
    (he : e ∈ t) (hr : rho x e.1 ≤ radius + 64) : ∃ y, AtFace A e y := by
  rcases h.rigid e he with hh|⟨v,hv,hn⟩
  · exact hh
  exact (hn (hd v ((near hr hv).trans (by unfold depth;omega)))).elim

theorem Dense.full (hd : Dense t A x) (h : Allocation t A) (hy : rho x y ≤ radius + 4) :
    Full (tileCenters t A) y := by
  intro b
  refine le_antisymm (h.independent.cover_le _) ?_
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp (hd (y,b) (hy.trans (by unfold depth;omega)))
  have hr : rho y e.1 ≤ 24 := by rw [rho_symm]; exact h.close _ he _ hv
  obtain ⟨z,hz⟩ := hd.star h he ((near hy hr).trans (by omega))
  rw [hz.2] at hv
  obtain ⟨i,hi⟩ := star_mem.mp hv
  rw [cover_card]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ centers_mem.mpr ⟨e,he,hz⟩⟩⟩

theorem Dense.classify (hd : Dense t A x) (h : Allocation t A) (ho : Observed s t x) :
    ∃ a, Good s a x radius ∧
      ∀ e ∈ s, rho x e.1 ≤ radius + 1 → touches a e ∧ A e = stars (owner a e) := by
  obtain ⟨a,ha⟩ := full_patch (r := radius+3) (x := x) (S := tileCenters t A)
    (fun _ hr => hd.full h hr)
  have hg (e) (he : e ∈ s) (hr : rho x e.1 ≤ radius+1) :
      touches a e ∧ A e = stars (owner a e) := by
    have het := ho.2 e he hr
    obtain ⟨y,hy⟩ := hd.star h het (by omega)
    have hb := hy.1.near
    rw [rho_symm] at hb
    have hc := (ha y ((near hr hb).trans (by omega))).mp (centers_mem.mpr ⟨e,het,hy⟩)
    exact ⟨hy.1.touches hc,by rw [hy.1.owner hc]; exact hy.2⟩
  refine ⟨a,?_,hg⟩
  intro y hy
  refine ⟨fun e he hi => (hg _ he (near hy hi.near)).1,?_⟩
  intro hc
  obtain ⟨e,he,he'⟩ := centers_mem.mp ((ha y (by omega)).mpr hc)
  refine ⟨e,⟨ho.1 he,he'.1⟩,?_⟩
  intro f hf
  have hr := near hy hf.2.near
  have hst := (hg _ hf.1 hr).2
  rw [hf.2.owner hc] at hst
  exact h.unique f (ho.2 _ hf.1 hr) e he (y,false)
    (hst.symm ▸ star_center _ _) (he'.2.symm ▸ star_center _ _)

end Kagome.Gap

namespace Kagome.Gap

/-! Fit an embedded chart to the torus, with slack on every side.
The measurement weight of non-allocable configurations is controlled
by the incidence energy on that chart. -/

open Jet

variable {n : ℕ} {x y : Face n} {s : Finset (Site n)} {e : Site n}

def originAt (x : Face n) := offset x (-((2*M:ℕ):ℤ),((2*M:ℕ):ℤ))

def watched (x : Face n) (s : Finset (Site n)) := s.filter fun e => rho x e.1 ≤ M+32

def Ready (x : Face n) (s : Finset (Site n)) := ∃ A, Allocation (watched x s) A

def blocked (x : Face n) (s : Finset (Site n)) := ¬ Ready x s

theorem watched_mem : e ∈ watched x s ↔ e ∈ s ∧ rho x e.1 ≤ M+32 := mem_filter

theorem watched_limit (x : Face n) (s : Finset (Site n)) :
    (watched x s).card ≤ 2^250 := by
  have h : watched x s ⊆ support x (M+32) :=
    fun _ he => support_mem.mpr (watched_mem.mp he).2
  exact (card_le_card h).trans ((support_bound _ _).trans (by norm_num [M]))

theorem observed (s : Finset (Site n)) (h : rho x y ≤ M/2) : Observed s (watched x s) y := by
  refine ⟨filter_subset _ _,?_⟩
  intro e he hy
  exact watched_mem.mpr ⟨he,(near h hy).trans (by norm_num [radius,M])⟩

theorem origin_walk (x : Face n) (i j : ℕ) :
    walk (originAt x) i j = offset x ((i:ℤ)-2*M,2*M-(j:ℤ)) := by
  ext <;> simp [walk,originAt,offset] <;> ring

theorem origin_near (x : Face n) {i j : ℕ} (hi : i ≤ 4*M) (hj : j ≤ 4*M) :
    rho x (walk (originAt x) i j) ≤ 2*M := by
  rw [origin_walk]
  exact offset_le _ (by omega) (by omega)

theorem in_chart (h : rho x y < 2*M) :
    ∃ i < 4*M, ∃ j < 4*M, 0 < i ∧ 0 < j ∧ walk (originAt x) i j = y := by
  obtain ⟨hi,hj⟩ := relative_le h.le
  let u := (relative x y).1
  let v := (relative x y).2
  have he : max u.natAbs v.natAbs < 2*M := h
  refine ⟨(u+2*M).toNat,by omega,(2*M-v).toNat,by omega,by omega,by omega,?_⟩
  rw [origin_walk,show ((u+2*M).toNat : ℤ)-2*M = u by omega,
    show 2*(M:ℤ)-↑(2*M-v).toNat = v by omega]
  exact offset_relative x y

theorem patch_contains (he : rho x e.1 < 2*M) : Patch (originAt x) (4*M) e := by
  obtain ⟨y,a⟩ := e
  obtain ⟨i,hi,j,hj,hi',hj',hy⟩ := in_chart he
  change walk (originAt x) i j = y at hy
  subst y
  fin_cases a
  · exact ⟨i,hi,j,hj,.inl rfl⟩
  · exact ⟨i,hi,j,hj,.inr (.inl rfl)⟩
  · exact ⟨i-1,by omega,j-1,by omega,.inr (.inr (by
      rw [Nat.sub_add_cancel hi',Nat.sub_add_cancel hj']
      rfl))⟩

theorem chart_fits (x : Face n) (v : Vertex n) (hv : Window (originAt x) (4*M) v) :
    v ∈ window x (2*M) := by
  obtain ⟨i,hi,j,hj,rfl|rfl⟩ := hv
  · exact window_mem.mpr (origin_near x hi.le hj.le)
  · exact window_mem.mpr (origin_near x hi.le hj)

theorem ready_of_zero (hl : Large n) {ψ : Wave (Site n)}
    (h : ∀ v ∈ window x (2*M), incidence v ψ = 0) (hs : ψ s ≠ 0) : Ready x s := by
  have hm : 4*M < side n := by unfold Large M at *; omega
  have ht (e) (he : e ∈ watched x s) : rho x e.1 ≤ M+32 := (watched_mem.mp he).2
  have hp := packing (z := originAt x) hm (fun v hv => h v (chart_fits x v hv))
    hs (filter_subset _ _ : watched x s ⊆ s) (fun e he => patch_contains
      ((ht e he).trans_lt (by norm_num [M])))
  apply allocate (by unfold M at hm;omega) hp
  intro e he v hv i
  exact patch_contains ((near (near (ht e he) hv) (rho_cell v i)).trans_lt (by norm_num [M]))

theorem region_sizes (x : Face n) {r : ℕ} (hr : r ≤ 2*M) :
    (support x (r+1)).card ≤ 2^252 ∧ (window x r).card ≤ 2^252 := by
  constructor
  · refine (support_bound _ _).trans ?_
    have hb := Nat.pow_le_pow_left (show 2*(r+1)+1 ≤ 2*(2*M+1)+1 by omega) 2
    exact (Nat.mul_le_mul_right 3 hb).trans (by norm_num [M])
  · refine (window_bound _ _).trans ?_
    have hb := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*(2*M)+1 by omega) 2
    exact (Nat.mul_le_mul_right 2 hb).trans (by norm_num [M])

theorem blocked_le (hl : Large n) (x : Face n) (ψ : Wave (Site n)) :
    weight ψ (blocked x) ≤ K₀ * energy ψ (window x (2*M)) := by
  obtain ⟨hs,ht⟩ := region_sizes x (r := 2*M) le_rfl
  have h := compare_local (Y := fun _ => False) (window_supported x _) hs ht
    (select_contract (blocked x)) (fun φ _ hf => by
      apply PiLp.ext
      intro s
      rw [select_apply]
      split
      next hn => exact not_not.mp fun h => hn (ready_of_zero hl hf h)
      · rfl) ψ
  simpa only [select_mass,weight,ite_false,sum_const_zero,zero_add] using h

end Kagome.Gap

namespace Kagome.Gap

/-! A fixed redistribution, defined on every configuration. Charge
six units per particle and one unit per honeycomb vertex. -/

variable {n : ℕ} {x z : Face n} {s : Finset (Site n)} {e : Site n} {v : Vertex n}

def give (s : Finset (Site n)) (e : Site n) := stars (owner (winner s e.1) e)

def senders (s : Finset (Site n)) (v : Vertex n) := s.filter fun e => v ∈ give s e

def balance (s : Finset (Site n)) (v : Vertex n) : ℝ := (senders s v).card - (1:ℝ)

def charge (s : Finset (Site n)) (x : Face n) := ∑ b, balance s (x,b)

theorem give_size (s : Finset (Site n)) (e : Site n) : (give s e).card = 6 := star_card _

theorem give_near (h : v ∈ give s e) : rho e.1 v.1 ≤ 2 := by
  have h₁ := (incident_owner (winner s e.1) e).near
  rw [rho_symm] at h₁
  exact near h₁ (star_near h)

theorem balance_upper (s : Finset (Site n)) (v : Vertex n) : balance s v ≤ 75 := by
  have h : senders s v ⊆ support v.1 2 := by
    intro e he
    rw [support_mem,rho_symm]
    exact give_near (mem_filter.mp he).2
  have hc : (senders s v).card ≤ 75 := (card_le_card h).trans (support_bound v.1 2)
  have hh : ((senders s v).card : ℝ) ≤ 75 := by exact_mod_cast hc
  unfold balance
  linarith

theorem charge_upper (s : Finset (Site n)) (x : Face n) : charge s x ≤ 150 := by
  rw [charge,Fintype.sum_bool]
  exact (add_le_add (balance_upper _ _) (balance_upper _ _)).trans (by norm_num)

theorem senders_total (s : Finset (Site n)) :
    ∑ v, (senders s v).card = 6 * s.card := by
  simp only [senders,card_filter]
  rw [sum_comm]
  have h (e : Site n) : ∑ v, (if v ∈ give s e then 1 else 0 : ℕ) = 6 := by
    simp [give_size]
  simp only [h,sum_const,smul_eq_mul,Nat.mul_comm]

theorem charge_total (s : Finset (Site n)) :
    ∑ x, charge s x = 6 * ((s.card : ℝ) - filled n) := by
  have h : ∑ v, ((senders s v).card : ℝ) = 6 * s.card := by exact_mod_cast senders_total s
  have hv : Fintype.card (Vertex n) = 6*filled n := by
    rw [card_vertex]; unfold side filled; ring
  rw [show (∑ x, charge s x) = ∑ v, balance s v from (Fintype.sum_prod_type _).symm]
  unfold balance
  rw [sum_sub_distrib,h,sum_const,card_univ,hv,nsmul_eq_mul]
  push_cast
  ring

theorem sender_rule (hd : ¬Bad v.1 radius s) (hj : ¬Jump v.1 s)
    (he : e ∈ s) (hv : v ∈ give s e) :
    ∃ i, Incident (tri v i).1 e ∧ color (tri v i).1 = winner s v.1 := by
  have hr := give_near hv
  rw [rho_symm] at hr
  obtain ⟨i,hi⟩ := star_mem.mp hv
  rw [winner_same hd hj (hr.trans (by decide))] at hi
  have hc := (winner_pass hd).particle he (hr.trans (by norm_num [radius]))
  exact ⟨i,by rw [hi]; exact incident_owner _ _,by rw [hi]; exact (owns _ _).mpr hc⟩

theorem sender_unique (hd : ¬Bad v.1 radius s) (hj : ¬Jump v.1 s) :
    (senders s v).card = 1 := by
  obtain ⟨i,hi⟩ := tri_color v (winner s v.1)
  have hq := winner_pass hd (tri v i).1 ((rho_cell v i).trans (by norm_num [radius]))
  obtain ⟨e,⟨he,het⟩,hu⟩ := hq.2 hi
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  rw [mem_singleton]
  constructor
  · intro hf
    obtain ⟨hm,hg⟩ := mem_filter.mp hf
    obtain ⟨j,ht,hj⟩ := sender_rule hd hj hm hg
    rw [Jet.tri_unique_color v (hj.trans hi.symm)] at ht
    exact hu _ ⟨hm,ht⟩
  · rintro rfl
    refine mem_filter.mpr ⟨he,?_⟩
    have hr := near (rho_cell v i) het.near
    rw [give,winner_same hd hj (hr.trans (by decide)),het.owner hi]
    exact star_mem.mpr ⟨i,rfl⟩

theorem charge_zero (hd : ¬Bad x radius s) (hj : ¬Jump x s) : charge s x = 0 := by
  apply sum_eq_zero
  intro b _
  rw [balance,sender_unique (v := (x,b)) hd hj,Nat.cast_one,sub_self]

end Kagome.Gap

namespace Kagome.Gap

/-! A compactly supported exponential weight. Its discrete slope over
one allocation is tiny and its outer half is exponentially suppressed. -/

def eps : ℝ := ((2:ℝ)^100)⁻¹
def slope : ℝ := 1 - eps
def dust : ℝ := ((2:ℝ)^800)⁻¹

theorem eps_pos : 0 < eps := by norm_num [eps]
theorem dust_pos : 0 < dust := by unfold dust;positivity
theorem slope_pos : 0 < slope := by norm_num [slope,eps]
theorem slope_one : slope ≤ 1 := sub_le_self _ eps_pos.le

variable {n : ℕ} {u x y : Face n}

def pulse (u x : Face n) : ℝ := if rho u x ≤ M then slope ^ rho u x else 0
def volumeWeight (n : ℕ) := ∑ x, pulse (0 : Face n) x

theorem pulse_pos (u x : Face n) : 0 ≤ pulse u x := by
  unfold pulse
  split
  · exact pow_nonneg slope_pos.le _
  · exact le_rfl

theorem pulse_le (u x : Face n) : pulse u x ≤ 1 := by
  unfold pulse
  split
  · exact pow_le_one₀ slope_pos.le slope_one
  · exact zero_le_one

theorem pulse_off (h : M < rho u x) : pulse u x = 0 := ite_eq_right h.not_ge

theorem pulse_sum (x : Face n) : ∑ u, pulse u x = volumeWeight n := by
  rw [← sum_translate (fun u => pulse u x) x]
  exact sum_congr rfl fun u _ => by rw [pulse,pulse,rho_symm (u+x),add_comm u x,rho_add]

theorem weight_one (n : ℕ) : 1 ≤ volumeWeight n := by
  have h := single_le_sum (f := pulse (0 : Face n)) (fun _ _ => pulse_pos _ _) (mem_univ 0)
  simpa [volumeWeight,pulse] using h

theorem slope_lower (r : ℕ) : 1 - (r:ℝ)*eps ≤ slope^r := by
  have h := one_add_mul_le_pow (show -2 ≤ -eps by norm_num [eps]) r
  simpa only [mul_neg,sub_eq_add_neg,slope] using h

theorem pulse_ratio {r : ℕ} (hy : rho u y ≤ M) (ht : rho x y ≤ r) :
    (1 - (r:ℝ)*eps) * pulse u x ≤ pulse u y := by
  rw [pulse,pulse,ite_eq_left hy]
  split
  next hz =>
    refine (mul_le_mul_of_nonneg_right (slope_lower r) (pow_nonneg slope_pos.le _)).trans ?_
    rw [← pow_add,add_comm]
    exact pow_le_pow_of_le_one slope_pos.le slope_one
      ((rho_tri u x y).trans (Nat.add_le_add_left ht _))
  · simpa using pow_nonneg slope_pos.le (rho u y)

theorem pulse_pair (hx : rho u x ≤ M/2) (ht : rho x y ≤ depth) :
    pulse u x ≤ 2 * pulse u y := by
  have hy := (near hx ht).trans (by norm_num [depth,radius,M] : M/2 + depth ≤ M)
  have hl : 1/2 ≤ 1 - (depth:ℝ)*eps := by norm_num [depth,radius,eps]
  have h := (mul_le_mul_of_nonneg_right hl (pulse_pos u x)).trans (pulse_ratio hy ht)
  linarith only [h]

theorem pulse_move (hx : rho u x ≤ M/2) (ht : rho x y ≤ 24) :
    (1 - 24*eps) * pulse u x ≤ pulse u y ∧ pulse u y ≤ (1 + 48*eps) * pulse u x := by
  have hy := (near hx ht).trans (by norm_num [M] : M/2 + 24 ≤ M)
  constructor
  · simpa using pulse_ratio hy ht
  have hb := pulse_ratio (hx.trans (Nat.div_le_self _ _)) ((rho_symm _ _).trans_le ht)
  have h : pulse u y ≤ 2 * pulse u x := by
    have he : 1/2 ≤ 1 - ((24:ℕ):ℝ)*eps := by norm_num [eps]
    have hh := (mul_le_mul_of_nonneg_right he (pulse_pos _ _)).trans hb
    linarith only [hh]
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left h eps_pos.le]

theorem pulse_tail (hu : M/2 < rho u x + 24) : pulse u x ≤ dust := by
  have hl : (2:ℕ)^100 * 800 ≤ rho u x := by unfold M at *;omega
  have hs : slope ^ (2^100 : ℕ) ≤ 1/2 :=
    half_life slope_pos.le (by positivity) (by norm_num [slope,eps])
  unfold pulse
  split
  · refine (pow_le_pow_of_le_one slope_pos.le slope_one hl).trans ?_
    rw [pow_mul,dust,← inv_pow,← one_div]
    exact pow_le_pow_left₀ (pow_nonneg slope_pos.le _) hs _
  · exact dust_pos.le

end Kagome.Gap

namespace Kagome.Gap

/-! Weighted counting identities, including the exact cost of
transferring a particle assignment. -/

variable {n : ℕ} {s t : Finset (Site n)} {u x : Face n} {e : Site n}
    {A : Site n → Finset (Vertex n)}

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem flag_pos (p : Prop) : 0 ≤ flag p := by unfold flag;split <;> simp
theorem flag_one (p : Prop) : flag p ≤ 1 := by unfold flag;split <;> simp
theorem flag_yes {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := ite_eq_right h

def weighted (u : Face n) (f : Face n → ℝ) := ∑ x, pulse u x * f x
def coins (u : Face n) (V : Finset (Vertex n)) := ∑ v ∈ V, pulse u v.1

def holes (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) := univ \ used t A

def changeFee (u : Face n) (s : Finset (Site n)) (A : Site n → Finset (Vertex n)) (e : Site n) :=
  coins u (give s e) - coins u (A e)

theorem weighted_pos (u : Face n) {f : Face n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ weighted u f := sum_nonneg fun _ _ => mul_nonneg (pulse_pos _ _) (hf _)

theorem weighted_add (u : Face n) (f g : Face n → ℝ) :
    weighted u (fun x => f x + g x) = weighted u f + weighted u g := by
  simp only [weighted,mul_add,sum_add_distrib]

theorem weighted_scale (u : Face n) (f : Face n → ℝ) (a : ℝ) :
    weighted u (fun x => a * f x) = a * weighted u f := by
  simp only [weighted,mul_sum,mul_left_comm a]

theorem weighted_sum (f : Face n → ℝ) :
    ∑ u, weighted u f = volumeWeight n * ∑ x, f x := by
  unfold weighted
  rw [sum_comm]
  simp only [← sum_mul,pulse_sum,mul_sum]

theorem coins_pos (u : Face n) (V : Finset (Vertex n)) : 0 ≤ coins u V :=
  sum_nonneg fun _ _ => pulse_pos _ _

theorem sum_given (u : Face n) (s : Finset (Site n)) :
    ∑ e ∈ s, coins u (give s e) = ∑ v, pulse u v.1 * (senders s v).card := by
  unfold coins
  rw [show (∑ e ∈ s, ∑ v ∈ give s e, pulse u v.1) =
      ∑ e ∈ s, ∑ v, if v ∈ give s e then pulse u v.1 else 0 by simp]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem coin_off (u : Face n) (s : Finset (Site n)) (he : e ∈ s)
    (ht : e ∉ watched u s) : coins u (give s e) = 0 := by
  have h : M + 32 < rho u e.1 := lt_of_not_ge fun hh => ht (watched_mem.mpr ⟨he,hh⟩)
  apply sum_eq_zero
  intro v hv
  have h₁ := give_near hv
  rw [rho_symm] at h₁
  have := rho_tri u v.1 e.1
  exact pulse_off (by omega)

theorem Allocation.spent (h : Allocation t A) (u : Face n) :
    ∑ e ∈ t, coins u (A e) + coins u (holes t A) = coins u univ := by
  have hd : (↑t : Set (Site n)).PairwiseDisjoint A := by
    intro e he f hf hn
    exact disjoint_left.mpr fun _ hv hw => hn (h.unique e he f hf _ hv hw)
  unfold coins holes used
  rw [← sum_biUnion hd,add_comm]
  exact sum_sdiff (subset_univ _)

theorem Allocation.balance (h : Allocation (watched u s) A) :
    weighted u (charge s) = ∑ e ∈ watched u s, changeFee u s A e -
      coins u (holes (watched u s) A) := by
  have he : weighted u (charge s) =
      ∑ v, pulse u v.1 * (senders s v).card - coins u univ := by
    rw [weighted,coins,← sum_sub_distrib]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [charge,Gap.balance,mul_sum,mul_sub,mul_one]
  have hw : ∑ e ∈ watched u s, coins u (give s e) = ∑ e ∈ s, coins u (give s e) :=
    sum_subset (f := fun e => coins u (give s e)) (filter_subset _ _ : watched u s ⊆ s) (fun _ => coin_off u s)
  unfold changeFee
  rw [he,sum_sub_distrib,hw,sum_given,← h.spent]
  ring

end Kagome.Gap

namespace Kagome.Gap

/-! Cover the interior failures of the tiling by unused vertices.
Geometric bounds on multiplicities apply independently of the torus size. -/

variable {n : ℕ} {s t : Finset (Site n)} {u x : Face n} {e : Site n}
    {A : Site n → Finset (Vertex n)}

def Active (u : Face n) (s : Finset (Site n)) :=
  ∃ x, rho u x ≤ M ∧ Bad x radius s

def sparse (u : Face n) (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) (x : Face n) :=
  flag (rho u x ≤ M/2 ∧ ¬ Dense t A x)

theorem sparse_pos (u : Face n) (t : Finset (Site n)) (A : Site n → Finset (Vertex n))
    (x : Face n) : 0 ≤ sparse u t A x := flag_pos _

theorem sparse_single (u x : Face n) (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) :
    pulse u x * sparse u t A x ≤
      ∑ v ∈ holes t A, if x ∈ box v.1 depth then 2 * pulse u v.1 else 0 := by
  have hp (v : Vertex n) (_ : v ∈ holes t A) :
      0 ≤ if x ∈ box v.1 depth then 2 * pulse u v.1 else 0 := by
    split
    · exact mul_nonneg (by norm_num) (pulse_pos _ _)
    · exact le_rfl
  unfold sparse flag
  split
  next h =>
    obtain ⟨hx,hd⟩ := h
    obtain ⟨v,hv⟩ := not_forall.mp hd
    obtain ⟨hr,hu⟩ := not_imp.mp hv
    have hv' : v ∈ holes t A := mem_sdiff.mpr ⟨mem_univ v,hu⟩
    refine le_trans ?_ (single_le_sum hp hv')
    rw [ite_eq_left (box_mem.mpr ((rho_symm _ _).trans_le hr)),mul_one]
    exact pulse_pair hx hr
  · rw [mul_zero]; exact sum_nonneg hp

theorem sparse_cost (u : Face n) (t : Finset (Site n)) (A : Site n → Finset (Vertex n)) :
    weighted u (sparse u t A) ≤ 2^46 * coins u (holes t A) := by
  refine le_trans (sum_le_sum fun _ _ => sparse_single u _ t A) ?_
  rw [sum_comm,coins,mul_sum]
  apply sum_le_sum
  intro v _
  have hc : (box v.1 depth).card ≤ 2^45 := (box_bound _ _).trans (by norm_num [depth,radius])
  have hc' : ((box v.1 depth).card : ℝ) * 2 ≤ 2^46 := by
    have : ((box v.1 depth).card : ℝ) ≤ 2^45 := by exact_mod_cast hc
    linarith
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc' (pulse_pos _ _)

theorem box_limit (x : Face n) : (box x M).card ≤ 2^250 :=
  (box_bound _ _).trans (by norm_num [M])

theorem weighted_box (u : Face n) (f : Face n → ℝ) :
    weighted u f = ∑ x ∈ box u M, pulse u x * f x := by
  symm
  exact sum_subset (subset_univ _) fun _ _ h => by
    rw [pulse_off (lt_of_not_ge (mt box_mem.mpr h)),zero_mul]

theorem bad_interior (h : Allocation (watched u s) A) (hx : rho u x ≤ M/2) :
    flag (Bad x radius s) ≤ sparse u (watched u s) A x := by
  by_cases hd : Dense (watched u s) A x
  · obtain ⟨a,ha,_⟩ := hd.classify h (observed s hx)
    rw [flag_no (show ¬ Bad x radius s from fun hb => hb a ha)]
    exact sparse_pos _ _ _ _
  · rw [sparse,flag_yes (And.intro hx hd)]
    exact flag_one _

theorem bad_tail (h : Allocation (watched u s) A) :
    weighted u (fun x => flag (Bad x radius s)) ≤
      weighted u (sparse u (watched u s) A) + 2^250*dust := by
  have hc : ((box u M).card:ℝ) ≤ 2^250 := by exact_mod_cast box_limit u
  rw [weighted_box,weighted_box]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc dust_pos.le))
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : rho u x ≤ M/2
  · exact (mul_le_mul_of_nonneg_left (bad_interior h hx) (pulse_pos _ _)).trans
      (le_add_of_nonneg_right dust_pos.le)
  · refine le_add_of_nonneg_of_le (mul_nonneg (pulse_pos _ _) (sparse_pos _ _ _ _)) ?_
    exact (mul_le_of_le_one_right (pulse_pos _ _) (flag_one _)).trans (pulse_tail (by omega))

end Kagome.Gap

namespace Kagome.Gap

/-! Bound the transport cost per particle. A change of allocation
in the dense interior requires a two-colour ambiguity. -/

variable {n : ℕ} {s t : Finset (Site n)} {u x : Face n} {e : Site n}
    {A : Site n → Finset (Vertex n)}

theorem fee_inside (h : Allocation (watched u s) A) (he : e ∈ watched u s)
    (hx : rho u e.1 ≤ M/2) :
    changeFee u s A e ≤ 512*eps * pulse u e.1 := by
  have h₁ : coins u (give s e) ≤ ∑ _v ∈ give s e, (1+48*eps)*pulse u e.1 :=
    sum_le_sum fun _ hv => (pulse_move hx ((give_near hv).trans (by decide))).2
  have h₂ : (∑ _v ∈ A e, (1-24*eps)*pulse u e.1) ≤ coins u (A e) :=
    sum_le_sum fun v hv => (pulse_move hx (h.close _ he v hv)).1
  rw [sum_const,give_size,nsmul_eq_mul] at h₁
  rw [sum_const,h.six e he,nsmul_eq_mul] at h₂
  unfold changeFee
  push_cast at h₁ h₂
  linarith only [h₁,h₂,mul_nonneg eps_pos.le (pulse_pos u e.1)]

theorem fee_outside (hx : M/2 < rho u e.1) :
    changeFee u s A e ≤ 6*dust := by
  have h : coins u (give s e) ≤ ∑ _v ∈ give s e, dust := by
    apply sum_le_sum
    intro v hv
    have hr := give_near hv
    rw [rho_symm] at hr
    have := rho_tri u v.1 e.1
    exact pulse_tail (by omega)
  rw [sum_const,give_size,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact (sub_le_self _ (coins_pos _ _)).trans h

theorem fee_dense (h : Allocation (watched u s) A) (he : e ∈ watched u s)
    (hx : rho u e.1 ≤ M/2) (hd : Dense (watched u s) A e.1)
    (hu : Active u s) (hj : ¬ Jump e.1 s) : changeFee u s A e = 0 := by
  obtain ⟨a,ha,hg⟩ := hd.classify h (observed s hx)
  obtain ⟨y,hy,hb⟩ := hu
  have ht : rho e.1 y + radius ≤ reach := by
    rw [rho_symm] at hx
    exact (Nat.add_le_add_right (near hx hy) _).trans (by norm_num [M,radius,reach])
  have hw := winner_pass (show ¬Bad e.1 radius s from fun h => h a ha)
  rw [changeFee,give,good_unique hw ha hj hb ht,(hg e (watched_mem.mp he).1 (by simp)).2,sub_self]

theorem fee_one (h : Allocation (watched u s) A) (hu : Active u s) (he : e ∈ watched u s) :
    changeFee u s A e ≤
      512*eps * (pulse u e.1 * (sparse u (watched u s) A e.1 + flag (Jump e.1 s))) +
      6*dust := by
  have hp := pulse_pos u e.1
  have hc := eps_pos
  have hd := dust_pos
  have hs := sparse_pos u (watched u s) A e.1
  have hj := flag_pos (Jump e.1 s)
  rcases le_or_gt (rho u e.1) (M/2) with hx | hx
  · by_cases hb : Dense (watched u s) A e.1 ∧ ¬ Jump e.1 s
    · rw [fee_dense h he hx hb.1 hu hb.2]
      positivity
    have hw : 1 ≤ sparse u (watched u s) A e.1 + flag (Jump e.1 s) := by
      by_cases hf : Jump e.1 s
      · rw [flag_yes hf]; exact le_add_of_nonneg_left hs
      rw [sparse,flag_yes (And.intro hx (show ¬ Dense (watched u s) A e.1 from
        fun hn => hb ⟨hn,hf⟩))]
      exact le_add_of_nonneg_right hj
    refine (fee_inside h he hx).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp hw) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (fee_outside hx)

theorem sum_sites (f : Face n → ℝ) (t : Finset (Site n)) (hf : ∀ x, 0 ≤ f x) :
    (∑ e ∈ t, pulse u e.1 * f e.1) ≤ 3 * weighted u f := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ t)
    (fun _ _ _ => mul_nonneg (pulse_pos _ _) (hf _))).trans_eq ?_
  rw [Fintype.sum_prod_type,weighted,mul_sum]
  simp

theorem fee_all (h : Allocation (watched u s) A) (hu : Active u s) :
    (∑ e ∈ watched u s, changeFee u s A e) ≤
      512*eps * (3 * (weighted u (sparse u (watched u s) A) +
        weighted u (fun x => flag (Jump x s)))) + 2^250 * (6*dust) := by
  refine le_trans (sum_le_sum fun _ he => fee_one h hu he) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← weighted_add]
  have hp := eps_pos
  have hd := dust_pos
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_sites (u := u) (fun x => sparse u (watched u s) A x + flag (Jump x s)) (watched u s)
      (fun _ => add_nonneg (sparse_pos _ _ _ _) (flag_pos _))) (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast watched_limit u s) (by positivity))

end Kagome.Gap

namespace Kagome.Gap

/-! A uniform inequality in each window, and its exact sum over
all translations. Exponentially small terms occur only on active windows. -/

variable {n : ℕ} {s t : Finset (Site n)} {u x : Face n} {e : Site n}
    {A : Site n → Finset (Vertex n)}

set_option exponentiation.threshold 1024
theorem cost_arithmetic {C D H I J : ℝ} (hh : 0 ≤ H) (hj : 0 ≤ J)
    (hd : D ≤ I + 2^250*dust) (hi : I ≤ 2^46 * H)
    (hc : C ≤ 512*eps * (3 * (I+J)) + 2^250 * (6*dust) - H) :
    C + 16*eta*D ≤ 200*J + ((2:ℝ)^500)⁻¹ := by
  unfold eta
  unfold eps dust at *
  linarith only [hh,hj,hd,hi,hc]

theorem cost_allocated (h : Allocation (watched u s) A) (hu : Active u s) :
    weighted u (charge s) + 16*eta * weighted u (fun x => flag (Bad x radius s)) ≤
      200 * weighted u (fun x => flag (Jump x s)) + ((2:ℝ)^500)⁻¹ := by
  rw [h.balance]
  exact cost_arithmetic (coins_pos _ _) (weighted_pos _ fun _ => flag_pos _)
    (bad_tail h) (sparse_cost _ _ _) (sub_le_sub (fee_all h hu) le_rfl)

theorem cost_inactive (hu : ¬ Active u s) :
    weighted u (charge s) + 16*eta * weighted u (fun x => flag (Bad x radius s)) ≤
      200 * weighted u (fun x => flag (Jump x s)) := by
  rw [← weighted_scale,← weighted_add,← weighted_scale,weighted_box,weighted_box]
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (pulse_pos _ _)
  have hd : ¬Bad x radius s := fun hn => hu ⟨x,box_mem.mp hx,hn⟩
  rw [flag_no hd,mul_zero,add_zero]
  by_cases hj : Jump x s
  · rw [flag_yes hj,mul_one]
    exact (charge_upper s x).trans (by norm_num)
  · rw [flag_no hj,mul_zero,charge_zero hd hj]

theorem cost_crude (u : Face n) (s : Finset (Site n)) :
    weighted u (charge s) + 16*eta * weighted u (fun x => flag (Bad x radius s)) ≤ 2^259 := by
  rw [← weighted_scale,← weighted_add,weighted_box]
  refine le_trans (b := ∑ _x ∈ box u M, (166:ℝ)) ?_ ?_
  · apply sum_le_sum
    intro x _
    have hh := (mul_le_of_le_one_right (show 0 ≤ 16*eta from
      mul_nonneg (by norm_num) eta_pos.le) (flag_one (Bad x radius s))).trans
      (mul_le_of_le_one_right (by norm_num) eta_one)
    refine (mul_le_mul_of_nonneg_left (add_le_add (charge_upper s x) hh) (pulse_pos _ _)).trans ?_
    linarith only [pulse_le u x]
  · rw [sum_const,nsmul_eq_mul]
    have : ((box u M).card:ℝ) ≤ 2^250 := by exact_mod_cast box_limit u
    exact (mul_le_mul_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 166)).trans (by norm_num)

theorem cost_window (u : Face n) (s : Finset (Site n)) :
    weighted u (charge s) + 16*eta * weighted u (fun x => flag (Bad x radius s)) ≤
    200 * weighted u (fun x => flag (Jump x s)) +
      ((2:ℝ)^500)⁻¹ * flag (Active u s) + 2^259 * flag (blocked u s) := by
  have hj := weighted_pos u (f := fun x => flag (Jump x s)) (fun _ => flag_pos _)
  have ha := flag_pos (Active u s)
  have hb := flag_pos (blocked u s)
  by_cases hu : Active u s
  · rw [flag_yes hu,mul_one]
    by_cases hr : Ready u s
    · obtain ⟨A,hA⟩ := hr
      exact (cost_allocated hA hu).trans (le_add_of_nonneg_right (by positivity))
    · rw [flag_yes (show blocked u s from hr),mul_one]
      exact (cost_crude u s).trans (le_add_of_nonneg_left (by positivity))
  · exact (cost_inactive hu).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem active_limit (s : Finset (Site n)) :
    ∑ u, flag (Active u s) ≤ 2^250 * ∑ x, flag (Bad x radius s) := by
  have hp (x : Face n) : 0 ≤ flag (Bad x radius s) := flag_pos _
  calc
    _ ≤ ∑ u, ∑ x ∈ box u M, flag (Bad x radius s) := by
      apply sum_le_sum
      intro u _
      by_cases hu : Active u s
      · rw [flag_yes hu]
        obtain ⟨x,hx,hd⟩ := hu
        exact (flag_yes hd).symm.trans_le
          (single_le_sum (f := fun x => flag (Bad x radius s)) (fun _ _ => hp _) (box_mem.mpr hx))
      · rw [flag_no hu]; exact sum_nonneg fun _ _ => hp _
    _ ≤ _ := (sum_box_le M hp).trans (mul_le_mul_of_nonneg_right
      (by norm_num [M]) (sum_nonneg fun _ _ => hp _))

theorem divide_window {Z C D J A B : ℝ}
    (hz : 1 ≤ Z) (hd : 0 ≤ D) (hb : 0 ≤ B) (ha : A ≤ 2^250*D)
    (hc : Z*C + 16*eta*(Z*D) ≤ 200*(Z*J) + ((2:ℝ)^500)⁻¹*A + 2^259*B) :
    C + 15*eta*D ≤ 200*J + 2^259*B := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hz)
  have h₁ := le_mul_of_one_le_left hd hz
  have h₂ := le_mul_of_one_le_left hb hz
  unfold eta at *
  linarith only [hc,ha,h₁,h₂,hd]

theorem deterministic (s : Finset (Site n)) :
    6*((s.card:ℝ)-filled n) + 15*eta*(∑ x, flag (Bad x radius s)) ≤
      200*(∑ x, flag (Jump x s)) + 2^259*(∑ x, flag (blocked x s)) := by
  have h := sum_le_sum (s := univ) fun u _ => cost_window u s
  simp only [sum_add_distrib,← mul_sum,weighted_sum,charge_total] at h
  exact divide_window (weight_one n) (sum_nonneg fun _ _ => flag_pos _)
    (sum_nonneg fun _ _ => flag_pos _) (active_limit s) h

end Kagome.Gap

namespace Kagome.Gap

/-! The particle versus defect estimate, for arbitrary vectors.
No normalization or particle-number hypothesis is used. -/

variable {n : ℕ}

theorem flag_sum (ψ : Wave (Site n)) (E : Face n → Event (Site n)) :
    ∑ s, (∑ x, flag (E x s)) * ‖ψ s‖^2 = ∑ x, weight ψ (E x) := by
  simp only [sum_mul,weight,flag,ite_mul,one_mul,zero_mul]
  rw [sum_comm]

theorem expected (ψ : Wave (Site n)) :
    6*(rayleigh (number (Site n)) ψ - filled n * ‖ψ‖^2) + 15*eta*defect ψ ≤
      200*jumps ψ + 2^259*(∑ x, weight ψ (blocked x)) := by
  rw [number_form,wave_mass,defect,jumps,← flag_sum,← flag_sum,← flag_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  simpa only [add_mul,sub_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (deterministic s) (sq_nonneg ‖ψ s‖)

theorem blocked_total (hl : Large n) (ψ : Wave (Site n)) :
    ∑ x, weight ψ (blocked x) ≤ K₀ * (2^250*rayleigh (F n) ψ) := by
  refine (sum_le_sum fun x _ => blocked_le hl x ψ).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_energy ψ (2*M)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [M]) (F_nonneg ψ))) K₀_pos.le

theorem K₀_budget (p : ℕ) (hp : p ≤ 4096) : (2:ℝ)^p ≤ K₀ :=
  (pow_le_pow_right₀ (by norm_num) hp).trans K₀_large

set_option exponentiation.threshold 1024 in
theorem absorb {X D F J B : ℝ} (hd : 0 ≤ D) (hf : 0 ≤ F)
    (he : 6*X + 15*eta*D ≤ 200*J + 2^259*B)
    (hj : J ≤ ((2:ℝ)^100)⁻¹ * D + 2^30 * F)
    (hb : B ≤ K₀ * (2^250*F)) : X + eta*D ≤ K*F := by
  have hk : K₀*F ≤ K*F := by
    rw [K,sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K₀_pos.le K₀_one) hf
  have hf' := mul_le_mul_of_nonneg_right (K₀_budget 512 (by decide)) hf
  have hh := mul_le_mul_of_nonneg_right (K₀_budget 512 (by decide)) (mul_nonneg K₀_pos.le hf)
  rw [← mul_assoc K₀ K₀,← sq,← K] at hh
  unfold eta at *
  linarith only [he,hj,hb,hd,hf,hk,hf',hh]

theorem deficit_large (hl : Large n) (ψ : Wave (Site n)) : deficit n ψ (defect ψ) :=
  absorb (defect_pos ψ) (F_nonneg ψ) (expected ψ) (sum_jumps ψ) (blocked_total hl ψ)

end Kagome.Gap
