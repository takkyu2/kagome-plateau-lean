module

public import Kagome.IncidenceKernel

/-!
# Winding and maximal occupation

The three straight families of noncontractible paths constrain the
residual degree. The perimeter estimates force saturation of a packing
bound at maximum particle number. The only full packings are the three
colour classes.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kagome.Jet

/-! Transverse coordinates and closed straight lines, with a second
parallel line one step away for the detours. -/

variable {n : ℕ} {x y : Face n} {i j : ℕ}

def band (n : ℕ) (v : Fin 3) : Face n →+ Coord n where
  toFun x := if v = 0 then x.2 else if v = 1 then x.1 else -(x.1+x.2)
  map_zero' := by simp
  map_add' := by
    intros
    simp only [Prod.fst_add,Prod.snd_add]
    split <;> [rfl; split <;> [rfl; abel]]

@[simp] theorem band_dir (v : Fin 3) : band n v (dir v) = 0 := by
  fin_cases v <;> simp [band,dir]

@[simp] theorem band_next (v : Fin 3) : band n v (dir (v+1)) = -1 := by
  fin_cases v <;> norm_num [band,dir,Fin.reduceFinMk]

@[simp] theorem band_prev (v : Fin 3) : band n v (dir (v+2)) = 1 := by
  fin_cases v <;> norm_num [band,dir,Fin.reduceFinMk]

@[simp] theorem next_band (v : Fin 3) : band n (v+1) (dir v) = 1 := by
  fin_cases v <;> norm_num [band,dir,Fin.reduceFinMk]

theorem band_adj (v : Fin 3) :
    band n v x = band n v y → band n (v+1) x = band n (v+1) y → x = y := by
  fin_cases v <;> norm_num [band,Fin.reduceFinMk,Prod.ext_iff]
  · exact fun h h' => ⟨h',h⟩
  · intro h h'
    rw [h,add_left_inj,neg_inj] at h'
    exact ⟨h,h'⟩
  · intro h h'
    rw [h',add_right_inj,neg_inj] at h
    exact ⟨h,h'⟩

def march (x : Face n) (v : Fin 3) (i : ℕ) := x + i • dir v

@[simp] theorem march_zero (x : Face n) (v : Fin 3) : march x v 0 = x := by simp [march]

@[simp] theorem march_side (x : Face n) (v : Fin 3) : march x v (side n) = x := by
  have hz : (side n : Coord n) = 0 := ZMod.natCast_self _
  rw [march]
  have he : ((side n) : Face n) = 0 := by
    exact Prod.ext (by rw [Prod.fst_natCast,hz]; rfl) (by rw [Prod.snd_natCast,hz]; rfl)
  rw [nsmul_eq_mul,he,zero_mul,add_zero]

theorem march_succ (x : Face n) (v : Fin 3) (i : ℕ) :
    march x v (i+1) = tip (march x v i,v) := by simp [march,tip,add_smul,add_assoc]

@[simp] theorem band_march (v : Fin 3) (i : ℕ) :
    band n v (march x v i) = band n v x := by rw [march,map_add,map_nsmul,band_dir,smul_zero,add_zero]

theorem march_inj (v : Fin 3) (hi : i < side n) (hj : j < side n)
    (he : march x v i = march x v j) : i = j := by
  have h := congrArg (band n (v+1)) he
  rw [march,march,map_add,map_add,map_nsmul,map_nsmul,next_band,add_right_inj,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h
  have g := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using g

theorem reach (v : Fin 3) (he : band n v x = band n v y) :
    ∃ i < side n, march x v i = y := by
  let z := band n (v+1) y - band n (v+1) x
  refine ⟨z.val,ZMod.val_lt _, band_adj v (by simp [he]) ?_⟩
  rw [march,map_add,map_nsmul,next_band,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  unfold z
  abel

def bend (x : Face n) (v : Fin 3) := x - dir (v+2)

@[simp] theorem bend_tip (x : Face n) (v : Fin 3) : tip (bend x v,v+2) = x :=
  sub_add_cancel _ _

theorem bend_next (x : Face n) (v : Fin 3) : tip (tip (x,v),v+1) = bend x v := by
  have h : (dir v : Face n) + dir (v+1) + dir (v+2) = 0 := by
    fin_cases v <;> norm_num [dir,Fin.reduceFinMk,Prod.ext_iff]
  change x + dir v + dir (v+1) = x - dir (v+2)
  rw [add_assoc,eq_sub_iff_add_eq,add_assoc,h,add_zero]

theorem wind_turn (n : ℕ) (v : Fin 3) :
    wind n v + wind n (v+1) + wind n (v+2) = 0 := by
  fin_cases v <;> norm_num [wind,axes,Fin.reduceFinMk]

theorem bend_step (x : Face n) (v : Fin 3) :
    - step (bend x v,v+2) + - step (tip (x,v),v+1) = step (x,v) := by
  simp only [step,bend_tip,bend_next,along,diff]
  have h := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,wind_turn] :
    wind n v + (wind n (v+1) + wind n (v+2)) = 0)
  rw [h]
  abel

end Kagome.Jet

namespace Kagome.Jet

/-! A straight step is split at the occupied vertex of its elementary
triangle, if any. These vertices are distinct along a whole row. -/

variable {n k d e : ℕ} {P R : Tensor (Label n)} {x y z : Face n}
  {S : Finset (Face n)} {A B : Action (Label n)} {v : Fin 3}

structure Leg (P : Tensor (Label n)) (x y : Face n) (A : Action (Label n)) (d : ℕ) : Prop where
  trip : Transit x y A
  cap : Cap A d P

theorem Leg.zero (P : Tensor (Label n)) (x : Face n) : Leg P x x 0 0 :=
  ⟨Transit.zero _,by simp [Cap]⟩

theorem Leg.one (h : Periodic k P) (x : Face n) (v : Fin 3) :
    Leg P x (tip (x,v)) (step (x,v)) 1 := ⟨Transit.step _,h.cap _⟩

theorem Leg.neg (h : Leg P x y A d) : Leg P y x (-A) d := ⟨h.trip.neg,h.cap.neg⟩

theorem Leg.add (h : Leg P x y A d) (g : Leg P y z B e) :
    Leg P x z (A+B) (d+e) := ⟨h.trip.add g.trip,
    h.cap.combine g.cap (span_comm h.trip.mem g.trip.mem)⟩

theorem Leg.discount (h : Leg P x y A d) (hp : Pure k R) (hc : Discount S P R)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ a, Leg R x y A a ∧ a + 2 ≤ d :=
  ⟨order A R,⟨h.trip,(hp.cap h.trip.mem).exact⟩,hc hx hy hne h.trip h.cap⟩

def spot (S : Finset (Face n)) (x : Face n) : ℕ := if x ∈ S then 1 else 0

def hits (S : Finset (Face n)) (v : Fin 3) (x : Face n) := spot S x + spot S (bend x v)

def toll (S : Finset (Face n)) (v : Fin 3) (x : Face n) := 1 + spot S (bend x v)

def via (S : Finset (Face n)) (v : Fin 3) (x : Face n) := if x ∈ S then x else bend x v

theorem coord_one (n : ℕ) : (1 : Coord n) ≠ 0 := by
  have : Fact (1 < side n) := ⟨by unfold side; omega⟩
  exact one_ne_zero

theorem separate (x : Face n) (v : Fin 3) (i j : ℕ) :
    march x v i ≠ bend (march x v j) v := by
  intro he
  have hh := congrArg (band n v) he
  simp [bend] at hh
  exact coord_one n (sub_eq_self.mp hh.symm)

theorem via_inj (S : Finset (Face n)) (x : Face n) (v : Fin 3) {i j : ℕ}
    (hi : i < side n) (hj : j < side n)
    (he : via S v (march x v i) = via S v (march x v j)) : i = j := by
  unfold via at he
  split at he <;> split at he
  · exact march_inj v hi hj he
  · exact (separate x v i j he).elim
  · exact (separate x v j i he.symm).elim
  · exact march_inj v hi hj (sub_left_inj.mp he)

theorem split_at (hp : Periodic k P) (hs : Independent S) (x : Face n) (v : Fin 3) :
    (hits S v x = 0 ∧ Leg P x (tip (x,v)) (step (x,v)) (toll S v x)) ∨
    (hits S v x = 1 ∧ via S v x ∈ S ∧ ∃ A B d e,
      Leg P x (via S v x) A d ∧ Leg P (via S v x) (tip (x,v)) B e ∧
      A+B = step (x,v) ∧ d+e = toll S v x) := by
  by_cases h : x ∈ S
  · have g : bend x v ∉ S := fun ht =>
      hs (bend x v,v+2) ht (by rw [bend_tip]; exact h)
    right
    simp only [hits,toll,spot,via,ite_eq_left h,ite_eq_right g,add_zero]
    exact ⟨trivial,h,_,_,_,_,Leg.zero P x,Leg.one hp x v,zero_add _,rfl⟩
  by_cases g : bend x v ∈ S
  · right
    simp only [hits,toll,spot,via,ite_eq_right h,ite_eq_left g,zero_add]
    have ha := (Leg.one hp (bend x v) (v+2)).neg
    have hb := (Leg.one hp (tip (x,v)) (v+1)).neg
    rw [bend_tip] at ha
    rw [bend_next] at hb
    exact ⟨trivial,g,_,_,_,_,ha,hb,bend_step x v,rfl⟩
  left
  simp only [hits,toll,spot,ite_eq_right h,ite_eq_right g,add_zero]
  exact ⟨trivial,Leg.one hp x v⟩

def tripSum (x : Face n) (v : Fin 3) (l : ℕ) := along x (march x v l) + (l : ℂ) • wind n v

@[simp] theorem trip_zero (x : Face n) (v : Fin 3) : tripSum x v 0 = 0 := by simp [tripSum]

@[simp] theorem trip_side (x : Face n) (v : Fin 3) :
    tripSum x v (side n) = (side n : ℂ) • wind n v := by simp [tripSum]

theorem trip_succ (x : Face n) (v : Fin 3) (l : ℕ) :
    tripSum x v (l+1) = tripSum x v l + step (march x v l,v) := by
  simp only [tripSum,march_succ,step,Nat.cast_succ,add_smul,one_smul]
  rw [← along_add x (march x v l) (tip (march x v l,v))]
  abel

theorem straight (hp : Periodic k P) (x : Face n) (v : Fin 3) (l : ℕ) :
    Leg P x (march x v l) (tripSum x v l) l := by
  induction l with
  | zero => rw [march_zero,trip_zero]; exact Leg.zero _ _
  | succ l ih =>
    rw [trip_succ,march_succ]
    exact ih.add (Leg.one hp _ _)

end Kagome.Jet

namespace Kagome.Jet

/-! Concatenation of discounted segments. Keep the two exterior
segments intact until the row is closed. -/

variable {n k : ℕ} {T : Finset (Label n)} {P R : Tensor (Label n)}

def pathTotal (f : Face n → ℕ) (x : Face n) (v : Fin 3) (l : ℕ) :=
  ∑ i ∈ range l, f (march x v i)

theorem pathTotal_succ (f : Face n → ℕ) (x : Face n) (v : Fin 3) (l : ℕ) :
    pathTotal f x v (l+1) = pathTotal f x v l + f (march x v l) :=
  sum_range_succ _ _

def recordAt (S : Finset (Face n)) (x : Face n) (v : Fin 3) (i : ℕ) :=
  via S v (march x v i)

def Record (S : Finset (Face n)) (P R : Tensor (Label n)) (x : Face n) (v : Fin 3)
    (l q t : ℕ) : Prop :=
  (q = 0 ∧ Leg P x (march x v l) (tripSum x v l) t) ∨
    ∃ i j, i ≤ j ∧ j < l ∧ (2 ≤ q → i < j) ∧ recordAt S x v i ∈ S ∧ recordAt S x v j ∈ S ∧
      ∃ A B C a b c, Leg P x (recordAt S x v i) A a ∧
        Leg R (recordAt S x v i) (recordAt S x v j) B b ∧
        Leg P (recordAt S x v j) (march x v l) C c ∧
        A+B+C = tripSum x v l ∧ a+b+c + 2*q ≤ t+2

theorem Reduced.trace (h : Reduced k T P R) (x : Face n) (v : Fin 3) {l : ℕ}
    (hl : l ≤ side n) :
    Record (marks T) P R x v l
      (pathTotal (hits (marks T) v) x v l) (pathTotal (toll (marks T) v) x v l) := by
  induction l with
  | zero =>
    simp only [pathTotal,range_zero,sum_empty]
    left
    rw [march_zero,trip_zero]
    exact ⟨rfl,Leg.zero _ _⟩
  | succ l ih =>
    specialize ih (by omega)
    rw [pathTotal_succ,pathTotal_succ]
    rcases split_at h.minimal.per h.independent (march x v l) v with ⟨hz,hw⟩|⟨ho,hm,D,E,d,e,hd,he,hs,ht⟩
    · rw [hz,add_zero]
      rcases ih with ⟨hq,ha⟩|⟨i,j,hij,hj,hq,hi',hj',A,B,C,a,b,c,ha,hb,hc,he,hbnd⟩
      · left
        rw [trip_succ,march_succ]
        exact ⟨hq,ha.add hw⟩
      · right
        refine ⟨i,j,hij,by omega,hq,hi',hj',A,B,C+step (march x v l,v),a,b,
          c+toll (marks T) v (march x v l),ha,hb,?_,?_,by omega⟩
        · rw [march_succ]; exact hc.add hw
        · rw [trip_succ,← he,← add_assoc]
    · rw [ho]
      right
      rcases ih with ⟨hz,ha⟩|⟨i,j,hij,hj,hq,hi',hj',A,B,C,a,b,c,ha,hb,hc,heq,hbnd⟩
      · refine ⟨l,l,le_rfl,by omega,by omega,hm,hm,_,0,E,_,0,e,ha.add hd,Leg.zero _ _,?_,?_,?_⟩
        · rw [march_succ]; exact he
        · rw [trip_succ,← hs,add_zero,add_assoc]
        · omega
      · have hn : recordAt (marks T) x v j ≠ via (marks T) v (march x v l) :=
          fun g => (ne_of_lt hj) (via_inj _ _ _ (by omega : j < side n) (by omega : l < side n) g)
        obtain ⟨m,hleg,hbound⟩ := (hc.add hd).discount h.pure h.cost hj' hm hn
        refine ⟨i,l,by omega,by omega,by omega,hi',hm,A,_,E,a,b+m,e,ha,hb.add hleg,?_,?_,by omega⟩
        · rw [march_succ]; exact he
        · rw [trip_succ,← hs,← heq]; abel

def score (S : Finset (Face n)) (x : Face n) (v : Fin 3) :=
  pathTotal (hits S v) x v (side n)

def costRow (S : Finset (Face n)) (x : Face n) (v : Fin 3) :=
  pathTotal (toll S v) x v (side n)

theorem Reduced.close (h : Reduced k T P R) (x : Face n) (v : Fin 3)
    (hq : 2 ≤ score (marks T) x v) :
    order (wind n v) R + 2 * score (marks T) x v ≤ costRow (marks T) x v := by
  unfold score at *
  unfold costRow
  rcases h.trace x v le_rfl with ⟨hz,_⟩|⟨i,j,hij,hj,hij',hi',hj',A,B,C,a,b,c,ha,hb,hc,he,hbnd⟩
  · omega
  rw [march_side] at hc
  have hn : recordAt (marks T) x v j ≠ recordAt (marks T) x v i :=
    fun g => (ne_of_gt (hij' hq)) (via_inj _ _ _ hj (by omega : i < side n) g)
  obtain ⟨m,hleg,hm⟩ := (hc.add ha).discount h.pure h.cost hj' hi' hn
  have ht := (hb.add hleg).cap
  rw [show B + (C + A) = A+B+C by abel,he,trip_side] at ht
  have := (ht.unscale (side_ne _)).order_le
  omega

theorem Reduced.period_bound (h : Reduced k T P R) (v : Fin 3) :
    order (wind n v) R ≤ side n := by
  have ht := (straight h.minimal.per 0 v (side n)).cap
  rw [trip_side] at ht
  rw [← h.periods]
  exact (h.minimal.cap (wind_harmonic _ _) (ht.unscale (side_ne _))).order_le

end Kagome.Jet

namespace Kagome.Jet

/-! Average over all starting points. A fixed choice of side for
the detour already gives exactly the required average. -/

variable {n k : ℕ} {T : Finset (Label n)} {P R : Tensor (Label n)} {t : Multiset Bool}

theorem sum_spot (S : Finset (Face n)) : ∑ x, spot S x = S.card := by
  simp [spot]

theorem sum_bend (S : Finset (Face n)) (v : Fin 3) :
    ∑ x, spot S (bend x v) = S.card := by
  simp only [bend, sub_eq_add_neg]
  exact (Equiv.sum_comp (Equiv.addRight (-(dir (v+2) : Face n))) (spot S)).trans (sum_spot S)

theorem sum_rows (f : Face n → ℕ) (v : Fin 3) :
    ∑ x, pathTotal f x v (side n) = side n * ∑ x, f x := by
  have h (i : ℕ) : ∑ x, f (march x v i) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (i • (dir v : Face n))) f
  unfold pathTotal
  rw [sum_comm]
  simp only [h,sum_const,card_range,smul_eq_mul]

theorem sum_score (S : Finset (Face n)) (v : Fin 3) :
    ∑ x, score S x v = side n * (S.card + S.card) := by
  unfold score
  rw [sum_rows]
  simp only [hits,sum_add_distrib,sum_spot,sum_bend]

theorem sum_cost (S : Finset (Face n)) (v : Fin 3) :
    ∑ x, costRow S x v = side n * (side n ^ 2 + S.card) := by
  unfold costRow
  rw [sum_rows]
  simp only [toll,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,card_face,sum_bend]

theorem cost_lower (S : Finset (Face n)) (x : Face n) (v : Fin 3) :
    side n ≤ costRow S x v := by
  calc
    _ = ∑ _ ∈ range (side n), 1 := by simp
    _ ≤ costRow S x v := sum_le_sum fun _ _ => Nat.le_add_right _ _

theorem cost_upper (S : Finset (Face n)) (x : Face n) (v : Fin 3) :
    costRow S x v ≤ side n + score S x v := by
  unfold costRow score pathTotal toll hits
  rw [sum_add_distrib,sum_add_distrib (f := fun i => spot S (march x v i))]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  omega

theorem Reduced.high (h : Reduced k T P R) (v : Fin 3)
    (hd : side n ≤ order (wind n v) R + 1) : 2 * (marks T).card ≤ side n := by
  have hh (x : Face n) : score (marks T) x v ≤ 1 := by
    by_contra! hh
    have := h.close x v hh
    have := cost_upper (marks T) x v
    omega
  have b := sum_le_sum (s := univ) fun x _ => hh x
  rw [sum_score,sum_const,card_univ,card_face,smul_eq_mul,mul_one,sq,← two_mul] at b
  exact Nat.le_of_mul_le_mul_left b (by unfold side; omega)

theorem Reduced.low (h : Reduced k T P R) (v : Fin 3)
    (hd : order (wind n v) R + 2 ≤ side n) :
    side n * order (wind n v) R + 3 * (marks T).card ≤ side n ^ 2 := by
  have hh (x : Face n) : order (wind n v) R + 2 * score (marks T) x v ≤ costRow (marks T) x v := by
    by_cases hq : 2 ≤ score (marks T) x v
    · exact h.close x v hq
    have := cost_lower (marks T) x v
    omega
  have b := sum_le_sum (s := univ) fun x _ => hh x
  rw [sum_cost,sum_add_distrib,← mul_sum,sum_score,sum_const,card_univ,card_face,smul_eq_mul,
    sq,mul_assoc,mul_left_comm 2,← mul_add] at b
  have := Nat.le_of_mul_le_mul_left b (by unfold side; omega)
  rw [sq]
  omega

theorem no_winding {L s p a b c : ℕ} (hl : 9 ≤ L)
    (h₁ : 2*L^2 ≤ 6*s+6+9*p) (h₂ : 2*p ≤ a+b+c)
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L)
    (h₃ : 2*s ≤ L ∨ (L*a+3*s ≤ L^2 ∧ L*b+3*s ≤ L^2 ∧ L*c+3*s ≤ L^2)) : p = 0 := by
  rcases h₃ with h|⟨h,h',h''⟩
  · have hlow : 9*L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hl
    omega
  · have hda := Nat.mul_le_mul_right a hl
    have hdb := Nat.mul_le_mul_right b hl
    have hdc := Nat.mul_le_mul_right c hl
    have hp : p ≤ 2 := by omega
    interval_cases p <;> omega

theorem Reduced.empty (h : Reduced k T P R) (ht : Leading (pull (mask T) P) t)
    (hk : filled n ≤ k)
    (h₁ : 18 * (k - t.card) ≤ 2 * side n ^ 2 + 12 * (marks T).card + 12) : t = 0 := by
  have eq : side n ^ 2 = 3 * filled n := by unfold side filled; ring
  apply Multiset.card_eq_zero.mp
  refine no_winding (s := (marks T).card) (by unfold side; omega) (by omega) (h.total ht)
    (h.period_bound 0) (h.period_bound 1) (h.period_bound 2) ?_
  by_cases hhi : 2 * (marks T).card ≤ side n
  · exact Or.inl hhi
  have hq (v : Fin 3) : order (wind n v) R + 2 ≤ side n := by
    by_contra! hv
    exact hhi (h.high v (by omega))
  exact Or.inr ⟨h.low 0 (hq _),h.low 1 (hq _),h.low 2 (hq _)⟩

end Kagome.Jet

namespace Kagome.Jet

/-! The winding-insensitive integer distance. Minimise a bound on the
original tensor over all harmonic corrections. Distinct endpoints cost at
least one, so an extended leaf has no extra preimage. -/

variable {n k : ℕ} {P : Tensor (Label n)} {x y : Face n} {T : Finset (Label n)}
  {t : Multiset Bool}

def feasible (P : Tensor (Label n)) (x y : Face n) (d : ℕ) : Prop :=
  (d = 0 → x = y) ∧ ∃ A, Leg P x y A d

theorem possible (h : Pure k P) (x y : Face n) : ∃ d, feasible P x y d :=
  ⟨k+1,by simp,_,Transit.direct x y,(h.cap (along_mem _ _)).mono (Nat.le_succ _)⟩

def fare (h : Pure k P) (x y : Face n) := Nat.find (possible h x y)

theorem fare_min (h : Pure k P) {d : ℕ} (g : feasible P x y d) : fare h x y ≤ d :=
  Nat.find_min' (possible h x y) g

theorem fare_leg (h : Pure k P) (x y : Face n) : feasible P x y (fare h x y) :=
  Nat.find_spec (possible h x y)

theorem fare_symm (h : Pure k P) (x y : Face n) : fare h x y ≤ fare h y x := by
  obtain ⟨he,A,ha⟩ := fare_leg h y x
  exact fare_min h ⟨fun h => (he h).symm,_,ha.neg⟩

def surface (h : Pure k P) : Metric (Face n) where
  dist := fare h
  self x := Nat.eq_zero_of_le_zero (fare_min h ⟨fun _ => rfl,_,Leg.zero _ _⟩)
  symm x y := le_antisymm (fare_symm h _ _) (fare_symm h _ _)
  triangle x y z := by
    obtain ⟨he,A,ha⟩ := fare_leg h x y
    obtain ⟨hf,B,hb⟩ := fare_leg h y z
    exact fare_min h ⟨fun hz => (he (by omega)).trans (hf (by omega)),_,ha.add hb⟩

theorem surface_sep (h : Pure k P) : (surface h).separated :=
  fun x y => (fare_leg h x y).1

theorem surface_step (h : Periodic k P) (e : Site n) :
    (surface h.pure).dist e.1 (tip e) ≤ 1 :=
  fare_min h.pure ⟨by simp,_,Transit.step _,h.cap e⟩

def active (T : Finset (Label n)) := insert (0 : Face n) (marks T)

def origin (T : Finset (Label n)) : ↥(active T) := ⟨0,mem_insert_self _ _⟩

def focus (T : Finset (Label n)) (x : ↥(active T)) : Label n := Sum.inl x.val

theorem active_iff (h : base n ⊆ T) : x ∈ active T ↔ Sum.inl x ∈ T := by
  by_cases hx : x = 0
  · simp [hx,active,root_mem h]
  · simp [active,marks_mem,hx]

theorem active_image (T : Finset (Label n)) :
    (required {0} (active T)).image Subtype.val = marks T := by
  rw [required_image]
  ext x
  simp [active,marks_mem]
  tauto

def portion (T : Finset (Label n)) (P : Tensor (Label n)) (t : Multiset Bool) :=
  pull (focus T) (takeWind n t (pull (mask T) P))

theorem Minimal.portion_ne (h : Minimal k T P) (ht : Leading (pull (mask T) P) t) :
    portion T P t ≠ 0 := by
  obtain ⟨m,hm⟩ := Function.ne_iff.mp ht.ne
  have hin : Inside (univ.image (focus T)) m := by
    intro a ha
    have hi := mask_support h.per.root
      (m := m+t.map Sum.inr) (T := T) hm a (Multiset.mem_add.mpr (.inl ha))
    cases a with
    | inr b => exact (root_away (ht.free b) hm ha).elim
    | inl x => exact mem_image.mpr ⟨⟨x,(active_iff h.incl).mpr hi⟩,mem_univ _,rfl⟩
  obtain ⟨a,_,he⟩ := hin.preimage
  exact fun g => hm (by rw [← he]; exact congrFun g a)

theorem Minimal.portion_ess (h : Minimal k T P) (t : Multiset Bool) :
    Essential (required {0} (active T)) (portion T P t) := by
  intro m hm i hi
  have hx : i.val ∈ marks T := by
    rw [← active_image]
    exact mem_image_of_mem _ hi
  have he := h.ess (m.map (focus T) + t.map Sum.inr) hm (Sum.inl i.val)
    (mem_image_of_mem _ hx)
  rcases Multiset.mem_add.mp he with he|he
  · obtain ⟨j,hj,hij⟩ := Multiset.mem_map.mp he
    exact (show j = i from Subtype.ext (Sum.inl.inj hij)) ▸ hj
  · simp at he

theorem Minimal.portion_allowed (h : Minimal k T P) (ht : Leading (pull (mask T) P) t) :
    Allowed (origin T) ((surface h.per.pure).induce Subtype.val) (k-t.card) (portion T P t) := by
  refine ⟨?_,?_,?_⟩
  · have g := ((h.per.pure.pull (mask T)).sectionAt (t.map Sum.inr)).pull (focus T)
    rw [Multiset.card_map] at g
    exact g
  · unfold portion takeWind
    rw [← pull_D,← mul_apply_eq_comp,(section_comm (D_mem _) _).eq,mul_apply_eq_comp]
    change pull _ (sectionAt _ (D (Sum.inl 0) (pull (mask T) P))) = 0
    rw [mask_root h.incl h.per.root,map_zero,map_zero]
  · intro i j
    obtain ⟨A,ha⟩ := (fare_leg h.per.pure j.val i.val).2
    have g := (mask_transit h.incl ha.trip ((active_iff h.incl).mp j.property)
      ((active_iff h.incl).mp i.property)).cap ha.cap
    have b := cap_after g (section_comm ha.trip.mem (t.map Sum.inr))
    have e := cap_agree b (span_comm ha.trip.mem (along_mem j.val i.val)) (ha.trip.free ht.free)
    rw [show fare h.per.pure j.val i.val = fare h.per.pure i.val j.val from
      (surface h.per.pure).symm _ _] at e
    exact Cap.pull_diff (focus T) e

theorem Minimal.portion_span (h : Minimal k T P) (ht : Leading (pull (mask T) P) t) :
    portion T P t ∈ markedSpan (origin T) ((surface h.per.pure).induce Subtype.val)
      (k-t.card) (required {0} (active T)) :=
  peel (K := k+1) (fun m _ => complete m) (h.portion_allowed ht)
    (h.portion_ne ht) (h.portion_ess t) (by omega) (by omega)

end Kagome.Jet

namespace Kagome.Jet

/-! Count mixed straight lines by transitions of both signs.
A pair of opposite monochromatic rows forces the next direction to
contribute at least twice the side length. -/

variable {n : ℕ} {f : Face n → Bool} {v : Fin 3} {b : Bool}

def change (f : Face n → Bool) (e : Site n) : ℕ := if f e.1 = f (tip e) then 0 else 1

def perimeter (f : Face n → Bool) := ∑ e, change f e

def slice (f : Face n → Bool) (v : Fin 3) := ∑ x, change f (x,v)

def stripes (f : Face n → Bool) (v : Fin 3) (b : Bool) :=
  univ.filter fun r => ∃ x, f x = b ∧ band n v x = r

def mixed (f : Face n → Bool) (v : Fin 3) := stripes f v false ∩ stripes f v true

def falls (f : Face n → Bool) (v : Fin 3) (b : Bool) :=
  univ.filter fun x => f x = b ∧ f (tip (x,v)) ≠ b

theorem perimeter_sum (f : Face n → Bool) :
    perimeter f = slice f 0 + slice f 1 + slice f 2 := by
  rw [perimeter,Fintype.sum_prod_type,sum_comm,Fin.sum_univ_three]
  rfl

theorem slice_le (f : Face n → Bool) (v : Fin 3) : slice f v ≤ perimeter f := by
  rw [perimeter_sum]
  fin_cases v <;> simp only [Fin.reduceFinMk] <;> omega

theorem falls_card (f : Face n → Bool) (v : Fin 3) :
    slice f v = (falls f v false).card + (falls f v true).card := by
  unfold slice falls
  rw [card_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold change
  cases f x <;> cases f (tip (x,v)) <;> simp

theorem stripe_mem {r : Coord n} :
    r ∈ stripes f v b ↔ ∃ x, f x = b ∧ band n v x = r := by simp [stripes]

theorem mixed_iff {r : Coord n} :
    r ∈ mixed f v ↔ ∀ b, ∃ x, f x = b ∧ band n v x = r := by
  rw [mixed,mem_inter,stripe_mem,stripe_mem]
  exact ⟨fun ⟨a,c⟩ b => by cases b <;> assumption,fun h => ⟨h false,h true⟩⟩

theorem mixed_falls (f : Face n → Bool) (v : Fin 3) (b : Bool) :
    mixed f v ⊆ (falls f v b).image (band n v) := by
  intro r hr
  obtain ⟨x,hx,ex⟩ := mixed_iff.mp hr b
  obtain ⟨y,hy,ey⟩ := mixed_iff.mp hr (!b)
  obtain ⟨l,_,hl⟩ := reach v (ex.trans ey.symm)
  by_contra h
  have g (i : ℕ) : f (march x v i) = b := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [march_succ]
      by_contra hn
      exact h (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,ih,hn⟩,(band_march v i).trans ex⟩)
  specialize g l
  rw [hl,hy] at g
  cases b <;> contradiction

theorem mixed_bound (f : Face n → Bool) (v : Fin 3) :
    2 * (mixed f v).card ≤ slice f v := by
  rw [falls_card,two_mul]
  exact Nat.add_le_add ((card_le_card (mixed_falls _ _ _)).trans card_image_le)
    ((card_le_card (mixed_falls _ _ _)).trans card_image_le)

theorem cross_band (x : Face n) (v : Fin 3) (r : Coord n) :
    ∃ y, band n v y = band n v x ∧ band n (v+1) y = r := by
  refine ⟨march x v (r - band n (v+1) x).val,band_march _ _,?_⟩
  rw [march,map_add,map_nsmul,next_band,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  abel

theorem thin_profile (hf : perimeter f < 18) (v : Fin 3) :
    ∃ b, 2 * (stripes f v b).card ≤ slice f v := by
  suffices ∃ b, stripes f v b ⊆ mixed f v by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,(Nat.mul_le_mul_left 2 (card_le_card hb)).trans (mixed_bound f v)⟩
  by_contra! h
  have hfull : mixed f (v+1) = univ := by
    apply eq_univ_of_forall
    intro r
    rw [mixed_iff]
    intro b
    obtain ⟨s,hs,he⟩ := not_subset.mp (h b)
    obtain ⟨x,hx,ex⟩ := stripe_mem.mp hs
    obtain ⟨y,ey,hy⟩ := cross_band x v r
    refine ⟨y,?_,hy⟩
    by_contra hn
    apply he
    rw [mixed_iff]
    intro c
    rcases show c = b ∨ c = f y from by revert hn; cases c <;> cases b <;> cases f y <;> simp with
      rfl|rfl
    · exact ⟨x,hx,ex⟩
    · exact ⟨y,rfl,ey.trans ex⟩
  have g := (mixed_bound f (v+1)).trans (slice_le _ _)
  rw [hfull,card_univ,ZMod.card] at g
  unfold side at g
  omega

end Kagome.Jet

namespace Kagome.Jet

/-! Sharp perimeter bounds. A minimal cut isolates one face. -/

variable {n : ℕ} {f : Face n → Bool} {b : Bool} {x y : Face n}

def StarAt (f : Face n → Bool) (b : Bool) (x : Face n) :=
  f x = b ∧ ∀ i, f (x+dir i) = b

def Single (f : Face n → Bool) (x : Face n) := ∀ y, f y = f x → y = x

theorem stripes_pos (hf : Function.Surjective f) (v : Fin 3) (b : Bool) :
    1 ≤ (stripes f v b).card := by
  obtain ⟨x,hx⟩ := hf b
  exact card_pos.mpr ⟨_,stripe_mem.mpr ⟨x,hx,rfl⟩⟩

theorem slice_lower (hf : Function.Surjective f) (h : perimeter f < 18) (v : Fin 3) :
    2 ≤ slice f v := by
  obtain ⟨b,hb⟩ := thin_profile h v
  have := stripes_pos hf v b
  omega

theorem six (hf : Function.Surjective f) : 6 ≤ perimeter f := by
  by_cases h : perimeter f < 18
  · rw [perimeter_sum]
    have := slice_lower hf h 0
    have := slice_lower hf h 1
    have := slice_lower hf h 2
    omega
  omega

theorem stripes_three (hs : StarAt f b x) (v : Fin 3) : 3 ≤ (stripes f v b).card := by
  let r := band n v x
  have hs₁ : r ∈ stripes f v b := stripe_mem.mpr ⟨x,hs.1,rfl⟩
  have hs₂ : r + -1 ∈ stripes f v b := stripe_mem.mpr
    ⟨_,hs.2 (v+1),by rw [map_add,band_next]⟩
  have hs₃ : r + 1 ∈ stripes f v b := stripe_mem.mpr
    ⟨_,hs.2 (v+2),by rw [map_add,band_prev]⟩
  have hsub : ({r,r + -1,r + 1} : Finset (Coord n)) ⊆ stripes f v b :=
    insert_subset hs₁ (insert_subset hs₂ (singleton_subset_iff.mpr hs₃))
  have hm : (-1 : Coord n) ≠ 1 := by
    intro he
    have g := congrArg (ZMod.castHom (dvd_mul_right 3 (n+3)) Color) he
    rw [map_neg,map_one] at g
    exact (show (-1 : Color) ≠ 1 by decide) g
  have h₁ : r ≠ r + -1 := (add_ne_left.mpr (neg_ne_zero.mpr (coord_one n))).symm
  have h₂ : r ≠ r + 1 := (add_ne_left.mpr (coord_one n)).symm
  have h₃ : r + -1 ≠ r + 1 := fun he => hm (add_left_cancel he)
  simpa [h₁,h₂,h₃] using card_le_card hsub

theorem eighteen (hs : ∀ b, ∃ x, StarAt f b x) : 18 ≤ perimeter f := by
  by_contra! hn
  have hv (v : Fin 3) : 6 ≤ slice f v := by
    obtain ⟨b,hb⟩ := thin_profile hn v
    obtain ⟨x,hx⟩ := hs b
    have := stripes_three hx v
    omega
  have := hv 0
  have := hv 1
  have := hv 2
  rw [perimeter_sum] at hn
  omega

theorem stripes_pair (hf : Function.Surjective f) (v : Fin 3)
    (h : (stripes f v b).card ≤ 1) (g : (stripes f (v+1) b).card ≤ 1) :
    ∃ x, Single f x := by
  obtain ⟨x,hx⟩ := hf b
  refine ⟨x, fun y hy => band_adj v ?_ ?_⟩
  · exact card_le_one_iff.mp h (stripe_mem.mpr ⟨y,hy.trans hx,rfl⟩)
      (stripe_mem.mpr ⟨x,hx,rfl⟩)
  · exact card_le_one_iff.mp g (stripe_mem.mpr ⟨y,hy.trans hx,rfl⟩)
      (stripe_mem.mpr ⟨x,hx,rfl⟩)

theorem single_of_six (hf : Function.Surjective f) (hs : perimeter f ≤ 6) :
    ∃ x, Single f x := by
  have h : perimeter f < 18 := by omega
  have h₀ := slice_lower hf h 0
  have h₁ := slice_lower hf h 1
  have h₂ := slice_lower hf h 2
  obtain ⟨a,ha⟩ := thin_profile h 0
  obtain ⟨b,hb⟩ := thin_profile h 1
  obtain ⟨c,hc⟩ := thin_profile h 2
  rw [perimeter_sum] at hs
  rcases show a = b ∨ b = c ∨ c = a from
      (show ∀ x y z : Bool, x = y ∨ y = z ∨ z = x by decide) a b c with e|e|e
  · subst b; exact stripes_pair (b := a) hf 0 (by omega) (by change (stripes f 1 a).card ≤ 1; omega)
  · subst c; exact stripes_pair (b := b) hf 1 (by omega) (by change (stripes f 2 b).card ≤ 1; omega)
  · subst a; exact stripes_pair (b := c) hf 2 (by omega) (by change (stripes f 0 c).card ≤ 1; omega)

end Kagome.Jet

namespace Kagome.Jet

/-! Each elementary triangle meets at most one cut, in two edges.
The parity proof uses the rooted path lengths. -/

variable {n : ℕ} {p : Face n → Path} {r : Path} {i j : ℕ}

def zone (p : Face n → Path) (i : ℕ) (x : Face n) := decide (i ∈ p x)

@[simp] theorem zone_in (x : Face n) : zone p i x = true ↔ i ∈ p x := by simp [zone]
@[simp] theorem zone_out (x : Face n) : zone p i x = false ↔ i ∉ p x := by simp [zone]

structure Outline (p : Face n → Path) (r : Path) : Prop where
  root : p 0 = ∅
  subset : ∀ x, p x ⊆ r
  branches : Branches p
  near : ∀ e : Site n, Hops (p e.1) (p (tip e)) ≤ 1
  used : ∀ i ∈ r, ∃ x, i ∈ p x

theorem Outline.surjective (h : Outline p r) (hi : i ∈ r) :
    Function.Surjective (zone p i) := by
  obtain ⟨x,hx⟩ := h.used _ hi
  rintro (_|_)
  · exact ⟨0,by simp [h.root]⟩
  · exact ⟨x,zone_in _ |>.mpr hx⟩

theorem Outline.min_length (h : Outline p r) (hi : i ∈ r) :
    6 ≤ perimeter (zone p i) := six (h.surjective hi)

theorem Outline.unique (h : Outline p r) (hi : i ∈ r) (hj : j ∈ r) (e : Site n)
    (ha : zone p i e.1 ≠ zone p i (tip e)) (hb : zone p j e.1 ≠ zone p j (tip e)) : i = j := by
  refine cut_unique (e := e) hi hj h.subset ((hops_comm _ _).trans_le (h.near e)) ?_ ?_
  · simp only [Cross,cut,mem_filter,mem_univ,true_and]
    exact fun he => ha (by simp [zone,he])
  · simp only [Cross,cut,mem_filter,mem_univ,true_and]
    exact fun he => hb (by simp [zone,he])

theorem hops_three (s t u : Path)
    (hs : Hops s t ≤ 1) (ht : Hops t u ≤ 1) (hu : Hops u s ≤ 1) :
    Hops s t + Hops t u + Hops u s ≤ 2 := by
  have := hops_card s t
  have := hops_card t u
  have := hops_card u s
  omega

def separation (p : Face n → Path) (e : Site n) := Hops (p e.1) (p (tip e))

theorem Outline.tri_bound (h : Outline p r) (v : Vertex n) :
    ∑ i, separation p (tri v i) ≤ 2 := by
  have ha (i : Fin 3) : Hops (p (tri v i).1) (p (tri v (i+1)).1) ≤ 1 :=
    tri_tip v i ▸ h.near (tri v i)
  rw [Fin.sum_univ_three]
  simp only [separation,tri_tip]
  exact hops_three _ _ _ (ha 0) (ha 1) (ha 2)

theorem Outline.separation_sum (h : Outline p r) (e : Site n) :
    ∑ i ∈ r, change (zone p i) e = separation p e := by
  rw [separation,← lengthOn_eq h.subset,lengthOn]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ p e.1 <;> by_cases hj : i ∈ p (tip e) <;> simp [change,zone,hi,hj]

theorem Outline.total (h : Outline p r) :
    ∑ i ∈ r, perimeter (zone p i) ≤ 2 * side n ^ 2 := by
  have hh := sum_le_sum (s := univ) fun v _ => h.tri_bound v
  rw [sum_tri,sum_const,card_univ,card_vertex,smul_eq_mul] at hh
  unfold perimeter
  rw [sum_comm]
  simp only [h.separation_sum]
  omega

theorem Outline.budget (h : Outline p r) : r.card ≤ filled n := by
  have hh := (sum_le_sum (s := r) fun i hi => h.min_length hi).trans h.total
  have he : side n ^ 2 = 3 * filled n := by unfold filled side; ring
  rw [sum_const,smul_eq_mul] at hh
  omega

theorem Outline.saturated (h : Outline p r) (hk : filled n ≤ r.card) (hi : i ∈ r) :
    ∃ x, Single (zone p i) x := by
  apply single_of_six (h.surjective hi)
  by_contra! hn
  have hh := sum_lt_sum (s := r) (f := fun _ => 6) (g := fun j => perimeter (zone p j))
    (fun _ hj => h.min_length hj) ⟨i,hi,hn⟩
  rw [sum_const,smul_eq_mul] at hh
  have he : side n ^ 2 = 3 * filled n := by unfold filled side; ring
  have := h.total
  omega

end Kagome.Jet

namespace Kagome.Jet

/-! Apart from at most one initial edge and one edge per leaf,
the cuts have length at least eighteen. -/

variable {n : ℕ} {p : Face n → Path} {r : Path} {S : Finset (Face n)} {i j : ℕ}

def terminal (p : Face n → Path) (r : Path) (S : Finset (Face n)) : Prop :=
  (∀ i ∈ r, ∃ x ∈ S, i ∈ p x) ∧
  (∀ x ∈ S, ∃ b ∈ p x, ∀ y, b ∈ p y → y = x)

def initialEdge (p : Face n → Path) (S : Finset (Face n)) (i : ℕ) :=
  (∀ x ∈ S, i ∈ p x) ∧ ∃ v, i ∈ p (0 + dir v)

theorem Outline.initial_eq (h : Outline p r) (ht : terminal p r S) (hi : i ∈ r)
    (hj : j ∈ r) (hai : initialEdge p S i) (haj : initialEdge p S j) (hle : i ≤ j) :
    i = j := by
  obtain ⟨x,hx,hij⟩ := ht.1 j hj
  obtain ⟨v,hv⟩ := haj.2
  have hg := h.branches x (0 + dir v) (hai.1 x hx) hij hle hv
  rw [zero_add] at hv hg
  exact h.unique hi hj (0,v) (by simp [tip,zone,h.root,hg]) (by simp [tip,zone,h.root,hv])

theorem Outline.small (h : Outline p r) (ht : terminal p r S)
    {leaf : Face n → ℕ} (hl : ∀ x ∈ S, leaf x ∈ p x)
    (hu : ∀ x ∈ S, ∀ y, leaf x ∈ p y → y = x)
    (hi : i ∈ r) (hi' : i ∉ S.image leaf) (hp : perimeter (zone p i) < 18) :
    initialEdge p S i := by
  have hstar (x) (hx : x ∈ S) : StarAt (zone p i) (zone p i x) x := by
    refine ⟨rfl,?_⟩
    intro v
    by_contra hn
    have hn' : zone p (leaf x) x ≠ zone p (leaf x) (x+dir v) := by
      have he : leaf x ∉ p (x+dir v) := fun he =>
        color_ne (x,v) (congrArg color (hu x hx _ he))
      simp [zone,hl x hx,he]
    exact hi' (mem_image.mpr ⟨x,hx,h.unique (h.subset x (hl x hx)) hi (x,v) hn' (Ne.symm hn)⟩)
  obtain ⟨x,hx,hix⟩ := ht.1 i hi
  have h₁ : StarAt (zone p i) true x := (zone_in x).mpr hix ▸ hstar x hx
  have h₀ (y) : ¬ StarAt (zone p i) false y := by
    intro hy
    exact hp.not_ge (eighteen (by rintro (_|_); exact ⟨y,hy⟩; exact ⟨x,h₁⟩))
  constructor
  · intro y hy
    by_contra hn
    exact h₀ y ((zone_out y).mpr hn ▸ hstar y hy)
  · by_contra! hn
    exact h₀ 0 ⟨by simp [h.root],fun v => (zone_out _).mpr (hn v)⟩

def shortEdges (p : Face n → Path) (r : Path) :=
  r.filter fun i => perimeter (zone p i) < 18

theorem Outline.short_card (h : Outline p r) (ht : terminal p r S) :
    (shortEdges p r).card ≤ S.card + 1 := by
  have hterm := ht.2
  choose! leaf hl hu using hterm
  have hbound : (shortEdges p r \ S.image leaf).card ≤ 1 := by
    have hsub (i) (hi : i ∈ shortEdges p r \ S.image leaf) :
        i ∈ r ∧ initialEdge p S i := by
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      obtain ⟨hb,hp⟩ := mem_filter.mp hi
      exact ⟨hb,h.small ht hl hu hb hi' hp⟩
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi₁,hi₂⟩ := hsub i hi
    obtain ⟨hj₁,hj₂⟩ := hsub j hj
    rcases le_total i j with he|he
    · exact h.initial_eq ht hi₁ hj₁ hi₂ hj₂ he
    · exact (h.initial_eq ht hj₁ hi₁ hj₂ hi₂ he).symm
  have hb := card_le_card (inter_subset_right (s₁ := shortEdges p r) (s₂ := S.image leaf))
  have := card_sdiff_add_card_inter (shortEdges p r) (S.image leaf)
  have hc : (S.image leaf).card ≤ S.card := card_image_le
  omega

theorem Outline.estimate (h : Outline p r) (ht : terminal p r S) :
    18*r.card ≤ 2*side n^2 + 12*S.card + 12 := by
  have hb (i) (hi : i ∈ r) :
      18 ≤ perimeter (zone p i) + 12 * (if perimeter (zone p i) < 18 then 1 else 0) := by
    have := h.min_length hi
    split <;> omega
  have ha := sum_le_sum hb
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← card_filter] at ha
  have hc := h.short_card ht
  unfold shortEdges at hc
  have := h.total
  omega

end Kagome.Jet

namespace Kagome.Jet

/-! The lifted leading term supplies the boundary budget. Combining
the budget with the two period estimates removes both winding variables
on every minimal restriction at or above close packing. -/

variable {n k l : ℕ} {P : Tensor (Label n)} {T : Finset (Label n)} {t : Multiset Bool}

theorem marked_estimate (hp : Periodic k P) {Q : Tensor ↥(active T)}
    (hm : Marked (origin T) ((surface hp.pure).induce Subtype.val)
      l (required {0} (active T)) Q) (hn : Q ≠ 0) :
    18*l ≤ 2*side n^2 + 12*(marks T).card + 12 := by
  obtain ⟨a,ha⟩ := hm
  let _ : Nonempty ↥(active T) := ⟨origin T⟩
  obtain ⟨q,hq,hs,hf,he⟩ :=
    extend_paths (surface hp.pure) Subtype.val a.path a.branches a.short
  obtain ⟨m,hm⟩ := Function.ne_iff.mp hn
  have hr : q 0 = ∅ := (hf (origin T)).trans a.root
  have hu (i) (hi : i ∈ a.edges) : ∃ x ∈ marks T, i ∈ q x := by
    obtain ⟨x,_,hx⟩ := a.prod.covers hm i hi
    rw [← hf x] at hx
    have g : x.val ≠ 0 := fun hz => by rw [hz,hr] at hx; exact notMem_empty _ hx
    exact ⟨x.val,(mem_insert.mp x.property).resolve_left g,hx⟩
  have hb : Outline q a.edges := by
    refine ⟨hr,?_,hq,fun e => (hs _ _).trans (surface_step hp e),?_⟩
    · intro x
      obtain ⟨j,hj,_⟩ := he x
      exact hj.1.trans (a.subset _)
    · intro i hi
      obtain ⟨x,_,hx⟩ := hu i hi
      exact ⟨x,hx⟩
  rw [← a.size]
  apply hb.estimate (S := marks T)
  refine ⟨hu,?_⟩
  intro x hx
  rw [← active_image] at hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,hl,hb'⟩ := ha _ hj
  exact ⟨b,by rw [hf];exact hb,fun _ hg => extend_leaf (surface_sep _) he hb hl hb' hg⟩

theorem Minimal.estimate (h : Minimal k T P) (ht : Leading (pull (mask T) P) t) :
    18*(k-t.card) ≤ 2*side n^2 + 12*(marks T).card + 12 := by
  by_contra hn
  apply h.portion_ne ht
  have he := h.portion_span ht
  generalize portion T P t = Q at he ⊢
  induction he using Submodule.span_induction with
  | mem Q hq =>
    by_contra hz
    exact hn (marked_estimate h.per hq hz)
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => rw [h₁,h₂,add_zero]
  | smul _ _ _ hg => rw [hg,smul_zero]

theorem Minimal.free (h : Minimal k T P) (hk : filled n ≤ k) : Free (pull (mask T) P) := by
  obtain ⟨R,hr⟩ := h.reduce
  obtain ⟨t,ht⟩ := leading_exists (h.per.pure.pull _) (mask_ne h.ne)
  obtain rfl := hr.empty ht hk (h.estimate ht)
  simpa [takeWind] using ht.free

def restrictFaces (n : ℕ) : Tensor (Label n) →ₗ[ℂ] Tensor (Face n) := pull Sum.inl

theorem Minimal.extend (h : Minimal k T P) (hk : filled n ≤ k) :
    ∃ Q ∈ treeSpan 0 (surface h.per.pure) k,
      restrictTo (active T) Q = restrictTo (active T) (restrictFaces n P) ∧
      Essential (marks T) Q := by
  have ht : Leading (pull (mask T) P) 0 := by
    constructor
    · simpa [takeWind] using mask_ne h.ne
    · simpa [takeWind] using h.free hk
  obtain ⟨Q,hq,he,hs⟩ := lift_span (surface_sep _) (h.portion_span ht)
  rw [active_image] at hs
  have eq : mask T ∘ focus T = Sum.inl ∘ Subtype.val :=
    funext fun i => mask_eq ((active_iff h.incl).mp i.property)
  refine ⟨Q,hq,?_,hs⟩
  rw [restrictTo,he,portion,takeWind,Multiset.map_zero,section_nil,pull_comp,eq,
    restrictFaces,pull_comp]

end Kagome.Jet

namespace Kagome.Jet

/-! Lifting and eliminating successive minimal supports yields an
unconditional description above the close-packing threshold. -/

variable {n k : ℕ} {P : Tensor (Label n)} {Q : Tensor (Face n)} {T : Finset (Label n)}

def forget (n : ℕ) : Label n → Face n := Sum.elim id fun _ => 0

def expansionSpace (n k : ℕ) := Submodule.span ℂ {R : Tensor (Label n) |
  ∃ (p : Face n → Path) (r : Path) (Q : Tensor (Face n)), r.card = k ∧
    Outline p r ∧ Product p r Q ∧ pull (forget n) Q = R}

theorem lifted_member (h : Periodic k P) (hq : Q ∈ treeSpan 0 (surface h.pure) k) :
    pull (forget n) Q ∈ expansionSpace n k := by
  induction hq using Submodule.span_induction with
  | mem Q hq =>
    by_cases hz : Q = 0
    · rw [hz,map_zero]; exact Submodule.zero_mem _
    obtain ⟨m,hm⟩ := Function.ne_iff.mp hz
    obtain ⟨a⟩ := hq
    apply Submodule.subset_span
    refine ⟨a.path,a.edges,Q,a.size,?_,a.prod,rfl⟩
    refine ⟨a.root,a.subset,a.branches,fun e => (a.short _ _).trans (surface_step h e),?_⟩
    intro i hi
    obtain ⟨x,_,hx⟩ := a.prod.covers hm i hi
    exact ⟨x,hx⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ hg => rw [map_smul]; exact Submodule.smul_mem _ _ hg

theorem forget_free (h : D 0 Q = 0) : Free (pull (forget n) Q) := by
  intro b
  rw [periodD,← pull_D,show forget n (.inr b) = 0 from rfl,h,map_zero]

theorem lifted_periodic (h : Periodic k P) (hq : Q ∈ treeSpan 0 (surface h.pure) k) :
    Periodic k (pull (forget n) Q) := by
  have g := span_allowed hq
  refine ⟨g.pure.pull _,?_,?_⟩
  · rw [← pull_D,show forget n (.inl 0) = 0 from rfl,g.root,map_zero]
  intro e
  have h₁ : Cap (along e.1 (tip e)) 1 (pull (forget n) Q) := by
    have hg := g.bound (tip e) e.1
    rw [(surface h.pure).symm] at hg
    exact Cap.pull_diff _ (hg.mono (surface_step h e))
  exact cap_agree h₁ (span_comm (along_mem _ _) (step_mem e))
    ((Transit.step e).free (forget_free g.root)).symm

theorem lift_essential (h : Essential (marks T) Q) :
    Essential (T \ base n) (pull (forget n) Q) := by
  rw [← marks_set]
  intro m hm a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp (h (m.map (forget n)) hm x hx)
  cases i with
  | inl y => exact (show y = x from he) ▸ hi
  | inr b => exact ((marks_mem.mp hx).2 he.symm).elim

theorem Minimal.agree (h : Minimal k T P) (hk : filled n ≤ k)
    (he : restrictTo (active T) Q = restrictTo (active T) (restrictFaces n P)) :
    restrictTo T (pull (forget n) Q) = restrictTo T P := by
  let f : ↥T → ↥(active T) := fun i => ⟨forget n i.val,by
    obtain ⟨x,hx⟩ := i
    cases x with
    | inl x => exact (active_iff h.incl).mpr hx
    | inr b => exact mem_insert_self _ _⟩
  have ha := congrArg (pull f) he
  rw [restrictTo,pull_comp,pull_comp,restrictFaces,pull_comp] at ha
  rw [restrictTo,pull_comp]
  have ht : mask T ∘ (Subtype.val : ↥T → Label n) = Subtype.val :=
    funext fun i => mask_eq i.property
  let g : ↥T → Label n := Sum.inl ∘ Subtype.val ∘ f
  have hg : mask T ∘ g = g :=
    funext fun i => mask_eq ((active_iff h.incl).mp (f i).property)
  have hw : pull g (pull (mask T) P) = pull Subtype.val (pull (mask T) P) := by
    apply pull_eq
    rintro ⟨x,hx⟩
    cases x with
    | inl x => rfl
    | inr b => exact (mask_root h.incl h.per.root).trans (h.free hk b).symm
  rw [pull_comp,pull_comp,hg,ht] at hw
  exact ha.trans hw

theorem Periodic.expand (h : Periodic k P) (hk : filled n ≤ k) :
    P ∈ expansionSpace n k := by
  refine eliminate (base n) (Periodic k) _ ?_ h
  intro R T hr hi hn he
  have hd : Minimal k T R := ⟨hr,hi,hn,he⟩
  obtain ⟨Q,hq,ha,hess⟩ := hd.extend hk
  exact ⟨_,lifted_member hr hq,hr.sub (lifted_periodic hr hq),hd.agree hk ha,lift_essential hess⟩

end Kagome.Jet

namespace Kagome.Jet

/-! Local colour propagation on the two triangles per cell. -/

variable {n : ℕ} {S : Finset (Face n)} {v w : Vertex n} {a b : Color} {x : Face n}

def cover (S : Finset (Face n)) (v : Vertex n) :=
  ∑ i, spot S (tri v i).1

def Paint (S : Finset (Face n)) (v : Vertex n) (a : Color) :=
  ∀ i, (tri v i).1 ∈ S ↔ color (tri v i).1 = a

def Full (S : Finset (Face n)) (x : Face n) :=
  ∀ b, cover S (x,b) = 1

theorem sum_cover (S : Finset (Face n)) : ∑ v, cover S v = 6 * S.card := by
  have h := sum_tri (fun e : Site n => spot S e.1)
  unfold cover
  rw [h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,sum_spot]
  omega

theorem Independent.unique (h : Independent S) {i j : Fin 3}
    (hi : (tri v i).1 ∈ S) (hj : (tri v j).1 ∈ S) : i = j := by
  rcases (show ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 by decide) i j with g|g|g
  · exact g
  · exact (h _ hi (by rw [tri_tip,← g]; exact hj)).elim
  · exact (h _ hj (by rw [tri_tip,← g]; exact hi)).elim

theorem cover_card (S : Finset (Face n)) (v : Vertex n) :
    cover S v = (univ.filter fun i => (tri v i).1 ∈ S).card := by
  rw [card_filter]
  rfl

theorem Independent.cover_le (h : Independent S) (v : Vertex n) : cover S v ≤ 1 := by
  rw [cover_card,card_le_one]
  exact fun _ hi _ hj => h.unique (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem Independent.all_cover (h : Independent S) (hc : S.card = filled n) (v : Vertex n) :
    cover S v = 1 := by
  refine le_antisymm (h.cover_le v) ?_
  by_contra! hn
  have g := sum_lt_sum (s := univ) (f := cover S) (g := fun _ => 1)
    (fun i _ => h.cover_le i) ⟨v,mem_univ _,hn⟩
  rw [sum_cover,sum_const,card_univ,card_vertex,smul_eq_mul,mul_one,hc] at g
  have he : side n ^ 2 = 3 * filled n := by unfold side filled; ring
  omega

theorem tri_unique_color (v : Vertex n) :
    Function.Injective (fun i => color (tri v i).1) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨tri_color v,by rw [Fintype.card_fin,ZMod.card]⟩ |>.1

theorem paint_of_cover (hc : cover S v = 1) : ∃ a, Paint S v a := by
  rw [cover_card,card_eq_one] at hc
  obtain ⟨i,hi⟩ := hc
  refine ⟨color (tri v i).1,fun j => ?_⟩
  have h : j ∈ (univ.filter fun u => (tri v u).1 ∈ S) ↔ j = i := by rw [hi,mem_singleton]
  simpa only [mem_filter,mem_univ,true_and] using h.trans (tri_unique_color v).eq_iff.symm

theorem Paint.site (hp : Paint S v a) (i : Fin 3) :
    (tip (tri v i) ∈ S ↔ color (tip (tri v i)) = a) := by
  rw [tri_tip]
  exact hp _

theorem Paint.matching (hp : Paint S v a) (hq : Paint S w b) {i j : Fin 3}
    (he : tri v i = tri w j) : a = b := by
  have h₁ := hp i
  have h₂ := hp.site i
  rw [he] at h₁ h₂
  have h₃ := h₁.symm.trans (hq j)
  have h₄ := h₂.symm.trans (hq.site j)
  rw [color_tip] at h₄
  exact (show ∀ x a b : Color, (x = a ↔ x = b) → (x+1 = a ↔ x+1 = b) → a = b by decide)
    _ _ _ h₃ h₄

theorem Full.shift (h : Full S x) (a : Color) (b c : Bool) (hp : Paint S (x,b) a) :
    Paint S (x,c) a := by
  obtain ⟨d,hd⟩ := paint_of_cover (h c)
  rwa [hp.matching hd (i:=0) (j:=0) rfl]

theorem tri_cross_one (x : Face n) :
    tri (x,false) 2 = tri (x+dir 1,true) 1 := by
  norm_num [tri,dir,Prod.ext_iff,sub_eq_add_neg,add_comm]

theorem tri_cross_both (x : Face n) :
    tri (x,false) 1 = tri (x+dir 0+dir 1,true) 2 := by simp [tri]

theorem Paint.one (hp : Paint S (x,false) a) (h : Full S (x+dir 1)) :
    Paint S (x+dir 1,false) a := by
  obtain ⟨d,hd⟩ := paint_of_cover (h true)
  rw [hp.matching hd (tri_cross_one _)]
  exact h.shift d true false hd

theorem Paint.zero (hp : Paint S (x,false) a)
    (h : Full S (x+dir 0+dir 1)) (g : Full S (x+dir 0)) :
    Paint S (x+dir 0,false) a := by
  obtain ⟨d,hd⟩ := paint_of_cover (h true)
  obtain ⟨e,he⟩ := paint_of_cover (g false)
  rwa [hp.matching hd (tri_cross_both _),← he.matching hd (tri_cross_one _)]

theorem Independent.palette (h : Independent S) (hc : S.card = filled n) :
    ∃ a, S = Kagome.palette n a := by
  have hall (x) : Full S x := fun _ => h.all_cover hc _
  obtain ⟨a,ha⟩ := paint_of_cover (hall 0 false)
  have hline (i : ℕ) : Paint S (walk 0 i 0,false) a := by
    induction i with
    | zero => simpa using ha
    | succ i ih => rw [step0]; exact ih.zero (hall _) (hall _)
  have hgrid (i j : ℕ) : Paint S (walk 0 i j,false) a := by
    induction j with
    | zero => exact hline i
    | succ j ih => rw [step1]; exact ih.one (hall _)
  refine ⟨a,?_⟩
  ext x
  have he := hgrid (row 0 x) (col 0 x)
  rw [walk_chart] at he
  exact (he 0).trans mem_palette.symm

end Kagome.Jet

namespace Kagome.Jet

/-! All saturated trees consist of one factor per hexagon of
a single colour, allowing the complementary cut at the root. -/

variable {n : ℕ} {p : Face n → Path} {r : Path} {f : Face n → Bool}
  {x : Face n} {i j : ℕ}

theorem Single.separates (h : Single f x) (e : Site n) (he : e.1 = x ∨ tip e = x) :
    f e.1 ≠ f (tip e) := by
  intro g
  have hn : tip e ≠ e.1 := fun t => color_ne e (congrArg color t)
  rcases he with rfl|rfl
  · exact hn (h _ g.symm)
  · exact hn (h _ g).symm

theorem Outline.centres (h : Outline p r) (hk : filled n ≤ r.card) :
    ∃ (a : Color) (f : ℕ → Face n), (∀ i ∈ r, Single (zone p i) (f i)) ∧
      Set.InjOn f (↑r : Set ℕ) ∧ r.image f = palette n a := by
  have he (i) (hi : i ∈ r) := h.saturated hk hi
  choose! f hf using he
  have inj : Set.InjOn f (↑r : Set ℕ) := by
    intro i hi j hj hij
    exact h.unique hi hj (f i,0)
      ((hf i hi).separates _ (Or.inl rfl)) ((hf j hj).separates _ (Or.inl hij))
  have hind : Independent (r.image f) := by
    intro e h₁ h₂
    obtain ⟨i,hi,ei⟩ := mem_image.mp h₁
    obtain ⟨j,hj,ej⟩ := mem_image.mp h₂
    have eq := h.unique hi hj e ((hf _ hi).separates e (.inl ei.symm))
      ((hf _ hj).separates e (.inr ej.symm))
    subst j
    exact color_ne e (congrArg color (ej.symm.trans ei))
  obtain ⟨a,ha⟩ := hind.palette ((card_image_iff.mpr inj).trans (le_antisymm h.budget hk))
  exact ⟨a,f,hf,inj,ha⟩

def atom (x : Face n) (e : Site n) : ℂ :=
  (if e.1 = x then 1 else 0) - (if tip e = x then 1 else 0)

def polarity (p : Face n → Path) (i : ℕ) (x : Face n) : ℂ := if i ∈ p x then -1 else 1

theorem Single.weight (h : Single (zone p i) x) (y : Face n) :
    bit p i y = bit p i x + polarity p i x * (if y = x then 0 else 1) := by
  by_cases hy : y = x
  · simp [hy]
  have hn : zone p i y ≠ zone p i x := fun g => hy (h _ g)
  by_cases ha : i ∈ p x <;> by_cases hb : i ∈ p y <;> simp [bit,polarity,zone,ha,hb,hy] at *

theorem Single.atom (h : Single (zone p i) x) (e : Site n) :
    bit p i (tip e) - bit p i e.1 = polarity p i x * Jet.atom x e := by
  rw [h.weight,h.weight e.1,Jet.atom]
  split <;> split <;> ring

theorem wind_flat_bit (hr : p 0 = ∅) (i : ℕ) (v : Fin 3) :
    Leibniz (wind n v) (mulForm (bit p i ∘ forget n)) 0 := by
  have hx (b : Bool) : Leibniz (periodD n b) (mulForm (bit p i ∘ forget n)) 0 := by
    intro P
    simp [periodD,D_mulForm,forget,bit,hr]
  unfold wind axes
  split
  · exact hx _
  split
  · exact hx _
  simpa [add_comm] using ((hx false).add (hx true)).smul (-1)

theorem Single.rule (h : Single (zone p i) x) (hr : p 0 = ∅) (e : Site n) :
    Leibniz (step e) (mulForm (bit p i ∘ forget n)) (polarity p i x * Jet.atom x e) := by
  rw [← h.atom]
  have ha : Leibniz (along e.1 (tip e)) (mulForm (bit p i ∘ forget n))
      (bit p i (tip e) - bit p i e.1) :=
    fun R => diff_mulForm _ _ _ R
  simpa only [add_zero,step] using ha.add (wind_flat_bit hr i e.2)

end Kagome.Jet

namespace Kagome.Jet

/-! Read square-free coefficients directly as spin amplitudes.
Multiplication by a signed atomic factor inserts one hexagon. -/

variable {X : Type} {n : ℕ} {x : Face n} {t : Finset (Face n)} {a : Color}

def observe (X : Type) : Tensor X →ₗ[ℂ] Wave X where
  toFun P := WithLp.toLp 2 fun s => P s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem observe_apply (P : Tensor X) (s : Finset X) :
    observe X P s = P s.val := rfl

theorem observe_coeff [DecidableEq X] (k : ℕ) (ψ : Wave X) :
    observe X (coefficients k ψ) = component k ψ :=
  PiLp.ext fun s => component_val k ψ s

theorem observe_mul [DecidableEq X] (w : X → ℂ) (P : Tensor X) (s : Finset X) :
    observe X (mulForm w P) s = ∑ e ∈ s, w e * observe X P (s.erase e) := rfl

theorem observe_unit (n : ℕ) (a : Color) :
    observe (Site n) (unit (Site n)) = tile a ∅ := by
  apply PiLp.ext
  intro s
  by_cases hs : s = ∅
  · simp [hs,unit,tile_apply,Pattern,phase]
  simp [unit,tile_apply,Pattern,hs]

theorem atom_eq (hx : color x = a) (e : Site n) :
    atom x e = if touches a e ∧ owner a e = x then
      (if color (tip e) = a then -1 else 1) else 0 := by
  subst a
  by_cases h : e.1 = x
  · subst x
    have hn : tip e ≠ e.1 := fun g => color_ne e (congrArg color g)
    simp [atom,owner,touches,hn]
  by_cases g : tip e = x
  · subst x
    have ht := (color_ne e).symm
    simp only [atom,h,ite_false,ite_true,touches,owner,ht]
    simp
  unfold atom owner
  rw [ite_eq_right h,ite_eq_right g]
  split <;> simp [h,g]

theorem atom_insert (hx : color x = a) (ht : x ∉ t)
    (s : Finset (Site n)) (e : Site n) (he : e ∈ s) :
    atom x e * tile a t (s.erase e) =
      if touches a e ∧ owner a e = x then tile a (insert x t) s else 0 := by
  rw [atom_eq hx]
  split
  next g =>
    have hy : touches a e ∧ owner a e ∈ insert x t :=
      ⟨g.1,g.2.symm ▸ mem_insert_self _ _⟩
    have h := congrArg (fun ψ : Wave (Site n) => ψ (s.erase e)) (ann_tile a (insert x t) e)
    rw [ite_eq_left hy,g.2,erase_insert ht] at h
    simpa only [ann_out (notMem_erase _ _),insert_erase he,PiLp.smul_apply,smul_eq_mul] using h.symm
  · simp

theorem insert_scaled (hx : color x = a) (ht : x ∉ t) {P : Tensor (Site n)}
    {z : ℂ} (h : observe _ P = z • tile a t) (c : ℂ) :
    observe _ (mulForm (fun e => c * atom x e) P) = (c*z) • tile a (insert x t) := by
  apply PiLp.ext
  intro s
  rw [observe_mul,h,PiLp.smul_apply,smul_eq_mul]
  conv_lhs =>
    arg 2
    ext e
    rw [PiLp.smul_apply,smul_eq_mul,mul_mul_mul_comm]
  rw [← mul_sum]
  apply congrArg ((c*z) * ·)
  rw [sum_congr rfl (atom_insert hx ht s)]
  by_cases hp : Pattern a (insert x t) s
  · obtain ⟨e,he,ho⟩ := mem_image.mp (hp.2.2.symm ▸ mem_insert_self x t : x ∈ s.image (owner a))
    rw [sum_eq_single_of_mem e he,ite_eq_left (And.intro (hp.2.1 e he) ho)]
    intro j hj hj'
    exact ite_eq_right (fun g => hj' (hp.unique hj he (g.2.trans ho.symm)))
  · simp [tile_apply,hp]

end Kagome.Jet

namespace Kagome.Jet

/-! At maximal filling the full periodic incidence kernel is the
three-dimensional space of localized-magnon crystals. -/

variable {n k : ℕ} {p : Face n → Path} {r : Path} {Q : Tensor (Face n)}
  {P : Tensor (Label n)} {a : Color} {f : ℕ → Face n} {ψ : Wave (Site n)}

theorem Product.atoms (h : Product p r Q) (hr : p 0 = ∅)
    (hf : ∀ i ∈ r, Single (zone p i) (f i)) (hc : ∀ i ∈ r, color (f i) = a)
    (hi : Set.InjOn f (↑r : Set ℕ)) :
    ∃ z : ℂ, observe _ (decode n (Jet.pull (forget n) Q)) = z • tile a (r.image f) := by
  induction h with
  | nil =>
    have hu : Jet.pull (forget n) (unit (Face n)) = unit (Label n) := by
      funext m; simp [unit]
    exact ⟨1,by rw [hu,decode,change_unit,one_smul,image_empty,observe_unit]⟩
  | @step i r Q hn h ih =>
    have him (j) (hj : j ∈ r) : j ∈ insert i r := mem_insert_of_mem hj
    obtain ⟨z,hz⟩ := ih (fun j hj => hf _ (him j hj)) (fun j hj => hc _ (him j hj))
      (fun j hj l hl => hi (him j hj) (him l hl))
    have hout : f i ∉ r.image f := by
      intro he
      obtain ⟨j,hj,heq⟩ := mem_image.mp he
      exact hn ((hi (him _ hj) (mem_insert_self _ _) heq) ▸ hj)
    have hi' := mem_insert_self i r
    rw [image_insert,pull_mulForm,decode,
      change_mulForm (step_mem (n := n)) ((hf i hi').rule hr)]
    exact ⟨_,insert_scaled (hc i hi') hout hz _⟩

theorem crystal_in (n : ℕ) (a : Color) : crystal n a ∈ crystals n := by
  have h := (crystals n).smul_mem (‖crystal n a‖ : ℂ) (omega_mem n a)
  have hn : (‖crystal n a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (crystal_ne n a)
  rwa [omega,smul_inv_smul₀ hn] at h

theorem Outline.readout (h : Outline p r) (hk : filled n ≤ r.card) (hq : Product p r Q) :
    observe _ (decode n (Jet.pull (forget n) Q)) ∈ crystals n := by
  obtain ⟨a,f,hf,hi,he⟩ := h.centres hk
  have hc (i) (hi : i ∈ r) : color (f i) = a :=
    mem_palette.mp (he ▸ mem_image_of_mem f hi)
  obtain ⟨z,hz⟩ := hq.atoms h.root hf hc hi
  rw [hz,he,← crystal_eq]
  exact (crystals n).smul_mem z (crystal_in n a)

theorem Periodic.high (h : Periodic k P) (hk : filled n ≤ k) :
    observe _ (decode n P) ∈ crystals n ∧ (filled n < k → P = 0) := by
  have he := h.expand hk
  clear h
  induction he using Submodule.span_induction with
  | mem Q hq =>
    obtain ⟨p,r,T,hs,ho,hp,rfl⟩ := hq
    exact ⟨ho.readout (hs.symm ▸ hk) hp,fun hn => (hn.not_ge (hs ▸ ho.budget)).elim⟩
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add,map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1,fun e => by rw [ha.2 e,hb.2 e,add_zero]⟩
  | smul z _ _ ha =>
    rw [map_smul,map_smul]
    exact ⟨Submodule.smul_mem _ z ha.1,fun e => by rw [ha.2 e,smul_zero]⟩

theorem component_high (h : ∀ v, incidence v ψ = 0) (hk : filled n ≤ k) :
    component k ψ ∈ crystals n ∧ (filled n < k → component k ψ = 0) := by
  obtain ⟨hp,he⟩ := encoded h k
  have ht := hp.high hk
  rw [← observe_coeff,← he]
  exact ⟨ht.1,fun g => by rw [ht.2 g,map_zero,map_zero]⟩

theorem fixed_component {X : Type} [DecidableEq X] [Fintype X] {φ : Wave X}
    (hn : number X φ = (k : ℂ) • φ) : component k φ = φ := by
  apply PiLp.ext
  intro s
  rw [component_apply]
  split
  · rfl
  next h =>
    have g := congrArg (fun u : Wave X => u s) hn
    change number X φ s = ((k : ℂ) • φ) s at g
    rw [number_apply,PiLp.smul_apply,smul_eq_mul] at g
    by_contra hh
    exact h (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ (Ne.symm hh) g))

theorem maximal_kernel :
    ψ ∈ crystals n ↔
      number _ ψ = (filled n : ℂ) • ψ ∧ ∀ v, incidence v ψ = 0 := by
  refine ⟨fun h => ⟨crystal_number h,crystal_kernel h⟩,fun ⟨hn,h⟩ => ?_⟩
  exact fixed_component hn ▸ (component_high h le_rfl).1

theorem higher_kernel (hk : filled n < k) (hn : number _ ψ = (k : ℂ) • ψ)
    (h : ∀ v, incidence v ψ = 0) : ψ = 0 :=
  (fixed_component hn).symm.trans ((component_high h hk.le).2 hk)

end Kagome.Jet
