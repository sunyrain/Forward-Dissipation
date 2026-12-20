import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Algebra of Equal-Periods.tex. The passage model, the curve and the
   recovery of the rational functions are paper arguments. -/

namespace EqualPeriods

theorem vacant (p : ℕ) (hp : 250000 ≤ p) :
    80000*(2+p/250000) < p ∧ 250000*(2+p/250000) ≤ 3*p ∧
    12*(2+p/250000) < p := by omega

theorem smaller (p h m : ℕ) (hp : 250000 ≤ p)
    (hh : 2 ≤ h) (hs : h ≤ 2+p/250000) (hm : p = h*m) :
    81 ≤ m ∧ m < p := by
  have ht : 81 ≤ m := by
    by_contra hy
    have ha := Nat.mul_le_mul_left h (show m ≤ 80 by omega)
    rw [mul_comm h 80, ← hm] at ha
    omega
  have hd := Nat.mul_le_mul_right m hh
  omega

/-- The floor appearing in the induction survives regrouping exactly. -/
theorem regroup (p h m : ℕ) (hh : 2 ≤ h) (hm : p = h*m) :
    (2+p/250000+h-1+(h-1))/h = 2+m/250000 := by
  have hi : 2+p/250000+h-1+(h-1) = p/250000+2*h := by omega
  rw [hi, Nat.add_mul_div_right _ _ (show 0 < h by omega),
    Nat.div_div_eq_div_mul, mul_comm 250000, ← Nat.div_div_eq_div_mul,
    hm, Nat.mul_div_cancel_left _ (show 0 < h by omega), add_comm]

theorem extension (p n d : ℕ) (hn : n+2*d ≤ p) :
    p ≤ 2*(p-d)-n := by omega

theorem rank_growth (p a d n r b : ℕ) (hn : n+2*d = p)
    (hd : 12*d < p) (ha : a ≤ n) (hb : n-a+1 ≤ b)
    (hsmall : 2*b ≤ p) (hr : 1+n+2*a ≤ r) (hcut : r+b ≤ 2*p) : False := by
  omega

theorem order_bound (v m : ℕ) (h : v ≤ m+2) (hz : m=0 → v=0) :
    v ≤ 3*m := by omega

theorem proper_line (d e u n : ℕ) (hn : 80000 < n) (hd : 0 < d)
    (hu : n ≤ 6*u) (he : u*e ≤ 6*d) : 100*e < d := by
  have hl := Nat.mul_le_mul_right e (show 601 ≤ u by omega)
  omega

/-- The minima with a largest entry alone already cover every other entry. -/
theorem maximum_bound {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℕ) (i : I) (hi : ∀ j, x j ≤ x i) :
    ∑ j, x j ≤ x i + ∑ j ∈ Finset.univ.erase i, min (x i) (x j) := by
  simp_rw [min_eq_right (hi _)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

theorem seven_points (d e v : ℕ) (he : 100*e < d)
    (hl : 7*d ≤ v+21*e) (hu : v ≤ 6*d) : False := by omega

theorem clearing (s j : ℕ) (hs : s ≤ 271) (hj : j ≤ 7*s+9216) :
    6*(s+j) ≤ 80000-s-j ∧ 7*(s+j) ≤ 79688 := by omega

theorem marker_degree (m n r j : ℕ) (hm : m ≤ 270) (hn : 1 ≤ n)
    (hn' : n ≤ 9216) (hr : r ≤ m) (hj : j+m+1 = n+r) :
    j ≤ n-1 ∧ 6*(m+1)+j ≤ 7*(m+1)+9216 ∧ (n-1 ≤ j → r=m) := by omega

theorem level_degree (n j q : ℕ) (hj : j ≤ n-1)
    (hq : n-1+q ≤ j) : q=0 ∧ j=n-1 := by omega

variable {K : Type*} [Field K]

theorem level (z a δ c : K) (hc : c ≠ 0) :
    1-(1-δ)/c*c+(δ*z)*a = δ*(1+z*a) := by
  rw [div_mul_cancel₀ _ hc]
  ring

theorem off_level (z a b δ c : K) :
    1-(1-δ)/c*b+(δ*z)*a = (1-b/c)+δ*(b/c+z*a) := by
  simp only [div_eq_mul_inv]
  ring

/-- Highest coefficient in z from the remaining slot. -/
theorem leading_term (a b c : K) (n : ℕ) :
    a*(-a)^n / (1-b/c)^(n+1) = (-1)^n*(a/(1-b/c))^(n+1) := by
  rw [neg_pow, div_pow, ← mul_div_assoc, pow_succ a]
  ring

theorem indicator_overlap (b y : K) (hb : b*b = b) (hz : b*y=0)
    (m n : ℕ) : b^(m+1)*y^(n+1) = 0 ∧ b^(m+1)=b := by
  have hi : b^(m+1) = b := by
    induction m with
    | zero => exact pow_one b
    | succ l ih => rw [pow_succ, ih, hb]
  exact ⟨by rw [hi, pow_succ', ← mul_assoc, hz, zero_mul], hi⟩

theorem translates {n : ℕ} (z u v : Fin n → K)
    (hz : Function.Injective z) (hu : ∀ a, u a ≠ 0)
    (h : ∀ j : Fin n, (∑ a, u a*v a*z j^(a : ℕ)) = 0) : v=0 := by
  have he : (fun a => u a * v a) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hz h
  funext a
  exact (mul_eq_zero.mp (congrFun he a)).resolve_left (hu a)


section Phases

variable {G : Type*} [AddCommGroup G] {U : Type*} [CommGroup U]

theorem invert_reading (l : List G) (η : G → U)
    (hi : ∀ k, η (-k)=(η k)⁻¹) :
    ((l.map fun k => -k).map η).prod = (l.map η).prod⁻¹ ∧
    (l.map fun k => -k).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hi, ih.1, ih.2,
      mul_inv_rev, neg_add]
    simp only [mul_comm, eq_self, and_self]

/-- Short representations using observed frequencies induce a character.
    The alphabet is included in the choice of the lists R. -/
theorem character (η : G → U) (R : G → List G) (M : ℕ)
    (hi : ∀ k, η (-k)=(η k)⁻¹)
    (hs : ∀ k, (R k).sum=k) (hl : ∀ k, (R k).length ≤ M)
    (observed : G → Prop) (hobs : ∀ k a, a ∈ R k → observed a)
    (hn : ∀ a, observed a → observed (-a))
    (hz : ∀ l : List G, (∀ a ∈ l, observed a) →
      l.length ≤ 3*M → l.sum=0 → (l.map η).prod=1) (x y : G) :
    ((R (x+y)).map η).prod = ((R x).map η).prod*((R y).map η).prod := by
  have h := invert_reading (R (x+y)) η hi
  have ht := hz (R x ++ R y ++ (R (x+y)).map fun k => -k)
  have hu : ∀ a ∈ R x ++ R y ++ (R (x+y)).map (fun k => -k), observed a := by
    intro a ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (hx|hy)|⟨z,hz',rfl⟩
    · exact hobs x a hx
    · exact hobs y a hy
    · exact hn z (hobs _ z hz')
  specialize ht hu (by simp only [List.length_append, List.length_map]
                       have hx := hl x
                       have hy := hl y
                       have hxy := hl (x+y)
                       omega) (by rw [List.sum_append, List.sum_append, h.2, hs, hs, hs, add_neg_cancel])
  simp only [List.map_append, List.prod_append, h.1] at ht
  exact (mul_inv_eq_one.mp ht).symm

end Phases

theorem dense_indicator (p a u : ℕ) (hp : p < 1536*a) (ha : a ≤ 6*u) :
    p < 9216*u ∧ 2*p^2 < 2^28*u^2 := by
  have hh : p < 9216*u := by omega
  have hq := Nat.pow_lt_pow_left hh (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow] at hq
  norm_num at hq ⊢
  omega

theorem doubling (s a b : ℕ) : a*(b*(2*(s+1)+5)) ≤ a*(b*(2*s+5))*2 := by
  rw [mul_assoc a _ 2, mul_assoc b _ 2]
  exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left b (by omega))

theorem sparse_tail (s : ℕ) (hs : 11 ≤ s) :
    250000*(54*(2*s+5)) ≤ 249997*2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, ← mul_assoc 249997]
    exact Nat.le_trans (doubling n 250000 54) (Nat.mul_le_mul_right 2 ih)

theorem sparse_fit (p a s M d : ℕ) (ha : 1536*a ≤ p) (hs : 10 ≤ s)
    (hx : 2^s*a ≤ p) (hm : M ≤ 18*(2*s+5)) (hd : 250000*d ≤ 3*p) :
    3*M*a ≤ p-d ∧ M*(2*a) ≤ p-d := by
  have hb : 250000*(54*(2*s+5))*a ≤ 249997*p := by
    by_cases h : s=10
    · subst s
      omega
    · exact (Nat.mul_le_mul_right a (sparse_tail s (by omega))).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hx)
  have hma := Nat.mul_le_mul_right a hm
  rw [mul_assoc, mul_assoc] at hb
  rw [mul_assoc] at hma
  rw [mul_assoc, ← mul_assoc M 2, mul_comm M 2, mul_assoc]
  omega

theorem place (a j : ℕ) (hj : j < 2*a) :
    a ≤ j ∨ a ≤ 2*a-(j+1) := by omega

theorem replace_slot {I : Type} [Fintype I] [DecidableEq I] (v : I → K) (j : I) :
    v j = (∑ i, v i) - ∑ i ∈ Finset.univ.erase j, v i := by
  rw [eq_sub_iff_add_eq]
  exact Finset.add_sum_erase _ _ (Finset.mem_univ j)

end EqualPeriods

#print axioms EqualPeriods.vacant
#print axioms EqualPeriods.smaller
#print axioms EqualPeriods.regroup
#print axioms EqualPeriods.extension
#print axioms EqualPeriods.rank_growth
#print axioms EqualPeriods.order_bound
#print axioms EqualPeriods.proper_line
#print axioms EqualPeriods.maximum_bound
#print axioms EqualPeriods.seven_points
#print axioms EqualPeriods.clearing
#print axioms EqualPeriods.marker_degree
#print axioms EqualPeriods.level_degree
#print axioms EqualPeriods.level
#print axioms EqualPeriods.off_level
#print axioms EqualPeriods.leading_term
#print axioms EqualPeriods.indicator_overlap
#print axioms EqualPeriods.translates
#print axioms EqualPeriods.invert_reading
#print axioms EqualPeriods.character
#print axioms EqualPeriods.dense_indicator
#print axioms EqualPeriods.doubling
#print axioms EqualPeriods.sparse_tail
#print axioms EqualPeriods.sparse_fit
#print axioms EqualPeriods.place
#print axioms EqualPeriods.replace_slot
