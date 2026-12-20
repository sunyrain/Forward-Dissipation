import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The finite cover refinement, the case counts and some algebra in
   Two-Omissions.tex. The meromorphic and interpolation arguments are on paper. -/

namespace TwoOmissions

theorem small_subset (p n : ℕ) (h : n ≤ (p-1)/2) (hp : 1 ≤ p) :
    n < p-n := by omega

theorem fiber_orders (m v : ℤ) (hm : 1 ≤ m) (hv : v ≤ 2) :
    m+v ≤ 3*m := by omega

theorem order_minor (s a b : ℤ) (h : a ≤ b) : s-b ≤ s-a := by omega

/-- With one of the t members carrying at least its share of the
    degree, a proper subspace covers at least a fraction 1/(6t). -/
theorem covering (n b t d D : ℝ) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hD : 0 < D) (hf : n*d ≤ 6*b*D) (hc : D ≤ t*d) : n ≤ 6*t*b := by
  apply le_of_mul_le_mul_right _ hD
  nlinarith only [mul_le_mul_of_nonneg_left hf ht, mul_le_mul_of_nonneg_left hc hn]

def count (m n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => ((m-1)*count m n j)/m

theorem count_bound (m n j : ℕ) :
    count m n j * m^j ≤ n*(m-1)^j := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count, pow_succ, pow_succ, mul_comm (m^j), ← mul_assoc]
    calc
      _ ≤ (m-1)*count m n j*m^j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (m-1)*(count m n j*m^j) := by ring
      _ ≤ (m-1)*(n*(m-1)^j) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem by_power (m n j z : ℕ) (h : n*(m-1)^j < z*m^j) : count m n j < z :=
  Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (count_bound m n j) h)

/- Integer tests of every exceptional small order in all four rows. -/
set_option maxHeartbeats 2000000 in
theorem small_rows : ∀ u : Fin 14,
    let k := 40 + u.val
    count 6 (4*k+4) 9 < k-7 ∧
    count 12 (3*k+3) 18 < k-17 ∧
    count 18 (2*k+4) 22 < k-22 ∧
    count 24 (k+7) 9 < k-10 := by
  decide +kernel

theorem large_rows (k : ℕ) (hk : 54 ≤ k) :
    count 6 (4*k+4) 9 < k-7 ∧
    count 12 (3*k+3) 18 < k-17 ∧
    count 18 (2*k+4) 22 < k-22 ∧
    count 24 (k+7) 9 < k-10 := by
  refine ⟨by_power _ _ _ _ ?_, by_power _ _ _ _ ?_,
    by_power _ _ _ _ ?_, by_power _ _ _ _ ?_⟩ <;> norm_num <;> omega

theorem all_rows (k : ℕ) (hk : 40 ≤ k) :
    count 6 (4*k+4) 9 < k-7 ∧
    count 12 (3*k+3) 18 < k-17 ∧
    count 18 (2*k+4) 22 < k-22 ∧
    count 24 (k+7) 9 < k-10 := by
  by_cases h : 54 ≤ k
  · exact large_rows k h
  · have hh := small_rows ⟨k-40, by omega⟩
    simp only [show 40+(k-40) = k by omega] at hh
    exact hh

theorem pruned_size (u k : ℝ) (hu : 5 ≤ u) (hv : u ≤ 24) (hk : 40 ≤ k) :
    4*k+4 < u*(k-u+3) := by
  nlinarith [mul_nonneg (show 0 ≤ u-5 by linarith)
    (show 0 ≤ k-u-2 by linarith)]

theorem two_slices (l k : ℝ) (hl : 3 ≤ l) (hu : l ≤ 4) (hk : 40 ≤ k) :
    2*k+2 < l*(k-l+2) := by
  nlinarith [mul_nonneg (show 0 ≤ l-3 by linarith)
    (show 0 ≤ k-l-1 by linarith)]

theorem only_two_exceptions (p k x y c : ℕ) (h : p ≤ 2*k+2)
    (hx : k ≤ x) (hy : k ≤ y) (he : x+y+c = p) : c ≤ 2 := by omega

theorem reserved_size (p m h : ℕ) (hp : 81 ≤ p)
    (hh : 3 ≤ h) (he : p = m*h) : m ≤ (p-1)/2 - 1 := by
  have hw := Nat.mul_le_mul_left m hh
  omega

theorem repeated_root_order (a : ℕ) (ha : 2 ≤ a) : a ≤ 2*(a-1) := by omega

theorem degree_test (m : ℕ) (hm : 3 ≤ m) :
    2*(m-2) < 2*(m-1) ∧ 2*(m-1) < 2*m := by omega

theorem one_exception_odd (k x y : ℕ) (hx : k ≤ x) (hy : k ≤ y)
    (h : x+y+1 = 2*k+1) : x = k ∧ y = k := by omega

theorem one_exception_even (k x y : ℕ) (hx : k ≤ x) (hy : k ≤ y)
    (h : x+y+1 = 2*k+2) :
    (x = k ∧ y = k+1) ∨ (x = k+1 ∧ y = k) := by omega

theorem disjoint_endpoint (p d : ℕ) (hp : 11 ≤ p)
    (hd : 1 ≤ d) (hu : d < p) :
    (2 ≤ d-1 ∧ d-1 ≤ p-2) ∨ (2 ≤ d+1 ∧ d+1 ≤ p-2) := by omega


/-- Any measured endpoint of the two support intervals must lie in both
    candidate intervals. Even if an interior product cancels, this pins down d. -/
theorem relative_start (p x y : ℕ) (hp : 11 ≤ p)
    (hx : 1 ≤ x) (hxp : x < p) (hy : 1 ≤ y) (hyp : y < p)
    (left_x : 3 ≤ x → y ≤ x) (right_x : x+3 ≤ p → x ≤ y ∧ y ≤ x+2)
    (left_y : 3 ≤ y → x ≤ y) (right_y : y+3 ≤ p → y ≤ x ∧ x ≤ y+2) :
    x = y := by omega

end TwoOmissions

#print axioms TwoOmissions.small_subset
#print axioms TwoOmissions.fiber_orders
#print axioms TwoOmissions.order_minor
#print axioms TwoOmissions.covering
#print axioms TwoOmissions.count_bound
#print axioms TwoOmissions.by_power
#print axioms TwoOmissions.small_rows
#print axioms TwoOmissions.large_rows
#print axioms TwoOmissions.all_rows
#print axioms TwoOmissions.pruned_size
#print axioms TwoOmissions.two_slices
#print axioms TwoOmissions.only_two_exceptions
#print axioms TwoOmissions.reserved_size
#print axioms TwoOmissions.repeated_root_order
#print axioms TwoOmissions.degree_test
#print axioms TwoOmissions.one_exception_odd
#print axioms TwoOmissions.one_exception_even
#print axioms TwoOmissions.disjoint_endpoint
#print axioms TwoOmissions.relative_start
