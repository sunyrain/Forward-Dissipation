import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Finite estimates and algebra from Unequal-Periods.tex. The unidentified
   square, the Fourier support argument and the probability model are
   treated in full on paper. -/

namespace UnequalPeriods

theorem periods (p r q D : ℕ) (hq : 1024*D ≤ q)
    (hr : q-D ≤ r) (hp : p ≤ q) (he : r < p) :
    1023*D ≤ r ∧ 1 ≤ p-r ∧ p-r ≤ D ∧ p.gcd r ≤ D := by
  have ha := Nat.gcd_dvd_left p r
  have hb := Nat.gcd_dvd_right p r
  have hc := Nat.le_of_dvd (show 0 < p-r by omega) (Nat.dvd_sub ha hb)
  omega

theorem vacant (p r L D : ℕ) (hp : p ≤ L+D) (hr : L ≤ r)
    (he : r < p) : p-L ≤ D ∧ p-r ≤ D ∧ r-L ≤ D-(p-r) := by omega

theorem gap_shift (j D e k l : ℕ) (he : e ≤ D) (hj : k+l+2*D < j) :
    k+l+D < j ∧ k+l+D < j-e ∧ k+l+D < j+e := by omega

theorem support_sizes (k l D : ℕ) (hk : k ≤ 8*D) (hl : l ≤ 8*D) (hd : 1 ≤ D) :
    1+1+2*D ≤ 4*D ∧ 1+l+2*D ≤ 11*D ∧ 2*l+2*D ≤ 18*D ∧
    k+D ≤ 9*D ∧ k+l+D ≤ 17*D := by omega

theorem separation (D j : ℕ) (hj : 40*D < j) :
    4*D+17*D + (4*D+8*D) < j ∧ 11*D+9*D + (4*D+8*D) < j ∧
    4*D+17*D + 11*D < j ∧ 11*D+9*D + 11*D < j := by omega

theorem root_counts (t D : ℕ) (ht : 1023*D ≤ t) (hd : 1 ≤ D) :
    8*D < t-8*D ∧ 8*D < t-36*D ∧ 8*D+1 ≤ t-16*D ∧ 2*(160*D) < t := by omega

variable {K : Type*} [Field K]

/-- The common difference factor in (4) may itself be zero. -/
theorem transfer (x y u v a b : K) (hu : u = a*x) (hv : v = a*y) :
    b*u*y = b*v*x := by rw [hu,hv]; ring

theorem square_transfer (x y b c l e : K) (h : c*y = l*x)
    (he : c*e = b*l) : c*(b*y-e*x) = 0 := by
  linear_combination b*h - x*he

theorem omitted_overlap (c e : K) (hc : c ≠ 0) (he : c*e = 0) :
    e = 0 := (mul_eq_zero.mp he).resolve_left hc

theorem double_product (a b c d : K) :
    (a*b)*(c*d) = (c*b)*(a*d) := by ring

/-- Coefficients outside the band in (14). The n Laurent exponents
    have been shifted to start at zero. -/
theorem recover_coefficient {n : ℕ} (z c P : Fin n → K)
    (hz : Function.Injective z) (mid : Fin n) (hc : c mid ≠ 0)
    (h : ∀ j, (∑ a, c a * P a * z j ^ (a : ℕ)) = 0) : P mid = 0 := by
  have he : (fun a => c a * P a) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hz h
  exact (mul_eq_zero.mp (congrFun he mid)).resolve_left hc

/-- Fourier inversion in (13) can also be done by the Vandermonde matrix. -/
theorem localize {n : ℕ} (z u v : Fin n → K)
    (hz : Function.Injective z) (i : Fin n) (hu : u i ≠ 0)
    (h : ∀ j, (∑ a, u a * v a * z j ^ (a : ℕ)) = 0) : v i = 0 :=
  recover_coefficient z u v hz i hu h

theorem two_blocks (h k b g D : ℕ) (hg : g ≤ D) (hk : k ≤ 3*D)
    (hh : k ≤ h) (hh' : h < k+g) (hb : k ≤ b) (hb' : b < k+g) :
    h+b+1 ≤ 8*D ∧ k ≤ b ∧ b+k ≤ h+b := by omega

theorem common_remainder (x x' y c : K) (h : (x-c)*y = 0) (h' : (x'-c)*y = 0)
    (hy : y ≠ 0) : x = x' := by
  have hx := (mul_eq_zero.mp h).resolve_right hy
  have hx' := (mul_eq_zero.mp h').resolve_right hy
  exact (sub_eq_zero.mp hx).trans (sub_eq_zero.mp hx').symm

theorem inactive (x y y' a b r : K)
    (h : y*x = a*y+b*x+r) (h' : y'*x = a*y'+b*x+r)
    (hy : y ≠ y') : x = a := by
  have hp : (x-a)*(y-y') = 0 := by linear_combination h - h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hy))


theorem orbit_bound (m n N H D : ℕ) (hd : 1 ≤ D) (hh : H ≤ D)
    (hm : 1023*D ≤ m*H) (hn : n ≤ m) (ha : m*H ≤ N*H+2*D)
    (hb : 3*N ≤ 2*n+12) : False := by
  have hc := Nat.mul_le_mul_right H hb
  have he := Nat.mul_le_mul_right H hn
  rw [mul_assoc,add_mul,mul_assoc] at hc
  omega

theorem shift_gap (a b e D : ℕ) (hd : e ≤ D) (he : 1 ≤ e) (ha : 2*D < a) :
    ∃ h, (h=e ∨ h=2*e) ∧ b+h ≠ a ∧ 0 < a-h ∧ D < a-e := by
  by_cases hh : b+e = a
  · exact ⟨2*e, by omega⟩
  · exact ⟨e, by omega⟩

theorem guard (t a b D : ℕ) (ht : 1023*D ≤ t)
    (ha : a ≤ 166*D) (hb : b ≤ 166*D) :
    a+b ≤ 332*D ∧ 691*D ≤ t-(a+b) := by omega

theorem insertion_budget (t d m l k e D : ℕ) (ht : 1023*D ≤ t)
    (hd : d ≤ 332*D) (hm : 340*D ≤ m) (hm' : m ≤ 340*D+e)
    (hl : l ≤ 340*D+e) (he : e ≤ D) (hk : k ≤ 4*D) :
    d+D ≤ m ∧ m+e+k+l ≤ 687*D ∧ m+e+k+l ≤ t-d := by omega

theorem four_values (a b z : K) (ha : a ≠ 0)
    (h0 : (1-z)^2*a + 2*(1-z)*b = 0)
    (h1 : (1-z)^2*(a+b) + 2*(1-z)*b = 0) : z = 1 := by
  by_contra hn
  have hz := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hn))
  have hh : (1-z)^2*b = 0 := by linear_combination h1 - h0
  rw [(mul_eq_zero.mp hh).resolve_left hz, mul_zero, add_zero] at h0
  exact ha ((mul_eq_zero.mp h0).resolve_left hz)

variable {I : Type} [Fintype I]

/-- The time shifts in the two terms of a slope may differ by a
    nonzero residue of the cycle length modulo the shift e. -/
theorem average_shift (a b : I → K) (f g : I → Equiv.Perm I) (R : K) :
    ∑ j, ∑ n, (R*a j*b (f j n)-a j*b (g j n)) =
      (R-1)*(∑ j, a j)*(∑ n, b n) := by
  have hi (j : I) : ∑ n, (R*a j*b (f j n)-a j*b (g j n)) =
      (R-1)*a j*(∑ n, b n) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Equiv.sum_comp (f j) b, Equiv.sum_comp (g j) b]
    ring
  simp_rw [hi]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Averaging the two independent lengths around the inserted observation. -/
theorem insert_average (a b w : I → K) (f g h : I → Equiv.Perm I) (R : K) :
    ∑ j, ∑ m, ∑ l, (R*a (f j m)-a (g j m))*w j*b (h j l) =
      (R-1)*(∑ m, a m)*(∑ j, w j)*(∑ l, b l) := by
  have hi (j : I) :
      ∑ m, ∑ l, (R*a (f j m)-a (g j m))*w j*b (h j l) =
      (R-1)*(∑ m, a m)*w j*(∑ l, b l) := by
    simp_rw [← Finset.mul_sum, Equiv.sum_comp (h j) b]
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Equiv.sum_comp (f j) a, Equiv.sum_comp (g j) a]
    ring
  simp_rw [hi]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem short_endpoint (x y a b c : K) (hc : c ≠ 0)
    (h : x*y = a*c) (hh : b*y = c) : x = a*b := by
  have hy : y ≠ 0 := by intro e; apply hc; rw [← hh,e,mul_zero]
  apply mul_right_cancel₀ hy
  rw [h, mul_assoc, hh]

theorem final_relation (p r x y a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : r*(x-1)*a*b = p*(y-1)*a*b) : p*y = p-r+r*x := by
  have h := mul_right_cancel₀ ha (mul_right_cancel₀ hb he)
  linear_combination -h

theorem norm_trace (x y u v w z c : K) (hc : c ≠ 0) (hc' : c ≠ 1)
    (h : x*y = u*v)
    (hm : (1-c+c*x)*(1-c+c*y) = w*z)
    (hm' : (1-c+c*u)*(1-c+c*v) = w*z) :
    x = u ∨ x = v := by
  have ht : c*(1-c)*(x+y-u-v) = 0 := by linear_combination hm - hm' - c^2*h
  have hh := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hc')))
  have hs : (x-u)*(x-v) = 0 := by linear_combination x*hh - h
  simpa only [mul_eq_zero, sub_eq_zero] using hs

end UnequalPeriods

#print axioms UnequalPeriods.periods
#print axioms UnequalPeriods.vacant
#print axioms UnequalPeriods.gap_shift
#print axioms UnequalPeriods.support_sizes
#print axioms UnequalPeriods.separation
#print axioms UnequalPeriods.root_counts
#print axioms UnequalPeriods.transfer
#print axioms UnequalPeriods.square_transfer
#print axioms UnequalPeriods.omitted_overlap
#print axioms UnequalPeriods.double_product
#print axioms UnequalPeriods.recover_coefficient
#print axioms UnequalPeriods.localize
#print axioms UnequalPeriods.two_blocks
#print axioms UnequalPeriods.common_remainder
#print axioms UnequalPeriods.inactive
#print axioms UnequalPeriods.orbit_bound
#print axioms UnequalPeriods.shift_gap
#print axioms UnequalPeriods.guard
#print axioms UnequalPeriods.insertion_budget
#print axioms UnequalPeriods.four_values
#print axioms UnequalPeriods.average_shift
#print axioms UnequalPeriods.insert_average
#print axioms UnequalPeriods.short_endpoint
#print axioms UnequalPeriods.final_relation
#print axioms UnequalPeriods.norm_trace
