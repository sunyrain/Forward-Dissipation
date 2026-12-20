import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Auxiliary results for Mixed-Frequencies.tex. The passage argument,
   group reduction, matrix ranks and full theorem are proved on paper. -/

namespace MixedFrequencies

theorem windows (q D p d : ℕ)
    (hq : 10^13*D ≤ q) (hD : 0 < D) (hp : p ≤ q)
    (hl : q-D < p) (hd : d = p-(q-D)) :
    1 ≤ d ∧ d ≤ D ∧ 2*10^12*D < p ∧ (10^12+2)*d < p := by omega

theorem shortcut (n k m : ℕ) (hm : m < min k (n-k)) :
    k+m < n ∧ n-k+m < n := by omega

theorem chord (n k : ℕ) (hl : 2 ≤ k) (hu : k ≤ n-2) :
    k+1 < n ∧ n-k+1 < n := by omega

variable {K : Type*} [Field K]

theorem two_slots (x y w : K) (h : x+y = 0) (hv : x+w*y=0)
    (hx : x ≠ 0) : w=1 := by
  have hs : x*(w-1)=0 := by linear_combination w*h - hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hx)

theorem even_value (x y z : K) (h : x+y=0) (hh : x+y*z=0)
    (hz : z ≠ 1) : x=0 := by
  have hv : x*(z-1)=0 := by linear_combination z*h - hh
  exact (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr hz)

theorem four_slots (u v f g : ℝ) (ha : f = -u) (hb : g = -v)
    (h : u+v-f-g=0) : u = -v := by linarith

/-- Subtract two instances of (4) when replacing a,b by a+k,b-k. -/
theorem ratio (r u v c d : K) (hu : r*(c+u)=d+u)
    (hv : r*(c+v)=d+v) (hne : u ≠ v) : r=1 := by
  have hs : (u-v)*(r-1)=0 := by linear_combination hu - hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hne))

/-- An affine relation at three distinct points of a circle has zero weights.
    The conjugate evaluations are written with denominators cleared. -/
theorem circle_weights (a b c x y z : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : x+y+z=0) (h1 : a*x+b*y+c*z=0)
    (h2 : b*c*x+a*c*y+a*b*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have hx : (a-b)*(a-c)*x=0 := by linear_combination h2 + a*h1 - (a*b+a*c)*h0
  have he := (mul_eq_zero.mp hx).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  have hy : (b-c)*y=0 := by linear_combination h1 - c*h0 - (a-c)*he
  have hf := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hbc)
  exact ⟨he,hf,by simpa only [he,hf,zero_add] using h0⟩

/-- The nonzero trace-free slice in (6) cannot have all 2 by 2 minors zero. -/
theorem trace_slice {I : Type} [Fintype I] (M : I → I → ℝ) (i : I)
    (hi : M i i ≠ 0) (hs : ∀ j, M i j = M j i)
    (ht : (∑ j, M j j) = 0) :
    ∃ j, M i i*M j j ≠ M i j*M j i := by
  by_contra! he
  have ho : 0 < ∑ j, M j i*M j i := by
    apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hq : (∑ j, M i i*M j j) = ∑ j, M j i*M j i :=
    Finset.sum_congr rfl (fun j _ => by rw [he j, hs j])
  rw [← Finset.mul_sum, ht, mul_zero] at hq
  exact (ne_of_lt ho) hq

theorem separated_rows (x y z : K) (h : x ≠ 0)
    (hr : y ≠ 0) (hz : z=0) : x*y-z*z ≠ 0 := by
  rw [hz, zero_mul, sub_zero]
  exact mul_ne_zero h hr

theorem shifted_rank (n d : ℕ) (hn : 5 ≤ n)
    (hd : 2*(n-2) ≤ d) (hc : d ≤ n) : False := by omega

theorem triangular (n i j : ℕ) (hi : i < n) (hj : j < i)
    (hh : i-j ≠ n-2) : 2 ≤ i-j+1 ∧ (i-j+1 ≤ n-2 ∨ i-j+1=n) := by
  omega

theorem distance_two (n m : ℕ) (hn : 5 ≤ n) (hm : n ≤ 2*m) :
    2 < m := by omega

theorem gram_rank (n a b : ℕ) (hn : 5 ≤ n) (ha : n-2 ≤ a)
    (hb : n-2 ≤ b ∨ n ≤ 2*b) : n < a+b := by omega

theorem equal_sums {G : Type*} [AddCommGroup G]
    (a b c r : G) (ha : a+c=r) (hb : b+c=r) : a=b :=
  add_right_cancel (ha.trans hb.symm)

/-- Two pure-frequency coefficients cannot both occur in a combination
    of constant modulus on three or more phase squares. -/
theorem circle_modes (x y z u v w : K)
    (hx : x^2*u+x*v+w=0) (hy : y^2*u+y*v+w=0)
    (hz : z^2*u+z*v+w=0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : u=0 := by
  have h : (x-y)*(x-z)*(y-z)*u=0 := by
    linear_combination (y-z)*hx + (z-x)*hy + (x-y)*hz
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
      (sub_ne_zero.mpr hyz))

theorem last_entry (a z b : K) (ha : a ≠ 0) (hz : z ≠ 0)
    (h2 : a*z^2+b=0) (h3 : a*z^3+b=0) : z=1 := by
  have h : a*z^2*(z-1)=0 := by linear_combination h3 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (pow_ne_zero 2 hz)))


theorem ball (n j : ℕ) (hn : 10^12 ≤ n)
    (hj : j < 2*(n/13)) :
    n ≤ 14*(n/13) ∧ 3*j < n/2 ∧ 84*n ≤ 1176*(n/13) := by omega

theorem boundary (x y n : ℝ) (hy : y ≤ 1) (hx : 0 < x)
    (hn : 1000000 ≤ n) (h : n*(y-x) ≤ 1176*x*y) :
    n*(y-x) ≤ 1200*x^2 := by
  have he : y*1176 ≤ x*1200 := by
    by_contra! hh
    have hl : y-x > 0 := by linarith
    have hu := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1176*x by linarith)
    have hh' := mul_le_mul_of_nonneg_right hn hl.le
    linarith
  linarith [mul_le_mul_of_nonneg_left he hx.le]

theorem convolution (ρ v : ℝ) (hr : 0 < ρ) (h : ρ^3 ≤ v*ρ) :
    ρ^2 ≤ v := by
  exact (mul_le_mul_iff_left₀ hr).mp (by simpa only [pow_succ] using h)

theorem narrow (δ m ρ n : ℝ) (hρ : 0 < ρ)
    (hb : n*δ ≤ 1200*ρ^2) (hn : 0 < n)
    (hs : m*ρ^2 ≤ 2*δ) : m*n ≤ 2400 := by
  apply (mul_le_mul_iff_left₀ (pow_pos hρ 2)).mp
  linarith [mul_le_mul_of_nonneg_left hs hn.le]

theorem narrow_window (n N m c : ℕ) (hn : 10^12 ≤ n)
    (hm : 10^12*m ≤ 600*N)
    (hc : 2*10^12*c ≤ 2*10^12+N)
    (h : N < n+2*m+c) : 100*N ≤ 101*n := by omega

theorem first_radius (n N m : ℕ) (hn : 0 < n)
    (hm : n*m ≤ 600*N) (hu : 100*N ≤ 101*n) : m ≤ 606 := by
  by_contra! h
  have he := Nat.mul_le_mul_left n (show 607 ≤ m by omega)
  rw [mul_comm n 607] at he
  omega

theorem generators (n N h j r s : ℕ) (hN : n ≤ 600*N)
    (hh : j ≤ h) (hr : h*N < 2*n*r) (hs : r ≤ 1213*s) :
    j < 1500000*s := by
  by_contra! he
  have ha := Nat.mul_le_mul_right r hN
  have hb := Nat.mul_le_mul_left N hs
  have hc := Nat.mul_le_mul_left N (he.trans hh)
  rw [mul_assoc] at ha
  rw [← mul_assoc, mul_comm N 1213, mul_assoc] at hb
  rw [← mul_assoc, mul_comm N 1500000, mul_assoc, mul_comm N h] at hc
  rw [mul_assoc] at hr
  omega

theorem diameter (q s d : ℕ) (hq : q < 1500000*s) (hd : d*s ≤ 3*q) :
    d ≤ 4500000 ∧ d*1213 ≤ 6*10^9 := by
  have hs : d ≤ 4500000 := by
    by_contra! he
    have hu := Nat.mul_le_mul_right s he.le
    omega
  omega

theorem bounded_generators (u l : ℕ) (hu : u ≤ 606)
    (hl : l ≤ 2*u+1) : l ≤ 1213 ∧ 3*(6*10^9) < 10^12 := by omega

theorem one_harmonic (u n N : ℕ) (hn : 10^12 ≤ n)
    (hu : 1 ≤ u) (hl : u ≤ 606) (hN : 100*N ≤ 101*n)
    (hm : n*u ≤ N+(2*u+6*10^9)*u) : u=1 := by
  by_contra! he
  have ht := Nat.mul_le_mul_left (n-(1212+6*10^9)) (show 2 ≤ u by omega)
  rw [Nat.sub_mul n _ u, mul_comm _ 2] at ht
  have hh := Nat.mul_le_mul_right u (show 2*u+6*10^9 ≤ 1212+6*10^9 by omega)
  omega

theorem quotient_window (n N u c : ℕ) (hn : 10^12 ≤ n)
    (hu : u ≤ 606) (hc : 2*10^12*c ≤ 2*10^12+N)
    (h : N < n+2*u+c) : 100*N ≤ 101*n := by omega

theorem single_length (n N : ℕ) (hn : 10^12 ≤ n)
    (h : n ≤ N+6*10^9) : 994*10^9 ≤ N := by omega

theorem slot_budget (p h d N k U r m : ℕ) (hh : 1 ≤ h) (hp : p=N*h)
    (hd : d ≤ r*h) (hu : U=3*(6*10^9)+k+4+r) (hm : m+U ≤ N) :
    k*h+1+3*(6*10^9)*h+(m+2)*h+d ≤ p := by
  have ht := Nat.mul_le_mul_right h hm
  rw [hu, add_mul, add_mul, add_mul, add_mul] at ht
  rw [add_mul]
  omega

theorem two_representations (x y a b : K) (ha : x=a*y)
    (hb : x=b*y) (hd : a ≠ b) : x=0 ∧ y=0 := by
  have he : (a-b)*y=0 := by linear_combination hb - ha
  have hy := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd)
  exact ⟨by rw [ha, hy, mul_zero],hy⟩

theorem interpolation (b U N : ℕ) (hn : 994*10^9 ≤ N)
    (hb : 10^12*b ≤ N) (hu : U ≤ 18*10^9+6+2*b) :
    12*U+6*b < N ∧ 2*U < N-3*b := by omega

theorem arc_test (N b m l U : ℕ) (hn : 12*U+6*b < N)
    (hm : N ≤ m+2*b) (hl : l ≤ N)
    (ha : 3*m ≤ 2*l+6*(2*U)) : False := by omega

theorem recover_arc {n : ℕ} (z u v : Fin n → K)
    (hz : Function.Injective z)
    (h : ∀ j : Fin n, (∑ i, (u i - v i)*z j^(i : ℕ)) = 0) : u=v := by
  have he : (fun i => u i - v i) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hz h
  funext i
  exact sub_eq_zero.mp (congrFun he i)

end MixedFrequencies

#print axioms MixedFrequencies.windows
#print axioms MixedFrequencies.shortcut
#print axioms MixedFrequencies.chord
#print axioms MixedFrequencies.two_slots
#print axioms MixedFrequencies.even_value
#print axioms MixedFrequencies.four_slots
#print axioms MixedFrequencies.ratio
#print axioms MixedFrequencies.circle_weights
#print axioms MixedFrequencies.trace_slice
#print axioms MixedFrequencies.separated_rows
#print axioms MixedFrequencies.shifted_rank
#print axioms MixedFrequencies.triangular
#print axioms MixedFrequencies.distance_two
#print axioms MixedFrequencies.gram_rank
#print axioms MixedFrequencies.equal_sums
#print axioms MixedFrequencies.circle_modes
#print axioms MixedFrequencies.last_entry
#print axioms MixedFrequencies.ball
#print axioms MixedFrequencies.boundary
#print axioms MixedFrequencies.convolution
#print axioms MixedFrequencies.narrow
#print axioms MixedFrequencies.narrow_window
#print axioms MixedFrequencies.first_radius
#print axioms MixedFrequencies.generators
#print axioms MixedFrequencies.diameter
#print axioms MixedFrequencies.bounded_generators
#print axioms MixedFrequencies.one_harmonic
#print axioms MixedFrequencies.quotient_window
#print axioms MixedFrequencies.single_length
#print axioms MixedFrequencies.slot_budget
#print axioms MixedFrequencies.two_representations
#print axioms MixedFrequencies.interpolation
#print axioms MixedFrequencies.arc_test
#print axioms MixedFrequencies.recover_arc
