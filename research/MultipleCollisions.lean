import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Algebraic and differential steps in Multiple-Collisions.tex. The statements
below work with the barycentric expression on the right of (3). They do not
assume the collision theorem, or prove its analytic or physical realization.
-/

namespace MultipleCollisions

open Polynomial Finset

section Interpolation

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {s : Finset ι} {x : ι → K} {y : ι → K}

/-- Right hand side of (3), with arbitrary prescribed values at the nodes. -/
def moment (s : Finset ι) (x y : ι → K) (j : ℕ) : K :=
  ∑ i ∈ s, x i ^ j * y i / ∏ l ∈ s.erase i, (x i - x l)

/-- A shifted interpolant of degree below the number of nodes recovers one moment. -/
theorem moment_coeff (hx : Set.InjOn x s) {P : K[X]} {j : ℕ}
    (hy : ∀ i ∈ s, P.eval (x i) = y i)
    (hj : P.natDegree + j < s.card) :
    moment s x y j = (X ^ j * P).coeff (s.card - 1) := by
  have hdeg : (X ^ j * P).degree < (s.card : WithBot ℕ) := by
    by_cases h : P = 0
    · rw [h, mul_zero, degree_zero, Nat.cast_withBot]
      exact WithBot.bot_lt_coe _
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ X_ne_zero) h)).mp
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow, add_comm]
    exact hj
  rw [Lagrange.coeff_eq_sum hx hdeg, moment]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul, eval_pow, eval_X, hy i hi]


/-- The full equivalence in (4). If the interpolant is nonzero, the first
nonzero moment has index exactly card s - 1 - natDegree P. -/
theorem moment_zero_iff (hx : Set.InjOn x s) (q : ℕ) :
    (∀ j < q, moment s x y j = 0) ↔
      ∃ P : K[X], (P = 0 ∨ P.natDegree + q < s.card) ∧ ∀ i ∈ s, P.eval (x i) = y i := by
  constructor
  · intro hz
    let P := Lagrange.interpolate s x y
    have heval : ∀ i ∈ s, P.eval (x i) = y i :=
      fun _ hi => Lagrange.eval_interpolate_at_node y hx hi
    refine ⟨P, ?_, heval⟩
    by_cases h : P = 0
    · exact Or.inl h
    right
    have hd : P.natDegree < s.card :=
      (natDegree_lt_iff_degree_lt h).mpr (Lagrange.degree_interpolate_lt y hx)
    by_contra hn
    let j := s.card - 1 - P.natDegree
    have he : s.card - 1 = P.natDegree + j := by unfold j; omega
    have H := hz j (by unfold j; omega)
    rw [moment_coeff hx heval (by omega), he, coeff_X_pow_mul, coeff_natDegree] at H
    exact (leadingCoeff_ne_zero.mpr h) H
  · rintro ⟨P, hP, heval⟩ j hj
    rcases hP with h | h
    · subst P
      apply Finset.sum_eq_zero
      intro i hi
      rw [← heval i hi, eval_zero, mul_zero, zero_div]
    rw [moment_coeff hx heval (by omega)]
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow]
    omega

end Interpolation

/-- The derivative of a term after subtracting a fixed interpolant.
At a zero of the residual the derivative of the weight drops out. -/
theorem moving_weight (P Y : ℝ[X]) (x a' : ℝ) (a : ℝ → ℝ)
    (h : P.eval x = Y.eval x) (ha : HasDerivAt a a' x) :
    HasDerivAt (fun z => a z * (P.eval z - Y.eval z))
      (a x * ((P.derivative).eval x - (Y.derivative).eval x)) x := by
  have H := ha.fun_mul ((P.hasDerivAt x).fun_sub (Y.hasDerivAt x))
  simp only [h, sub_self, mul_zero, zero_add] at H
  exact H


open scoped Topology
open Filter

/-- Formula (5) for any one of the moving nodes, including the derivatives of
all the other barycentric summands. -/
theorem partial_moment {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → ℝ}
    {i : ι} (hi : i ∈ s) (hx : Set.InjOn x s) (F Y : ℝ[X]) {q j : ℕ}
    (hY : Y = 0 ∨ Y.natDegree + q < s.card)
    (hz : ∀ l ∈ s, F.eval (x l) = Y.eval (x l)) (hj : j < q) :
    HasDerivAt (fun t =>
        moment s (Function.update x i t) (fun l => F.eval (Function.update x i t l)) j)
      ((x i ^ j / (Lagrange.nodal (s.erase i) x).eval (x i)) *
       (F.derivative.eval (x i) - Y.derivative.eval (x i))) (x i) := by
  let B := Lagrange.nodal (s.erase i) x
  have hB : B.eval (x i) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro l hl eq
    exact (mem_erase.mp hl).1 (hx (mem_erase.mp hl).2 hi eq.symm)
  have ha := (((X : ℝ[X]) ^ j).hasDerivAt (x i)).fun_div (B.hasDerivAt (x i)) hB
  simp only [eval_pow, eval_X] at ha
  apply (moving_weight F Y _ _ _ (hz i hi) ha).congr_of_eventuallyEq
  filter_upwards [(B.hasDerivAt (x i)).continuousAt.eventually_ne hB] with t ht
  have hne : ∀ l ∈ s, l ≠ i → t ≠ x l := by
    intro l hl hli h
    apply ht
    rw [h]
    exact Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hli, hl⟩)
  have hut : Set.InjOn (Function.update x i t) s := by
    intro l hl m hm he
    by_cases hli : l = i
    · subst l
      by_cases hmi : m = i
      · exact hmi.symm
      rw [Function.update_self, Function.update_of_ne hmi] at he
      exact False.elim (hne m hm hmi he)
    rw [Function.update_of_ne hli] at he
    by_cases hmi : m = i
    · subst m
      rw [Function.update_self] at he
      exact False.elim (hne l hl hli he.symm)
    rw [Function.update_of_ne hmi] at he
    exact hx hl hm he
  have h0 : moment s (Function.update x i t)
      (fun l => Y.eval (Function.update x i t l)) j = 0 :=
    (moment_zero_iff hut q).mpr ⟨Y, hY, fun _ _ => rfl⟩ j hj
  rw [← sub_zero (moment s _ _ j), ← h0, moment, moment, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i hi]
  · have he : (∏ l ∈ s.erase i, (t - Function.update x i t l)) = B.eval t := by
      rw [Lagrange.eval_nodal]
      exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
    simp only [Function.update_self, he]
    rw [← sub_div, ← mul_sub, div_mul_eq_mul_div]
  · intro l hl hli
    rw [Function.update_of_ne hli, hz l hl, sub_self]

/-- Every selected square minor of (5) is nonsingular when the nodes are
distinct and the differential factors are nonzero. -/
theorem minor_ne_zero {K : Type*} [Field K] {q : ℕ} (x c : Fin q → K)
    (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0) :
    (Matrix.of fun j i : Fin q => c i * x i ^ (j : ℕ)).det ≠ 0 := by
  change (Matrix.of fun j i => c i * (Matrix.vandermonde x).transpose j i).det ≠ 0
  rw [Matrix.det_mul_row, Matrix.det_transpose]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hc i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

/-- Integer consequences of the two Rolle bounds and the endpoint parity
restriction in Theorem 2. -/
theorem ceiling (m d u q : ℕ) (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hu : u + q + 1 = m + d) (hr : m + d ≤ 2*d + u + 1)
    (hs : m + d ≤ d + 2*u + 1) (he : m + d = d + 2*u + 1 → (d+u) % 2 = 0) :
    q ≤ min (2*d) (d + (m-1)/2 -
      if m % 2 = 1 ∧ (d-(m-1)/2) % 2 = 1 then 1 else 0) := by
  split <;> omega

/-- Interlacing after deletion of the attachment sites. Here D is the
ceiling of d/h, used via its strict lower endpoint. -/
theorem gap_bound (m d n r₁ r₂ g h D : ℕ)
    (hn : n ≤ m) (hr₁ : r₁ ≤ d) (hr₂ : r₂ ≤ d)
    (hh : 1 ≤ h) (hD : h * (D-1) < d) (hg : r₁ ≤ h*g) :
    m + n + 2*r₁ + 2*r₂ - 2*g ≤ 2*m + 4*d - 2*D := by
  have hd : d ≤ h * (g + (d-r₁)) := by
    have hc : d-r₁ ≤ h * (d-r₁) := by
      simpa using Nat.mul_le_mul_right (d-r₁) hh
    rw [Nat.mul_add]
    omega
  have hc : D ≤ g + (d-r₁) := by
    by_contra he
    have hm := Nat.mul_le_mul_left h (show g + (d-r₁) ≤ D-1 by omega)
    omega
  omega

/-- Summing the gap inequalities in Theorem 4. Cancelled roots on the
main site appear on both sides of the interlacing bound. -/
theorem main_site {ι : Type*} (G : Finset ι) (a b c e : ι → ℕ) (j : ℕ)
    (hi : ∀ i ∈ G, a i + c i ≤ c i + e i + 1)
    (hj : ∑ i ∈ G, (b i + e i) ≤ j) :
    ∑ i ∈ G, (a i + b i) ≤ G.card + j := by
  have h := Finset.sum_le_sum (s := G) (f := fun i => a i + b i)
      (g := fun i => 1 + (b i + e i))
      (fun i hgi => by have := hi i hgi; omega)
  rw [Finset.sum_add_distrib (f := fun _ => (1 : ℕ))] at h
  simpa using h.trans (Nat.add_le_add_left hj _)

/-- The upper comparison and the length of the constructed list coincide
in the concentrated regime. -/
theorem concentrated (m d j n r₁ r₂ g : ℕ)
    (hm : 3 ≤ m) (hs : m ≤ 2*(d-2*j)+1)
    (hn : n ≤ m) (hg : r₁ ≤ g + j) (hr : r₂ ≤ d) :
    m + n + 2*r₁ + 2*r₂ - 2*g ≤ 2*m + 2*d + 2*j ∧
    m - 1 ≤ 2*(d-2*j) ∧
    m + 2*d + (m + d - (d - 2*j) - 1) + 1 = 2*m + 2*d + 2*j := by
  omega

end MultipleCollisions

#print axioms MultipleCollisions.moment_coeff
#print axioms MultipleCollisions.moment_zero_iff
#print axioms MultipleCollisions.moving_weight
#print axioms MultipleCollisions.partial_moment
#print axioms MultipleCollisions.minor_ne_zero
#print axioms MultipleCollisions.ceiling
#print axioms MultipleCollisions.gap_bound
#print axioms MultipleCollisions.main_site
#print axioms MultipleCollisions.concentrated
