module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Tactic.Ring

/-!
# The polynomial argument in §§8 and 14

Work over an arbitrary field. A finite list is represented by its modulus W,
including one free factor X. A jet is represented by a polynomial g modulo W.
No assumptions about distinct nodes, division by g, or coprimality are needed.
-/

@[expose] public noncomputable section

namespace ForwardDissipation
namespace Elimination
open Polynomial

variable {K : Type*} [Field K]

/-- The extra X is the observation at zero supplied by normalization.
Repeating a node adds a factor, so that multiplicities count. -/
def modulus : List K → K[X]
  | [] => X
  | s :: rest => (X - C s) * modulus rest

theorem modulus_monic (nodes : List K) : (modulus nodes).Monic := by
  induction nodes with
  | nil => exact monic_X
  | cons a _ ih => exact (monic_X_sub_C a).mul ih

theorem modulus_degree (nodes : List K) :
    (modulus nodes).natDegree = nodes.length + 1 := by
  induction nodes with
  | nil => simp [modulus]
  | cons a tail ih =>
    rw [modulus, natDegree_mul (monic_X_sub_C a).ne_zero (modulus_monic tail).ne_zero,
      natDegree_X_sub_C, ih, List.length_cons]
    omega

/-- Equation (9) with denominators cleared. -/
def residual (P D : K[X]) (ρ : K) (g : K[X]) : K[X] :=
  C ρ * D * g ^ 2 - P * g + D

def cross (P D P' D' : K[X]) : K[X] := P' * D - P * D'
def shift (D' : K[X]) (ρ σ : K) : K[X] := C (ρ - σ) * D'

/-- The linear expression in both proofs. The shift uses the second denominator. -/
theorem linear_dvd {W P D P' D' g : K[X]} {ρ σ : K}
    (h : W ∣ residual P D ρ g) (h' : W ∣ residual P' D' σ g) :
    W ∣ cross P D P' D' + D * shift D' ρ σ * g := by
  have eq : cross P D P' D' + D * shift D' ρ σ * g =
      (P' - C σ * D' * g) * residual P D ρ g -
      (P - C ρ * D * g) * residual P' D' σ g := by
    unfold cross shift residual
    rw [map_sub]
    ring
  rw [eq]
  exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)

def eliminant (P D : K[X]) (ρ : K) (x y : K[X]) : K[X] :=
  C ρ * x ^ 2 + P * x * y + D ^ 2 * y ^ 2

/-- Exact ideal-membership identity, valid even for repeated nodes. -/
theorem eliminant_dvd {W P D g x y : K[X]} {ρ : K}
    (h : W ∣ residual P D ρ g) (hl : W ∣ x + D * y * g) :
    W ∣ eliminant P D ρ x y := by
  have eq : eliminant P D ρ x y =
      (x + D * y * g) * (C ρ * x + P * y - C ρ * D * y * g) +
      D * y ^ 2 * residual P D ρ g := by
    unfold eliminant residual
    ring
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_right h _)

/-- A simple root prevents a polynomial times a nonzero square from being a square. -/
theorem nonsquare {q y : K[X]} {a : K}
    (ha : rootMultiplicity a q = 1) (hy : y ≠ 0) (z : K[X]) :
    z ^ 2 ≠ q * y ^ 2 := by
  intro e
  have hq : q ≠ 0 := by intro hz; rw [hz, rootMultiplicity_zero] at ha; contradiction
  have hr := mul_ne_zero hq (pow_ne_zero 2 hy)
  have hz : z ^ 2 ≠ 0 := e.symm ▸ hr
  have he := congrArg (rootMultiplicity a) e
  rw [rootMultiplicity_mul hr, ha] at he
  rw [pow_two] at hz he
  rw [pow_two, rootMultiplicity_mul hz, rootMultiplicity_mul (mul_ne_zero hy hy)] at he
  omega

/-- The simple edge is the precise spectral input to this proof. -/
def HasSimpleEdge (P D : K[X]) (ρ : K) : Prop :=
  ∃ a : K, rootMultiplicity a (P ^ 2 - 4 * C ρ * D ^ 2) = 1

theorem eliminant_ne_zero {P D y : K[X]} {ρ : K}
    (edge : HasSimpleEdge P D ρ) (hy : y ≠ 0) (x : K[X]) :
    eliminant P D ρ x y ≠ 0 := by
  obtain ⟨a, ha⟩ := edge
  intro he
  apply nonsquare ha hy (2 * C ρ * x + P * y)
  calc
    _ = (P ^ 2 - 4 * C ρ * D ^ 2) * y ^ 2 + 4 * C ρ * eliminant P D ρ x y := by
      unfold eliminant
      ring
    _ = _ := by rw [he, mul_zero, add_zero]

theorem cross_degree {P D P' D' : K[X]} {m r s : ℕ}
    (hp : P.natDegree ≤ m + r) (hd : D.natDegree ≤ r)
    (hp' : P'.natDegree ≤ m + s) (hd' : D'.natDegree ≤ s) :
    (cross P D P' D').natDegree ≤ m + r + s := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_le_of_le hp' hd).trans (by omega))
    (natDegree_mul_le_of_le hp hd')

theorem eliminant_degree {P D x y : K[X]} (ρ : K) {m r s : ℕ}
    (hp : P.natDegree ≤ m + r) (hd : D.natDegree ≤ r)
    (hx : x.natDegree ≤ m + r + s) (hy : y.natDegree ≤ s) :
    (eliminant P D ρ x y).natDegree ≤ 2 * (m + r + s) := by
  unfold eliminant
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hx)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le hp hx) hy).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hd)
      (natDegree_pow_le_of_le 2 hy)).trans (by omega)

/-- Each pair gives the two degree bounds in the paper and satisfies the
quadratic at the common Hermite jet. Bounds may exceed the reduced degrees. -/
structure Fits (nodes : List K) (g P D : K[X]) (ρ : K) (m d : ℕ) : Prop where
  numerator : P.natDegree ≤ m + d
  denominator : D.natDegree ≤ d
  nonzero : D ≠ 0
  agrees : modulus nodes ∣ residual P D ρ g

variable {nodes : List K} {P D P' D' g : K[X]} {ρ σ : K} {m r s : ℕ}

/-- Known affinity. Any m+r+s entries determine the rational function. -/
theorem known_cost (h : Fits nodes g P D ρ m r) (h' : Fits nodes g P' D' ρ m s)
    (ht : m + r + s ≤ nodes.length) : P' * D = P * D' := by
  have hc : modulus nodes ∣ cross P D P' D' := by
    simpa [shift] using linear_dvd h.agrees h'.agrees
  by_contra hne
  have hb := natDegree_le_of_dvd hc (show cross P D P' D' ≠ 0 from sub_ne_zero.mpr hne)
  have hx := cross_degree h.numerator h.denominator h'.numerator h'.denominator
  rw [modulus_degree] at hb
  omega

/-- Different costs force a bound on the number of identical entries. -/
theorem different_costs (h : Fits nodes g P D ρ m r) (h' : Fits nodes g P' D' σ m s)
    (edge : HasSimpleEdge P D ρ) (hne : ρ ≠ σ) :
    nodes.length + 1 ≤ 2 * (m + r + s) := by
  have hx := cross_degree h.numerator h.denominator h'.numerator h'.denominator
  have hy : (shift D' ρ σ).natDegree ≤ s :=
    (natDegree_C_mul_le _ _).trans h'.denominator
  have hy0 : shift D' ρ σ ≠ 0 := mul_ne_zero (C_ne_zero.mpr (sub_ne_zero.mpr hne)) h'.nonzero
  have hdiv := eliminant_dvd h.agrees (linear_dvd h.agrees h'.agrees)
  rw [← modulus_degree]
  exact (natDegree_le_of_dvd hdiv (eliminant_ne_zero edge hy0 _)).trans
    (eliminant_degree ρ h.numerator h.denominator hx hy)

/-- Section 14. Subtraction on naturals implements the maximum with zero. -/
theorem hidden_lower_bound (h : Fits nodes g P D ρ m r) (h' : Fits nodes g P' D' σ m s)
    (edge : HasSimpleEdge P D ρ) (hne : ρ ≠ σ) :
    nodes.length / 2 + 1 - m - r ≤ s := by
  have := different_costs h h' edge hne
  omega

/-- Section 8. For r=s=d this is the fixed-list bound 2(m+2d).
This does not assume an optimal adaptive strategy. -/
theorem fixed_list (h : Fits nodes g P D ρ m r) (h' : Fits nodes g P' D' σ m s)
    (edge : HasSimpleEdge P D ρ) (ht : 2 * (m + r + s) ≤ nodes.length) :
    ρ = σ ∧ P' * D = P * D' := by
  have eq : ρ = σ := by
    by_contra hn
    have := different_costs h h' edge hn
    omega
  subst σ
  exact ⟨rfl, known_cost h h' (by omega)⟩

end Elimination
end ForwardDissipation
