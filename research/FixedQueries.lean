import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Local algebra from Fixed-Queries.tex.
   The spectral representation, Hermite interpolation, passage to a
   compact class and the two applications of the implicit function
   theorem are not supplied by these lemmas. -/
namespace FixedQueries

/-- Bound the multiplier degree with one retained pole per occupied gap. -/
theorem order_bound (m d n r r₂ g : ℕ)
    (hm : 3 ≤ m) (hd : 1 ≤ d) (hnm : n ≤ m)
    (hr : r ≤ d) (hr₂ : r₂ ≤ d) (hg : r = 0 ∨ 1 ≤ g) :
    m + ((n+2*r-1-2*g) + 2*r₂) < 2*(m+2*d)-2 := by
  omega

/-- The common sign at a band, after collecting the two sign factors. -/
theorem band_residue (z a b l : ℝ) (h : 0 < a*b) (hl : l ≠ 0) (hz : z ≠ 0) :
    0 < z^2 * l^2 * a / b := by
  have hb : b ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact lt_irrefl _ h
  have he : z^2 * l^2 * a / b = z^2 * l^2 * (a*b) / b^2 := by
    field_simp
  rw [he]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hz) (sq_pos_of_ne_zero hl)) h)
    (sq_pos_of_ne_zero hb)

/-- Clearing the other denominator preserves the weak residue sign,
    including shared or cancelled poles. -/
theorem retained_pole (p a z : ℝ) (h : p*a < 0) :
    0 ≤ -(p*a) * z^2 :=
  mul_nonneg (neg_nonneg.mpr h.le) (sq_nonneg _)

/-- Cancellation of rho1 against its term in the true ratio. -/
theorem residual (ρ₁ ρ₂ x y : ℝ) :
    (ρ₁-ρ₂)*x - (1/x+ρ₁*x) + (1/y+ρ₂*y) =
    1/y-1/x+ρ₂*(y-x) := by ring

/-- Stability estimate in the ordered case. For exact data err = 0. -/
theorem separate (ρ₁ ρ₂ I J err : ℝ) (hI : 0 < I) (hJ : 0 ≤ J)
    (he : (ρ₁-ρ₂)*I + J ≤ err) : ρ₁ - ρ₂ ≤ err / I := by
  apply (le_div_iff₀ hI).mpr
  linarith

/-- h6 shifted by 6/5 has strictly positive derivative on the right. -/
theorem seed_derivative (z : ℝ) (hz : 0 ≤ z) :
    0 < 6*z^5 + 33*z^4 + (1752/25)*z^3 + (8718/125)*z^2 + 30*z + 3 := by
  positivity

/-- In the test Jacobian, h7 = g7 + x h6 at h6 = 0. -/
theorem seed_rank (hx hv x : ℝ) (h : 0 < hx) :
    0 < hx*(12/5+x*hv) - hv*(x*hx) := by
  nlinarith

end FixedQueries
#print axioms FixedQueries.order_bound
#print axioms FixedQueries.band_residue
#print axioms FixedQueries.retained_pole
#print axioms FixedQueries.residual
#print axioms FixedQueries.separate
#print axioms FixedQueries.seed_derivative
#print axioms FixedQueries.seed_rank
