import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Algebra supplement to Three-Landings.tex.
   The spectral continuation, existence of the two frames, resolvent
   estimates and pole counting are proved in the manuscript. -/

noncomputable section
namespace ThreeLandings

def avg (a b c : ℝ) := (a+b+c)/3
def pairs (a b c : ℝ) := (a*b+b*c+c*a)/3
def binary (x y : ℝ) := (x+y)/2

theorem continued_spread (a b c : ℝ) :
    18*(avg a b c ^ 2 - pairs a b c) =
      (a-b)^2 + (b-c)^2 + (c-a)^2 := by
  unfold avg pairs
  ring

theorem zero_spread (a b c : ℝ) (h : avg a b c ^ 2 = pairs a b c) :
    a = b ∧ b = c := by
  have hh := continued_spread a b c
  rw [h, sub_self, mul_zero] at hh
  constructor
  · nlinarith [sq_nonneg (b-c), sq_nonneg (c-a)]
  · nlinarith [sq_nonneg (a-b), sq_nonneg (c-a)]

theorem binary_spread (x y : ℝ) :
    binary x y ^ 2 - x*y = ((x-y)/2)^2 := by
  unfold binary
  ring

/-- A strict three-factor inequality, used for the distinct period costs. -/
theorem strict_product (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : a ≠ b) : a*b*c < avg a b c ^ 3 := by
  have h : 0 < (a-b)^2 * c := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hc
  have k : 0 ≤ (a+b-2*c)^2 * (4*a+4*b+c) := by positivity
  unfold avg
  nlinarith

/-- The rank-one labels solve a cubic with only one free coefficient. -/
theorem cubic_product (f g a b : ℝ) (h : a^2+a*b+b^2 = 3) :
    (f+a*g)*(f+b*g)*(f-(a+b)*g) =
      f^3-3*f*g^2-a*b*(a+b)*g^3 := by
  have aux := congrArg (fun z => z*f*g^2) h
  linarith only [aux]

/-- A double zero in the middle of an interlacing triple would force
    the two outer leading coefficients to have the same sign. -/
theorem outer_sign (l u x e k : ℝ) (hl : l < x) (hu : x < u)
    (he : l < e) (hf : e < u) (hk : k ≠ 0) :
    0 < (k*(l-x)*(l-e))*(k*(u-x)*(u-e)) := by
  have a : 0 < (x-l)*(e-l)*(u-x)*(u-e) := by
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr he))
      (sub_pos.mpr hu)) (sub_pos.mpr hf)
  have h := mul_pos (sq_pos_of_ne_zero hk) a
  linarith only [h]

/-- Two independent evaluations recover an explicit coefficient combination
    used when changing the basis of Wronskians. -/
theorem evaluation_change (x y a b c : ℝ) :
    (b + (x+y)*c)*(x-y) =
      (a+x*b+x^2*c)-(a+y*b+y^2*c) := by
  ring

def corr (w x y u v : ℝ) := -x*u-y*v+w*(x*v-y*u)
def two (w f x y : ℝ) := f^2-x^2-2*w*x*y+y^2

theorem rank_two_residual (w x y u v : ℝ) (hw : w^2 = 3) :
    corr w x y u v + (x-w*y)*(u-w*v) = 2*y*(v-w*u) := by
  unfold corr
  have h := congrArg (fun t => t*y*v) hw
  linarith only [h]

theorem rank_two_total (w f x y : ℝ) (hw : w^2 = 3) :
    (f+x-w*y)*(f-x+w*y) + 4*y*(y-w*x) = two w f x y := by
  unfold two
  have h := congrArg (fun t => t*y^2) hw
  linarith only [h]

theorem aligned_total (w a b c : ℝ) (hw : w^2 = 3) :
    two w (avg a b c) ((2*a-b-c)/6) (w*(b-c)/6) =
      (2*a*c+b^2)/3 := by
  unfold two avg
  have h : w^2*((b-c)^2-2*(2*a-b-c)*(b-c)) =
      3*((b-c)^2-2*(2*a-b-c)*(b-c)) := by rw [hw]
  linarith only [h]

theorem radial_total (w x t : ℝ) :
    two w 1 x (t*(1+x)) =
      (1+x)*((1+w*t)*(1-x)+(t^2-w*t)*(1+x)) := by
  unfold two
  ring

theorem opposite_chord (x y a b l : ℝ) (hx : x^2 + y^2 = 1)
    (ha : a = -1+l*(1+x)) (hb : b = l*y)
    (hd : x*a+y*b = -1/2) : a = x-3/2 := by
  rw [ha, hb] at hd
  rw [ha]
  have h := congrArg (fun z => z*l) hx
  linarith only [h, hd]

theorem chord_positive (w x t : ℝ) (hw : 0 < w) (hl : -1 < x)
    (hu : x < 1) (ht : t < 0) (hs : 0 < 1+w*t) :
    0 < two w 1 x (t*(1+x)) := by
  rw [radial_total]
  have a : 0 < 1+x := by linarith
  have b : 0 < 1-x := sub_pos.mpr hu
  have c : 0 < t^2-w*t := by nlinarith [mul_neg_of_pos_of_neg hw ht]
  exact mul_pos a (add_pos (mul_pos hs b) (mul_pos c a))

/-- At the outermost pole each label has order in {-1, 0, 1}.
    The two remaining orders, given a pole, must be zero and one. -/
theorem outer_orders (a b : ℤ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hs : -1+a+b = 0) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  omega

/-- A quadratic trigonometric polynomial with four possible zero angles
    at a nonzero residue accommodates at most two disjoint triples. -/
theorem outer_count (k : ℕ) (h : 2*k ≤ 4) : k ≤ 2 := by
  omega

/-- This is the dual conic test on the unit circle. -/
theorem dual_conic (w x y : ℝ) (h : x^2+y^2 = 1) :
    1-x^2-2*w*x*y+y^2 = 2*y*(y-w*x) := by
  linarith only [h]

/-- When the first branch has at most one zero from each triple and that
    zero has order at most m, the two on the other branch have order ≥ 2m. -/
theorem high_orders (m a b c d : ℕ) (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m)
    (hc : a+c = 3*m) (hd : b+d = 3*m) : m+1 ≤ min c d := by
  omega

/-- The two orders cannot agree if one branch has two distinct orders and
    the other branch has none, as needed at the projection centre. -/
theorem incompatible_ratio (a b : ℤ) (ha : a+b = 3) : a-b ≠ 0 := by
  omega

/-- Compare the ramification budget to the common denominator. -/
theorem projection_limit (e d : ℕ) (he : 0 < e) (hd : 2*e ≤ d) :
    2*e-2 < d := by
  omega


/-- Combining the two projected mixed-resolvent entries. -/
theorem mixed_quadratic (t x y : ℝ) :
    (t+2)*(t+2*x)+2*(t+2*x)*(y-1) = (t+2*x)*(t+2*y) := by
  ring

/-- A vanishing first diagonal mass eliminates the off-diagonal atom
    of the two-dimensional positive matrix measure. -/
theorem no_off_diagonal_atom (a b c : ℝ) (ha : a = 0) (h : b^2 ≤ a*c) : b = 0 := by
  rw [ha, zero_mul] at h
  nlinarith

/-- The large and small roots are encoded by their sum and product. -/
theorem root_sum (t x y d C : ℝ) (hp : t*x*y = d)
    (hs : (t+2*x)*(t+2*y) = C) :
    2*t^2*(x+y) = C*t-t^3-4*d := by
  rw [← hs, ← hp]
  ring

/-- The signed discriminant of the sextic in the trace argument. -/
theorem sextic_sign (d : ℝ) (hd : 0 < d) (h : d ≠ 1) :
    -(2:ℝ)^28*3^6*d^6*(d-1)^2*(2*d+1)^3*(8*d+1) < 0 := by
  have h₁ : 0 < (d-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have h₂ : 0 < (2:ℝ)^28*3^6*d^6*(d-1)^2*(2*d+1)^3*(8*d+1) := by positivity
  simpa only [neg_mul, neg_lt_zero] using h₂


/-- The cross products at the second alignment agree after applying
    the common projective ratio. -/
theorem aligned_relation (x y u v : ℝ)
    (h : (1-y)*(4*u+1+v) = (1-v)*(4*x+1+y)) :
    (1+2*x)*(v-1) = (1+2*u)*(y-1) := by
  linarith only [h]

/-- A strictly increasing scalar map has no nonconstant three-cycle. -/
theorem increasing_cycle (f : ℝ → ℝ)
    (hf : ∀ x y : ℝ, 0 < x → x < y → f x < f y)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : f a = b) (hbc : f b = c) (hca : f c = a) : a = b ∧ b = c := by
  rcases lt_trichotomy a b with h | h | h
  · have h₁ := hf a b ha h
    rw [hab, hbc] at h₁
    have h₂ := hf b c hb h₁
    rw [hbc, hca] at h₂
    linarith
  · exact ⟨h, hab.symm.trans ((congrArg f h).trans hbc)⟩
  · have h₁ := hf b a hb h
    rw [hbc, hab] at h₁
    have h₂ := hf c b hc h₁
    rw [hca, hbc] at h₂
    linarith

/-- The nonzero component of the radial derivative after clearing
    the positive denominator. -/
theorem radial_test (c t : ℝ) (hc : c ≤ 1) (ht : 0 < t) (hu : t < 1) :
    0 < 2*t*(1+t^2-2*t*c) := by
  have h : 0 < 1+t^2-2*t*c := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne), mul_le_mul_of_nonneg_left hc ht.le]
  exact mul_pos (by positivity) h

theorem derivative_identity (t c : ℝ) :
    -2*t*(1-3*t^2+2*c*t^3) + 4*t*(1-t^2)*(1-c*t) = 2*t*(1+t^2-2*t*c) := by
  ring

/-- The two derivative tests use a nonsingular projective coordinate map. -/
theorem jacobian_test (t p : ℝ) (ht : 0 < t) (hu : t < 1) (hp : 0 < p) :
    0 < 36*t^4*(1-t^2)/p^3 := by
  have h : 0 < 1-t^2 := by nlinarith
  positivity

/-- Shifting the second column by a multiple of the first leaves the
    quadratic coefficient of the determinant unchanged. -/
theorem shifted_determinant (a b c d u v x y z : ℝ) :
    a*(d+z*(v-b)+z^2*y) - b*(c+z*(u-a)+z^2*x) =
      (a*d-b*c) + z*(a*v-b*u) + z^2*(a*y-b*x) := by
  ring


end ThreeLandings

#print axioms ThreeLandings.continued_spread
#print axioms ThreeLandings.zero_spread
#print axioms ThreeLandings.binary_spread
#print axioms ThreeLandings.strict_product
#print axioms ThreeLandings.cubic_product
#print axioms ThreeLandings.outer_sign
#print axioms ThreeLandings.evaluation_change
#print axioms ThreeLandings.rank_two_residual
#print axioms ThreeLandings.rank_two_total
#print axioms ThreeLandings.aligned_total
#print axioms ThreeLandings.radial_total
#print axioms ThreeLandings.opposite_chord
#print axioms ThreeLandings.chord_positive
#print axioms ThreeLandings.outer_orders
#print axioms ThreeLandings.outer_count
#print axioms ThreeLandings.dual_conic
#print axioms ThreeLandings.high_orders
#print axioms ThreeLandings.incompatible_ratio
#print axioms ThreeLandings.projection_limit
#print axioms ThreeLandings.mixed_quadratic
#print axioms ThreeLandings.no_off_diagonal_atom
#print axioms ThreeLandings.root_sum
#print axioms ThreeLandings.sextic_sign
#print axioms ThreeLandings.aligned_relation
#print axioms ThreeLandings.increasing_cycle
#print axioms ThreeLandings.radial_test
#print axioms ThreeLandings.derivative_identity
#print axioms ThreeLandings.jacobian_test
#print axioms ThreeLandings.shifted_determinant
