import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Algebra of Sparse-Splits.tex. The pole brackets and signs have an
   exact rational audit. The construction and the passage proof are on paper. -/

noncomputable section
namespace SparseSplits

/-- Two terminal identities after clearing v. -/
theorem transfer_identities (l r α x y v u δ : ℝ)
    (hn : α*(x*y)*l = r) (hs : x+y = u) (hd : x-y = v*δ) :
    α*x*(l*u-l*v*δ) = 2*r ∧ r*u+r*v*δ = 2*r*x := by
  rw [← hs, mul_assoc l, mul_assoc r, ← hd]
  constructor <;> linarith only [hn]

theorem transfer_determinant (l r α x y v u δ : ℝ)
    (hn : α*(x*y)*l = r) (hs : x+y = u) (hd : x-y = v*δ) :
    α*l*r*u^2-4*r^2 = α*l*r*(v*δ)^2 := by
  rw [← hd, ← hs]
  linarith only [congrArg (fun z => z*r) hn]

/-- Incoming and outgoing odd parts cancel at the same terminal. -/
theorem gluing (a b c x y u w : ℝ)
    (hin : a+c = w*x) (hout : (b-c)*y = u) :
    (a+b)*y = u+w*x*y := by
  rw [← hin, ← hout]
  ring

theorem cubic_trace (x y : ℝ) : x^3+y^3 = (x+y)^3-3*x*y*(x+y) := by ring

theorem cubic_difference (x y : ℝ) :
    x^3-y^3 = (x-y)*((x+y)^2-x*y) := by ring

theorem quartic_trace (x y : ℝ) :
    x^4+y^4 = (x+y)^4-4*x*y*(x+y)^2+2*(x*y)^2 := by ring

theorem quartic_difference (x y : ℝ) :
    x^4-y^4 = (x-y)*(x+y)*((x+y)^2-2*x*y) := by ring

/-- Exact signs on the slack needed before assigning the two F pairs. -/
theorem free_mass (w u v : ℝ) (hw : 4759 < w) (hu : -393 < u)
    (hv : -4102 < v) : 0 < w+u+v := by linarith

/-- A three-vertex branch supplies a (+,-,+) transfer with the first two
    moments zero. Its numerator then reduces to a positive constant. -/
theorem triple_transfer (u v a b c s : ℝ) (h : u*(b-a) = v*(c-b)) :
    u*(s+b)*(s+c)-(u+v)*(s+a)*(s+c)+v*(s+a)*(s+b) =
      u*(b-a)*(c-a) := by
  linarith only [congrArg (fun t => t*(s+a)) h]

theorem triple_left_weight (t a b c : ℝ) (hab : a < b) (hbc : b < c)
    (ht : 0 < t) :
    0 < t*(c-b)/(c-a) ∧ t*(c-b)/(c-a) < t := by
  have ha : 0 < c-a := by linarith
  constructor
  · exact div_pos (mul_pos ht (by linarith)) ha
  · apply (div_lt_iff₀ ha).mpr
    exact mul_lt_mul_of_pos_left (by linarith) ht

theorem triple_moments (u v a b c : ℝ) (h : u*(b-a) = v*(c-b)) :
    u-(u+v)+v = 0 ∧ a*u-b*(u+v)+c*v = 0 := by constructor <;> linarith

theorem last_two_poles (u v a b : ℝ) (hab : a < b)
    (hz : u+v = 0) (ho : a*u+b*v = 0) : u = 0 ∧ v = 0 := by
  have h : (b-a)*v = 0 := by linarith only [ho, congrArg (fun z => a*z) hz]
  have hv := (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hab).ne'
  constructor <;> linarith

theorem path_ratio (a b c r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hr : 0 < r) :
    (r*b/a)/(r*a/b) * ((r*c/b)/(r*b/c)) = (c/a)^2 := by
  field_simp

theorem paired_window (z x y : ℝ) :
    z*(x+y)+z*(x-y) = 2*(z*x) := by ring

theorem opposite_lag (x y : ℝ) :
    (x+y)*(x-y)+(x-y)*(x+y)-2*x*x = -2*y^2 := by ring

theorem lag_detection (x y : ℝ) (hy : y ≠ 0) :
    (x+y)*(x-y)+(x-y)*(x+y) < 2*x*x := by
  linarith only [opposite_lag x y, sq_pos_of_ne_zero hy]

theorem exact_gap : ((11/10:ℝ)+1)^2/(4*(11/10)) = 441/440 := by norm_num

theorem phase_count (u h : ℕ) (hh : 1 ≤ h) :
    10 + 2*11 + 6 + 2*15 + (h-1)*2*(23+18) + (15+11)*u =
    82*h-14 + 26*u := by omega

end SparseSplits

#print axioms SparseSplits.transfer_identities
#print axioms SparseSplits.transfer_determinant
#print axioms SparseSplits.gluing
#print axioms SparseSplits.cubic_trace
#print axioms SparseSplits.cubic_difference
#print axioms SparseSplits.quartic_trace
#print axioms SparseSplits.quartic_difference
#print axioms SparseSplits.free_mass
#print axioms SparseSplits.triple_transfer
#print axioms SparseSplits.triple_left_weight
#print axioms SparseSplits.triple_moments
#print axioms SparseSplits.last_two_poles
#print axioms SparseSplits.path_ratio
#print axioms SparseSplits.paired_window
#print axioms SparseSplits.opposite_lag
#print axioms SparseSplits.lag_detection
#print axioms SparseSplits.exact_gap
#print axioms SparseSplits.phase_count
