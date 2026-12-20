import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Companion algebra for Two-Landings.tex. All transfer identities below
   allow a variable b. The pole isolation, construction of the rates and
   stopped-path proof are checked separately. -/

noncomputable section
namespace TwoLandings

def N (s b : ℝ) := s^2+2*(b+1)*s+b+2
def C (s b : ℝ) :=
  s^3+(4*b+1)*s^2+(4*b^2+2*b+1)*s+2*b^2+2*b-1
def D (s b : ℝ) :=
  (s+2*b+1)*C s b*N s b-(b+1)*(s+1)*(C s b+(s+1)*(s+2*b-1)*(s+2*b+1))
def left (s b x : ℝ) := x*((s+2*b-1)*x-b+1)
def right (s b x : ℝ) := x*((s+1)*x+b-1)
def quadratic (s b x : ℝ) := (s+1)*x^2-N s b*x+(b+1)*(s+1)
def correction (s b x : ℝ) := x*((s+2*b)^2-b+(s+2*b-1)*x)

theorem mean (s b x : ℝ) :
    left s b x + right s b x = 2*(s+b)*x^2 := by
  unfold left right
  ring

theorem second (s b x : ℝ) :
    (s+b)^2*x^4 - left s b x * right s b x = ((b-1)*x*(x-1))^2 := by
  unfold left right
  ring

set_option maxHeartbeats 1200000 in
theorem first_link (s b x : ℝ) (hq : quadratic s b x = 0) :
    D s b * left s b x =
      2*(b+1)*(s+1)*(s+b)^3*(s+2*b+1) + C s b * left s b x * right s b x := by
  have h : D s b * left s b x -
      (2*(b+1)*(s+1)*(s+b)^3*(s+2*b+1) + C s b * left s b x * right s b x)
      = -quadratic s b x * (2*(s+b)^3*(s+2*b+1)+C s b * correction s b x) := by
    unfold D left right quadratic N C correction
    ring
  rw [hq, neg_zero, zero_mul] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1200000 in
theorem second_link (s b x : ℝ) (hq : quadratic s b x = 0) :
    D s b * right s b x =
      2*b*(b+1)*(s+1)*(s+b)*C s b + (s+1)^2*(s+2*b+1)*left s b x * right s b x := by
  have h : D s b * right s b x -
      (2*b*(b+1)*(s+1)*(s+b)*C s b + (s+1)^2*(s+2*b+1)*left s b x * right s b x)
      = -quadratic s b x * (2*b*(s+b)*C s b+(s+1)^2*(s+2*b+1)*correction s b x) := by
    unfold D left right quadratic N C correction
    ring
  rw [hq, neg_zero, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Exact comparison of the squared cycle ratios. -/
theorem strict_cost (b : ℝ) (hb : 1 < b) :
    4*b*(b+1)^2 < ((b+1)^2)^2 := by
  have aux : 0 < ((b-1)*(b+1))^2 := by positivity
  linarith

/-- A slow positive residue cancels the two negative weights using
    two disjoint paths. The input units are those of the printed table. -/
theorem remaining_weight (x y z : ℝ) (hx : 475 < x) (hy : -40 < y)
    (hz : -411 < z) : 0 < x+y+z := by
  linarith

theorem gamma_slack (a d u v : ℝ) (ha : 99 < a) (hd : 721 < d)
    (hu : -40 < u) (hv : v < 156) (hs : 0 ≤ v-u) :
    (v-u)^2 < a*d := by
  have h₁ := mul_lt_mul_of_pos_right ha (by linarith : 0 < d)
  have h₂ : v-u < 196 := by linarith
  nlinarith

/-- Allocate the available diagonal residues at a pole in proportion to
    the absolute cross weight. -/
theorem allocation (a d t w : ℝ) (hd : 0 < d)
    (ht : 0 < t) (hr : d*t^2 = a) (hb : w^2 ≤ a*d) :
    w*t ≤ a ∧ w ≤ d*t := by
  have h : w ≤ d*t := by
    have sq : w^2 ≤ (d*t)^2 := by
      nlinarith [congrArg (fun z => z*d) hr]
    by_contra! h
    nlinarith [mul_pos hd ht]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h ht.le], h⟩

/-- The two simple poles of the transfer along a two-vertex interior
    have equal magnitudes and opposite signs. -/
theorem paired_transfer (x y w s : ℝ) :
    w*(s+y)-w*(s+x) = w*(y-x) := by
  ring

end TwoLandings

#print axioms TwoLandings.mean
#print axioms TwoLandings.second
#print axioms TwoLandings.first_link
#print axioms TwoLandings.second_link
#print axioms TwoLandings.strict_cost
#print axioms TwoLandings.remaining_weight
#print axioms TwoLandings.gamma_slack
#print axioms TwoLandings.allocation
#print axioms TwoLandings.paired_transfer
