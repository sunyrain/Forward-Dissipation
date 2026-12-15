module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# An explicit pair of three-site clocks (§§3–5 and 14)

The independent variable t is the moment-generating argument, i.e. s = -t.
We use the smaller root of x² - q x + k = 0 for one forward step. The
transform of a whole homogeneous three-site turn is its cube. All functions
below are explicit real functions. Derivatives are actual iterated derivatives,
not coefficients supplied by a numerical computation.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Eight
open Filter Topology

/-- Numerator of H(-t) for the second clock, normalized by the ring exit rate. -/
def num (t : ℝ) : ℝ :=
  -232504*t^5 + 8768825*t^4 - 125352448*t^3 + 851660800*t^2 -
  2762473472*t + 3439329280

def den (t : ℝ) : ℝ :=
  2118265*t^4 - 58714624*t^3 + 571822080*t^2 - 2343043072*t + 3439329280

def a (t : ℝ) := 10 - t
def b (t : ℝ) := 82 * num t / den t

def root (k q : ℝ) := (q - Real.sqrt (q^2 - 4*k)) / 2
def x (t : ℝ) := root 9 (a t)
def y (t : ℝ) := root 81 (b t)
def bare (t : ℝ) := x t ^ 3
def delayed (t : ℝ) := y t ^ 3

theorem den_pos {t : ℝ} (ht : t ≤ 4) : 0 < den t := by
  have hp : 0 ≤ 4 - t := by linarith
  rw [show den t = 2118265*(4-t)^4 + 24822384*(4-t)^3 + 70600032*(4-t)^2 +
        44492544*(4-t) + 850176 by unfold den; ring]
  positivity

theorem b_gt {t : ℝ} (ht : t < 4) : 18 < b t := by
  have hp : 0 < 4 - t := by linarith
  apply (lt_div_iff₀ (den_pos ht.le)).mpr
  apply sub_pos.mp
  rw [show 82 * num t - 18 * den t =
      82 * (232504*(4-t)^5 + 3653760*(4-t)^4 + 16803072*(4-t)^3 +
            24938496*(4-t)^2 + 9123840*(4-t)) by unfold num den; ring]
  positivity

/-- Both discriminants are positive up to the common first zero. -/
theorem before_edge {t : ℝ} (ht : t < 4) :
    0 < (a t)^2 - 4*9 ∧ 0 < (b t)^2 - 4*81 := by
  have ha : 6 < a t := by unfold a; linarith
  have hb := b_gt ht
  constructor
  · nlinarith
  · nlinarith

theorem edge :
    a 4 ^ 2 - 4*9 = 0 ∧ b 4 ^ 2 - 4*81 = 0 ∧ bare 4 = 27 ∧ delayed 4 = 729 := by
  norm_num [a, b, bare, delayed, x, y, root, num, den]

theorem cost : 0 < 3 * Real.log 9 ∧ 3 * Real.log 81 = 2 * (3 * Real.log 9) ∧
    2 * Real.log (bare 4) = 3 * Real.log 9 ∧
    2 * Real.log (delayed 4) = 3 * Real.log 81 := by
  obtain ⟨_, _, h₁, h₂⟩ := edge
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  rw [h₁, h₂, show (9 : ℝ) = 3^2 by norm_num, show (81 : ℝ) = 3^4 by norm_num,
      show (27 : ℝ) = 3^3 by norm_num, show (729 : ℝ) = 3^6 by norm_num]
  simp only [Real.log_pow]
  norm_num
  constructor <;> first | ring1 | constructor <;> ring1

theorem x_zero : x 0 = 1 := by
  have e : Real.sqrt 64 = 8 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  norm_num [x, a, root, e]

theorem y_zero : y 0 = 1 := by
  have e : Real.sqrt 6400 = 80 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  norm_num [y, b, num, den, root, e]

private theorem root_eq {k q : ℝ} (hp : 0 < q^2 - 4*k) :
    (root k q)^2 - q*root k q + k = 0 := by
  unfold root
  nlinarith [Real.sq_sqrt hp.le]

theorem roots {t : ℝ} (ht : t < 4) :
    (x t)^2 - a t*x t + 9 = 0 ∧
    den t*(y t)^2 - 82*num t*y t + 81*den t = 0 := by
  obtain ⟨h₁,h₂⟩ := before_edge ht
  refine ⟨root_eq h₁, ?_⟩
  have eq : y t ^ 2 - b t * y t + 81 = 0 := root_eq h₂
  unfold b at eq
  have dne := (den_pos ht.le).ne'
  field_simp at eq
  linarith

private theorem root_analytic {q : ℝ → ℝ} (k : ℝ) (hq : AnalyticAt ℝ q 0)
    (h : q 0 ^ 2 - 4*k ≠ 0) : AnalyticAt ℝ (fun t => root k (q t)) 0 := by
  have hs : AnalyticAt ℝ (fun t => Real.sqrt (q t ^ 2 - 4*k)) 0 :=
    (ContDiffAt.sqrt (((hq.fun_pow 2).fun_sub analyticAt_const).contDiffAt) h).analyticAt
  exact (hq.fun_sub hs).fun_div analyticAt_const (by norm_num)

theorem ana_x : AnalyticAt ℝ x 0 :=
  root_analytic (q := a) 9 (by unfold a; fun_prop) (before_edge (by norm_num : (0:ℝ) < 4)).1.ne'

theorem ana_y : AnalyticAt ℝ y 0 :=
  root_analytic (q := b) 81 (by unfold b num den; fun_prop (disch := norm_num))
    (before_edge (by norm_num : (0:ℝ) < 4)).2.ne'

/-- Eliminating the two step transforms leaves exactly nine powers of t. -/
def gap (t : ℝ) := 82*num t - a t*den t

theorem resultant (t : ℝ) :
    9 * gap t ^ 2 - 72 * a t * gap t * den t + 72^2 * den t ^ 2 =
      t^9 * (893352321 * (161*t - 640)) := by
  unfold gap num den a
  ring

private theorem eliminate (X Y A U D : ℝ)
    (h₁ : X^2 - A*X + 9 = 0) (h₂ : D*Y^2 - U*Y + 81*D = 0) :
    (Y-X)*(D*(Y+X)-U) * ((U-A*D)*(A-X)-72*D) =
      9*(U-A*D)^2 - 72*A*(U-A*D)*D + 72^2*D^2 := by
  have h : (Y-X)*(D*(Y+X)-U) = (U-A*D)*X - 72*D := by
    linear_combination h₂ - D*h₁
  rw [h]
  linear_combination -(U-A*D)^2*h₁

def multiplier (t : ℝ) :=
  (den t * (y t + x t) - 82*num t) * (gap t * (a t - x t) - 72*den t)

def remainder (t : ℝ) :=
  (893352321 * (161*t - 640)) * (y t ^ 2 + y t * x t + x t ^ 2)

theorem contact_identity {t : ℝ} (ht : t < 4) :
    (delayed t - bare t) * multiplier t = t ^ 9 * remainder t := by
  obtain ⟨h₁,h₂⟩ := roots ht
  have h := eliminate (x t) (y t) (a t) (82*num t) (den t) h₁ h₂
  change (y t - x t) * _ * (gap t * (a t - x t) - 72 * den t) =
    9 * gap t ^ 2 - 72 * a t * gap t * den t + 72 ^ 2 * den t ^ 2 at h
  rw [resultant] at h
  unfold delayed bare multiplier remainder
  linear_combination (y t ^ 2 + y t * x t + x t ^ 2) * h

theorem contact_order :
    analyticOrderAt (fun t => delayed t - bare t) 0 = ↑(9 : ℕ) := by
  have hx := ana_x
  have hy := ana_y
  have hF : AnalyticAt ℝ (fun t => delayed t - bare t) 0 :=
    (hy.fun_pow 3).fun_sub (hx.fun_pow 3)
  have hm : AnalyticAt ℝ multiplier 0 := by
    unfold multiplier gap a num den
    fun_prop
  have hr : AnalyticAt ℝ remainder 0 := by unfold remainder; fun_prop
  have hm0 : multiplier 0 ≠ 0 := by norm_num [multiplier, gap, a, num, den, x_zero, y_zero]
  have hr0 : remainder 0 ≠ 0 := by norm_num [remainder, x_zero, y_zero]
  apply hF.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun t => remainder t / multiplier t, hr.fun_div hm hm0, div_ne_zero hr0 hm0, ?_⟩
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 4), hm.continuousAt.eventually_ne hm0]
    with t ht hn
  rw [sub_zero, smul_eq_mul, ← mul_div_assoc]
  exact (eq_div_iff hn).mpr (contact_identity ht)

/-- Equality at all orders through eight, followed by strict inequality at order nine. -/
theorem eight_moments :
    (∀ i : ℕ, i ≤ 8 → iteratedDeriv i delayed 0 = iteratedDeriv i bare 0) ∧
      iteratedDeriv 9 delayed 0 ≠ iteratedDeriv 9 bare 0 := by
  have hb : AnalyticAt ℝ bare 0 := ana_x.fun_pow 3
  have hd : AnalyticAt ℝ delayed 0 := ana_y.fun_pow 3
  obtain ⟨he, hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hd.fun_sub hb)).mp contact_order
  constructor
  · intro i hi
    have hi' := he i (by omega)
    rw [iteratedDeriv_fun_sub hd.contDiffAt hb.contDiffAt] at hi'
    exact sub_eq_zero.mp hi'
  · rw [iteratedDeriv_fun_sub hd.contDiffAt hb.contDiffAt] at hn
    exact sub_ne_zero.mp hn

end ForwardDissipation.Eight
