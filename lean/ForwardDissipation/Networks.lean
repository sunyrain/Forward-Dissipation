module

public import ForwardDissipation.Eight

/-!
# Network tests and a fixed-list seed

These are algebraic parts of the research note. The conversion to passage
laws, the coefficient argument and the continuation in physical rates
are analytic arguments outside this file.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Networks

/-- The three cumulants of the short-circuited lift give a positive
determinant and a strict rational gap. -/
theorem shortcut_gap :
    let μ : ℝ := 128 / 47
    let V : ℝ := 15232 / 47^2
    let K : ℝ := 4316032 / 47^3
    2*μ*K - 3*V^2 = 408862720 / 47^4 ∧
    12*μ^4 / (2*μ*K - 3*V^2) = 196608 / 24955 ∧
    (14 / 5 : ℝ)^2 < 196608 / 24955 ∧
    2 < 1 + 7/10 + (7/10:ℝ)^2/2 + (7/10:ℝ)^3/6 + (7/10:ℝ)^4/24 := by
  norm_num

/-- A special interval with a single eliminated vertex. -/
def X (z : ℝ) := z * (z + 1/2) / (1 + z/2)

def H (z : ℝ) := (z + 1/z)/2 - (3/4)/(z + 1/z + 1)

def C (z : ℝ) := 1/2 + (3/4)/(z + 1/z + 1)

/-- The terminal equation after clearing the positive interval multiplier. -/
theorem diagonal {z : ℝ} (hz : 0 < z) :
    2 * H z * X z = C z * ((X z)^2 + 1) := by
  unfold H X C
  have ha : 0 < 1 + z / 2 := by positivity
  have hb : 0 < z + 1 / z + 1 := by positivity
  field_simp
  ring

/-- Adjacent intervals have opposite endpoint fluxes on the growing solution. -/
theorem flux {z : ℝ} (hz : 0 < z) :
    C z * (1 - (X z)^2) = (1/z - z) * X z := by
  unfold X C
  have ha : 0 < 1 + z / 2 := by positivity
  have hb : 0 < z + 1 / z + 1 := by positivity
  field_simp
  ring

theorem mixture {z : ℝ} (hz : 0 < z) :
    (4 * (X z / X (1/2)) + z * X z / ((1/2)*X (1/2))) / 5 =
    (z^2 / (1/2 : ℝ)^2 + z / (1/2)) / 2 := by
  have h : X (1/2) = 2/5 := by norm_num [X]
  rw [h]
  unfold X
  have ha : 0 < 1 + z / 2 := by positivity
  field_simp
  ring

/-- The time to finish *two* successive turns separates the same pair. -/
theorem two_turn_gap {z : ℝ} (hz : 0 < z) (hu : z < 1 / 2) :
    (15/4 + 5*z) * (X z)^2 - 8*z^3 =
      3*z^2 * (2*z - 1)^2 * (4*z + 5) / (4 * (z + 2)^2) ∧
    0 < (15/4 + 5*z) * (X z)^2 - 8*z^3 := by
  have ha : 0 < 1 + z / 2 := by positivity
  have hb : 0 < z + 2 := by positivity
  have h : (15/4 + 5*z) * (X z)^2 - 8*z^3 =
      3*z^2 * (2*z - 1)^2 * (4*z + 5) / (4 * (z + 2)^2) := by
    unfold X
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  have hn : 2*z - 1 ≠ 0 := by linarith
  positivity

/-- Comparison after raising the two per-segment growth factors to power ten. -/
theorem growth_gap : ((2:ℝ)^3)^5 < ((5/2:ℝ)^5 * 2)^2 := by
  norm_num

/-- The one-site factor uses forward rate w, leaf launch b and return 1/v. -/
theorem leaf_factor {x v y w b s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (h₁ : 1 / w = x*y/v)
    (h₂ : b*v / w = (v-y)*(x-v)/v) :
    1 + s / w + (b*v / w) * s / (1+v*s) = (1+x*s)*(1+y*s)/(1+v*s) := by
  rw [h₂, show s / w = s * (1 / w) by ring, h₁]
  have h : 0 < 1 + v * s := by positivity
  field_simp
  ring

def q (j u : ℝ) := -3 + 3*j*u - j*(j-1)/2*u^2

theorem seed_bracket {j : ℝ} (hj : 1 < j) :
    q j 0 < 0 ∧ 0 < q j (2/j) := by
  have hp : 0 < j := by linarith
  have e : q j (2/j) = 1 + 2/j := by unfold q; field_simp; ring
  rw [e]
  exact ⟨by norm_num [q], by positivity⟩

theorem seed_slope {j u : ℝ} (hj : 1 < j) (hu : j*u < 2) :
    0 < 3*j - j*(j-1)*u := by
  nlinarith [mul_lt_mul_of_pos_left hu (sub_pos.mpr hj)]

theorem seed_negative {j u : ℝ} (h : q j u = 0) (hu : j*u < 2) :
    1 - 2*j*u + j*(j-1)/2*u^2 < 0 := by
  unfold q at h
  linarith

/-- Adding a multiple of the first row to the second preserves the Jacobian. -/
theorem seed_rank {a b c x : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    a * (c + x * b) - b * (x * a) ≠ 0 := by
  rw [show a * (c + x * b) - b * (x * a) = a*c by ring]
  exact mul_ne_zero ha hc

end ForwardDissipation.Networks
