import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Selected algebra and counting steps in Shorter-Windows.tex.
   Matrices of transforms and the analytic arguments are treated on paper. -/

noncomputable section
namespace ShorterWindows

/-- Equality to the lag-zero correlation forces invariance under that shift. -/
theorem period_from_correlation {p : ℕ} (h : Fin p → ℝ)
    (e : Equiv.Perm (Fin p)) (he : ∑ i, h i * h (e i) = ∑ i, h i ^ 2) :
    ∀ i, h (e i) = h i := by
  have hh : ∑ i, (h (e i) - h i)^2 = 0 := by
    simp_rw [show ∀ i, (h (e i)-h i)^2 = h (e i)^2 + h i^2 - 2*(h i*h (e i))
      from fun i => by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      he, Equiv.sum_comp e (fun i => h i ^ 2)]
    ring
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (h (e i) - h i))).mp hh i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- The known lags include both sides of the shorter period comparison. -/
theorem short_lags (q r : ℕ) (hr : 2 ≤ r) (hq : r+2 ≤ q) :
    1 ≤ r ∧ r ≤ q-2 ∧ 1 ≤ q-r ∧ q-r ≤ q-2 := by omega

theorem transfer_lag (a b : ℕ → ℝ) (q r : ℕ) (hr : 2 ≤ r) (hq : r+2 ≤ q)
    (same : ∀ i, 1 ≤ i → i ≤ q-2 → a i = b i)
    (symm : a r = a (q-r)) (period : b r = b 0) : b (q-r) = b 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := short_lags q r hr hq
  rw [← same (q-r) h₃ h₄, ← symm, same r h₁ h₂, period]

/-- One nontrivial residue contributes one ordered tensor. -/
theorem mixed_correction (g p z v w : ℝ) :
    (g*p+z)*v + (g*(1-p)-z)*w = g*(p*v+(1-p)*w) + z*(v-w) := by ring

/-- Scalar entry of the shifted Gram calculation in (6). -/
theorem shift_difference (q r v g m z d₀ d₁ : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hv : 0 < v) :
    v*(q*d₀-1)*g + (v*(q*d₁-1)-v*(q*d₀-1))*(m*z/(q*r*v)) =
    v*(q*d₀-1)*g + (m*z/r)*(d₁-d₀) := by
  field_simp
  ring

theorem first_difference_lag (q v : ℝ) :
    2*(-v)-(q-1)*v-(-v) = -q*v := by ring

theorem even_quartic (a b c d : ℝ) (h : a+b+c+d = 0)
    (k : a*b*c + a*b*d + a*c*d + b*c*d = 0) :
    (a+b)*(a+c)*(b+c) = 0 := by
  have he : d = -(a+b+c) := by linarith
  rw [he] at k
  linarith only [k]

theorem quartic_two_nonzero (a b c d : ℝ) (h : a+b+c+d = 0)
    (k : a*b*c + a*b*d + a*c*d + b*c*d = 0)
    (hlag : a*c+b*d = 0) : a*b*c = 0 ∧ a*b*d = 0 ∧ a*c*d = 0 ∧ b*c*d = 0 := by
  rcases mul_eq_zero.mp (even_quartic a b c d h k) with hab | hbc
  · rcases mul_eq_zero.mp hab with hab | hac
    · have h₁ : b = -a := by linarith
      have h₂ : d = -c := by linarith
      rw [h₁,h₂] at hlag ⊢
      have hz : a*c = 0 := by linarith
      rcases mul_eq_zero.mp hz with ha | hc
      · simp [ha]
      · simp [hc]
    · have h₁ : c = -a := by linarith
      have h₂ : d = -b := by linarith
      rw [h₁,h₂] at hlag ⊢
      have ha : a = 0 := by nlinarith [sq_nonneg b]
      simp [ha]
  · have h₁ : c = -b := by linarith
    have h₂ : d = -a := by linarith
    rw [h₁,h₂] at hlag ⊢
    have hz : a*b = 0 := by linarith
    rcases mul_eq_zero.mp hz with ha | hb
    · simp [ha]
    · simp [hb]

/-- Eliminate the correction to the product by comparing the two cuts.
    The products here have been divided by the common power of B. -/
theorem shorter_product (q b c e u y : ℝ) (hq : 3 < q)
    (hu : q*u = q*b+(q-1)*(c+e-2*b))
    (hy : (q-1)*((q-2)*c*e+b*(c+e)) = q*((q-1)*b*u+(q-2)*y)) :
    q*(b*u+y) = (q-1)*c*e+b^2 := by
  have h₁ := congrArg (fun x => b*x) hu
  apply mul_left_cancel₀ (show q-2 ≠ 0 by linarith)
  linarith only [hy,h₁]

/-- Two norms fix the trace of the ratio. -/
theorem trace_from_norms (r x y u v : ℝ) (hr : 0 < r) (h : x*y = u*v)
    (k : (1+r*x)*(1+r*y) = (1+r*u)*(1+r*v)) : x+y = u+v := by
  have hn := congrArg (fun z => r^2*z) h
  apply mul_left_cancel₀ hr.ne'
  linarith only [k,hn]

theorem two_roots (x y u v : ℝ) (h : x*y = u*v) (k : x+y = u+v) :
    x = u ∨ x = v := by
  have hv : (x-u)*(x-v) = 0 := by
    have ht := congrArg (fun z => x*z) k
    linarith only [h,ht]
  simpa [sub_eq_zero] using mul_eq_zero.mp hv

/-- A line and a plane give the same obstruction once the pole counts hold. -/
theorem line_count (q k : ℕ) (h₁ : q ≤ k+2) (h₂ : k ≤ 2) : q ≤ 4 := by omega

theorem plane_count (q f g : ℕ)
    (h : 2*q ≤ f+g+4) (a : 2*f ≤ q) (b : 2*g ≤ q) : q ≤ 4 := by omega

theorem alternating_component (a b c : ℝ) :
    ((a+b)^2+(-a+c)^2+(a-b)^2+(-a-c)^2 +
      2*((a+b)*(a-b)+(-a+c)*(-a-c)))/4 = 2*a^2 := by ring

theorem third_moment (a b c : ℝ) :
    (a+b)^3+(-a+c)^3+(a-b)^3+(-a-c)^3 = 6*a*(b^2-c^2) := by ring

theorem square_forced (a b c u v : ℝ) (h₂ : b^2+c^2 = u^2+v^2)
    (h₃ : a*(b^2-c^2) = a*(u^2-v^2)) (ha : a ≠ 0) :
    b = u ∨ b = -u := by
  have h₄ := mul_left_cancel₀ ha h₃
  have ht : (b-u)*(b+u) = 0 := by linarith
  rcases mul_eq_zero.mp ht with hu | hu
  · exact Or.inl (sub_eq_zero.mp hu)
  · exact Or.inr (by linarith)

/-- The two poles have full order. Classify the two remaining orders. -/
theorem square_orders (m a b : ℤ) (hm : 1 ≤ m) (hd : m ≤ 2)
    (ha : a ≤ 2) (hb : b ≤ 2) (hs : a+b = 2*m) :
    (m=1 ∧ ((a=1 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=2 ∧ b=0))) ∨
    (m=2 ∧ a=2 ∧ b=2) := by omega

theorem no_three_squares (k : ℕ) (h : 2*k ≤ 4) : k ≤ 2 := by omega

/-- Two independent zero directions eliminate the odd harmonic. -/
theorem kill_odd (p q a b c d : ℝ) (h : a*d-b*c ≠ 0)
    (hx : p*a+q*b = 0) (hy : p*c+q*d = 0) : p = 0 ∧ q = 0 := by
  constructor
  · apply mul_left_cancel₀ h
    linarith only [congrArg (fun x => x*d) hx, congrArg (fun x => x*b) hy]
  · apply mul_left_cancel₀ h
    linarith only [congrArg (fun x => x*a) hy, congrArg (fun x => x*c) hx]

end ShorterWindows

#print axioms ShorterWindows.period_from_correlation
#print axioms ShorterWindows.short_lags
#print axioms ShorterWindows.transfer_lag
#print axioms ShorterWindows.mixed_correction
#print axioms ShorterWindows.shift_difference
#print axioms ShorterWindows.first_difference_lag
#print axioms ShorterWindows.even_quartic
#print axioms ShorterWindows.quartic_two_nonzero
#print axioms ShorterWindows.shorter_product
#print axioms ShorterWindows.trace_from_norms
#print axioms ShorterWindows.two_roots
#print axioms ShorterWindows.line_count
#print axioms ShorterWindows.plane_count
#print axioms ShorterWindows.alternating_component
#print axioms ShorterWindows.third_moment
#print axioms ShorterWindows.square_forced
#print axioms ShorterWindows.square_orders
#print axioms ShorterWindows.no_three_squares
#print axioms ShorterWindows.kill_odd
