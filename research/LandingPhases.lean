import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The finite step of Landing-Phases.tex, by stabilization of kernels.
   No stochastic process, stopping argument or Perron limit is assumed to
   have been formalized by this file. -/
noncomputable section
namespace LandingPhases
open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Vectors whose first n tests vanish. -/
def silent (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] ℝ) : ℕ → Submodule ℝ V
  | 0 => ⊤
  | n+1 => LinearMap.ker f ⊓ (silent A f n).comap A

theorem silent_step (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] ℝ) (n : ℕ) (v : V) :
    v ∈ silent A f (n+1) ↔ f v = 0 ∧ A v ∈ silent A f n := by
  rw [silent]
  rfl

theorem descending (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] ℝ) (n : ℕ) :
    silent A f (n+1) ≤ silent A f n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro v hv
    rw [silent_step] at hv ⊢
    exact ⟨hv.1, ih hv.2⟩

theorem stable [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] ℝ) :
    ∃ k ≤ finrank ℝ V, silent A f (k+1) = silent A f k := by
  by_contra no
  have drop : ∀ k ≤ finrank ℝ V, finrank ℝ (silent A f (k+1)) < finrank ℝ (silent A f k) := by
    intro k hk
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (descending A f k) (fun h => no ⟨k, hk, h⟩))
  have bound : ∀ n ≤ finrank ℝ V + 1, finrank ℝ (silent A f n) + n ≤ finrank ℝ V := by
    intro n
    induction n with
    | zero => intro _; exact (silent A f 0).finrank_le
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      have hd := drop n (by omega)
      omega
  have h := bound (finrank ℝ V + 1) le_rfl
  omega

/-- One scalar linear observation on the entire orbit. -/
theorem all_tests [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (f : V →ₗ[ℝ] ℝ)
    (w : ℕ → V) (step : ∀ n, w (n+1) = A (w n))
    (initial : ∀ n < finrank ℝ V, f (w n) = 0) :
    ∀ n, f (w n) = 0 := by
  have fill : ∀ k n, n + k ≤ finrank ℝ V → w n ∈ silent A f k := by
    intro k
    induction k with
    | zero => intro n _; rw [silent]; exact Submodule.mem_top
    | succ k ih =>
      intro n hn
      rw [silent_step, ← step]
      exact ⟨initial n (by omega), ih (n+1) (by omega)⟩
  obtain ⟨k, hk, he⟩ := stable A f
  have stay : ∀ n, w n ∈ silent A f k := by
    intro n
    induction n with
    | zero => exact fill k 0 (by omega)
    | succ n ih =>
      rw [← he, silent_step] at ih
      rw [step]
      exact ih.2
  intro n
  have h := stay n
  rw [← he, silent_step] at h
  exact h.1

/-- For fixed Laplace argument, compare the two matrix representations.
    Test zero is the common normalization, hence only dim V + dim W - 1
    observations at strictly positive lengths are used. -/
theorem compare_orbits [FiniteDimensional ℝ V]
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] V) (B : W →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) (g : W →ₗ[ℝ] ℝ)
    (x : ℕ → V) (y : ℕ → W)
    (sx : ∀ n, x (n+1) = A (x n)) (sy : ∀ n, y (n+1) = B (y n))
    (initial : ∀ n < finrank ℝ V + finrank ℝ W, f (x n) = g (y n)) :
    ∀ n, f (x n) = g (y n) := by
  let F := f.comp (LinearMap.fst ℝ V W) - g.comp (LinearMap.snd ℝ V W)
  have h := all_tests (A.prodMap B) F (fun n => (x n, y n))
    (by intro n; exact Prod.ext (sx n) (sy n))
    (by
      intro n hn
      rw [Module.finrank_prod] at hn
      exact sub_eq_zero.mpr (initial n hn))
  intro n
  exact sub_eq_zero.mp (h n)

/-- The stationary pair identity and strict difference at the next turn. -/
theorem marked_gap {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    let y := 3*x*(x+1)/(2*(x+2))
    (2*y+x*y)/3 = (x+x^2)/2 ∧
    (1+2*x)*y^2/3-x^3 = x^2*(x-1)^2*(2*x+3)/(4*(x+2)^2) ∧
    0 < (1+2*x)*y^2/3-x^3 := by
  dsimp only
  have h₁ : 0 < x+2 := by linarith
  have h₂ : x-1 ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · have h : (1+2*x)*(3*x*(x+1)/(2*(x+2)))^2/3-x^3 =
        x^2*(x-1)^2*(2*x+3)/(4*(x+2)^2) := by field_simp; ring
    exact ⟨h, h.symm ▸ (by positivity : 0 < x^2*(x-1)^2*(2*x+3)/(4*(x+2)^2))⟩

end LandingPhases
#print axioms LandingPhases.silent_step
#print axioms LandingPhases.descending
#print axioms LandingPhases.stable
#print axioms LandingPhases.all_tests
#print axioms LandingPhases.compare_orbits
#print axioms LandingPhases.marked_gap

namespace LandingPhases

/-- The natural mixture has residual transform y/x. Choosing the direct
    landing instead shortens just the first turn. -/
theorem split_landing {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    let s := x+2/x-3
    let y := 3*x*(x+1)/(2*(x+2))
    (3/4 + (2*y+3)/(4*(s+5)))*x^2 = x*y ∧
    x^2 - x*y = x^2*(1-x)/(2*(x+2)) ∧ x*y < x^2 := by
  dsimp only
  have h₁ : 0 < x+2 := by linarith
  have h₂ : 0 < x^2+2*x+2 := by positivity
  have hs : x+2/x-3+5 = (x^2+2*x+2)/x := by field_simp; ring
  have h₃ : 0 < 1-x := by linarith
  have eq : x^2-x*(3*x*(x+1)/(2*(x+2))) = x^2*(1-x)/(2*(x+2)) := by
    field_simp
    ring
  refine ⟨?_, eq, ?_⟩
  · rw [hs]
    field_simp
    ring
  · linarith [show 0 < x^2*(1-x)/(2*(x+2)) by positivity]

def marked (start period n : ℕ) := ∃ k : ℕ, n = start + k*period

/-- Both occurrence sets start at q. The second marked turn is just
    outside the common prefix for the split code. -/
theorem equal_prefix (q n : ℕ) (hq : 2 ≤ q) (hn : n < 2*q-1) :
    marked q q n ↔ marked q (q-1) n := by
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra h
      have hs := Nat.mul_le_mul_right q (show 1 ≤ k by omega)
      omega
    exact ⟨0, by simp [hk, hk0]⟩
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra h
      have hs := Nat.mul_le_mul_right (q-1) (show 1 ≤ k by omega)
      omega
    exact ⟨0, by simp [hk, hk0]⟩

theorem first_distinction (q : ℕ) (hq : 2 ≤ q) :
    marked q (q-1) (2*q-1) ∧ ¬ marked q q (2*q-1) := by
  constructor
  · exact ⟨1, by simp only [one_mul]; omega⟩
  · rintro ⟨k, hk⟩
    by_cases h : k = 0
    · simp only [h, zero_mul] at hk
      omega
    · have hs := Nat.mul_le_mul_right q (show 1 ≤ k by omega)
      omega

end LandingPhases
#print axioms LandingPhases.split_landing
#print axioms LandingPhases.equal_prefix
#print axioms LandingPhases.first_distinction
