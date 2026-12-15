module

public import ForwardDissipation.Tail

/-!
# Upper confidence limits and the deterministic three-count inequalities

The hypothesis of the first theorem is at the level of the observed data law.
Section 17 obtains it from Theorem 3 for a fixed sample size. No independent
sampling assumption is needed for the implication itself.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Sampling
open Filter Topology MeasureTheory Real
open scoped ENNReal

/-- Setwise approximation by arbitrarily expensive models, with any fixed
side information incorporated in the common parameter space Θ. -/
def HighCostApprox {Θ Ω : Type*} [MeasurableSpace Ω] (law : Θ → Measure Ω)
    (A : Θ → ℝ) (θ : Θ) : Prop :=
  ∀ k : ℕ, ∃ seq : ℕ → Θ, (∀ n, (k:ℝ) ≤ A (seq n)) ∧
    ∀ E : Set Ω, MeasurableSet E →
      Tendsto (fun n => law (seq n) E) atTop (𝓝 (law θ E))

/-- Uniform coverage and the approximation property force the upper
limit to be infinite with probability at least the coverage level. -/
theorem upper_infinite {Θ Ω : Type*} [MeasurableSpace Ω] {law : Θ → Measure Ω}
    {A : Θ → ℝ} {θ : Θ} [IsProbabilityMeasure (law θ)]
    (approach : HighCostApprox law A θ) {U : Ω → ℝ≥0∞} (hU : Measurable U)
    {δ : ℝ≥0∞} (cover : ∀ v : Θ, 1 - δ ≤ law v {ω | ENNReal.ofReal (A v) ≤ U ω}) :
    1 - δ ≤ law θ {ω | U ω = ∞} := by
  let E := fun k : ℕ => {ω | (k : ℝ≥0∞) ≤ U ω}
  have hm : ∀ k, MeasurableSet (E k) := fun _ => measurableSet_le measurable_const hU
  have hu : ∀ k, 1 - δ ≤ law θ (E k) := by
    intro k
    obtain ⟨seq,hk,hl⟩ := approach k
    apply ge_of_tendsto (hl (E k) (hm k))
    apply Eventually.of_forall
    intro n
    apply (cover (seq n)).trans
    apply measure_mono
    intro ω hω
    have h := ENNReal.ofReal_le_ofReal (hk n)
    rw [ENNReal.ofReal_natCast] at h
    exact h.trans hω
  have ha : Antitone E := by
    intro a b h ω hω
    change (a : ℝ≥0∞) ≤ U ω
    exact le_trans (Nat.cast_le.mpr h) hω
  have he : {ω | U ω = ∞} = ⋂ k, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, E]
    constructor
    · intro h k; rw [h]; exact le_top
    · intro h
      by_contra hn
      obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hn
      exact (h k).not_gt hk
  rw [he]
  exact ge_of_tendsto (tendsto_measure_iInter_atTop
    (fun k => (hm k).nullMeasurableSet) ha ⟨0, measure_ne_top (law θ) _⟩)
    (Eventually.of_forall hu)

/-- Even Hankel block for the first three moments, §2. -/
theorem moments_det (B μ v z : ℝ) :
    (B*μ) * (B*z/6 - μ*v) - (B*v/2 - μ^2)^2 =
      B^2/12 * (2*μ*z-3*v^2) - μ^4 := by ring

/-- The exact-time score in §19 is bounded before taking expectations. -/
theorem bounded_score {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ exp (-t)*(1-t+3*t^2/2) ∧ exp (-t)*(1-t+3*t^2/2) ≤ 1 := by
  have hp : 0 ≤ 1-t+3*t^2/2 := by nlinarith [sq_nonneg (3*t-1)]
  refine ⟨mul_nonneg (exp_pos _).le hp, ?_⟩
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos t), mul_one]
  have he := sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hq : 0 ≤ 2-t+t^2/6 := by nlinarith [sq_nonneg (t-3)]
  linarith only [he, mul_nonneg ht hq]

/-- Determinant simplification for three count probabilities. -/
theorem counts_det {α d : ℝ} (ha : 0 < α) (hd : 0 < d) (B e : ℝ) :
    (α*(B+α))*((B+2*α)*(d-e)+d^2) - ((B+2*α)*d)^2 =
      d^2 * (α*(B+α)*(B+2*α)*((d-e)/d^2-1/α) - α^2) := by
  field_simp
  ring

theorem direct_test {α B T : ℝ} (ha : 0 < α) (hB : 0 < B) (ht : 0 < T) :
    α/((B+α)*(B+2*α)) < T ↔ Real.sqrt (α^2/4+α/T)-3*α/2 < B := by
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity),
      div_lt_iff₀ (by positivity)]
  rw [show (B+3*α/2)^2 = α^2/4 + (B+α)*(B+2*α) by ring,
      add_lt_add_iff_left, div_lt_iff₀ ht, mul_comm T]

def statistic (x u v α : ℝ) := 1/2 + x*(u-v)/u^2 - 1/α
def envelope (x w α : ℝ) := 1/2 + x/(3*(w-x)) - 1/α

/-- Exact loss for the joint statistic. Its zero characterizes the pilot rule. -/
theorem score_gap {x u v : ℝ} (hu : 0 < u) (hw : x < x-u+3*v) (α : ℝ) :
    envelope x (x-u+3*v) α - statistic x u v α =
      x*(2*u-3*v)^2/(3*u^2*((x-u+3*v)-x)) := by
  unfold envelope statistic
  rw [sub_sub_sub_cancel_right]
  have hp := sub_pos.mpr hw
  field_simp
  ring

theorem pilot_rule {x u v : ℝ} (hx : 0 < x) (hu : 0 < u) (hw : x < x-u+3*v) (α : ℝ) :
    statistic x u v α ≤ envelope x (x-u+3*v) α ∧
    (statistic x u v α = envelope x (x-u+3*v) α ↔ 3*v = 2*u) := by
  have hp := sub_pos.mpr hw
  constructor
  · apply sub_nonneg.mp
    rw [score_gap hu hw]
    positivity
  · rw [eq_comm, ← sub_eq_zero, score_gap hu hw,
        div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
        or_iff_right hx.ne', sq_eq_zero_iff, sub_eq_zero, eq_comm]

end ForwardDissipation.Sampling
