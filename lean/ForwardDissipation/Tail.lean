module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 21 at the level of the positive-measure representation

M is H'(0), T is (1-H(-L))/L, and L is the positive tail rate. The measure
is sigma in §14. The explicit converse here uses at most one leaf per site.
It does not invoke the convergence or quadrature theorems of the paper.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Tail
open MeasureTheory Filter Real

/-- The two scalar constraints on sigma. -/
def Represented (L M T : ℝ) : Prop :=
  ∃ σ : Measure ℝ, Integrable (fun _ : ℝ => (1 : ℝ)) σ ∧
    (∀ᵐ x ∂σ, 0 ≤ x ∧ L*x < 1) ∧
    (∫ _ : ℝ, (1:ℝ) ∂σ) = T ∧ (∫ x, 1 - L*x ∂σ) = M

/-- H(s) = 1 + s(a + b/(1+sx)). The case b=0 is a bare ring. -/
def OneLeaf (L M T : ℝ) : Prop :=
  ∃ a b x : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 < x ∧ L*x < 1 ∧
    a+b = M ∧ a+b/(1-L*x) = T

variable {L M T N μ B : ℝ}

theorem necessary (hL : 0 < L) (h : Represented L M T) : M ≤ T := by
  obtain ⟨σ, hi, hs, ht, hm⟩ := h
  rw [← ht, ← hm]
  apply integral_mono_of_nonneg _ hi
  · filter_upwards [hs] with x hx
    exact sub_le_self _ (mul_nonneg hL.le hx.1)
  · filter_upwards [hs] with x hx
    exact sub_nonneg.mpr hx.2.le

/-- Closed-form positive realization, including the endpoint. -/
theorem construct (hL : 0 < L) (hM : 0 < M) (h : M ≤ T) : OneLeaf L M T := by
  have hT := hM.trans_le h
  have hD : 0 < 2*T-M := by linarith
  let x := (2*T-M)/(2*T*L)
  have hX : 1-L*x = M/(2*T) := by unfold x; field_simp; ring
  refine ⟨M*T/(2*T-M), M*(T-M)/(2*T-M), x, by positivity,
    div_nonneg (mul_nonneg hM.le (sub_nonneg.mpr h)) hD.le, by unfold x; positivity, ?_, ?_, ?_⟩
  · have ht : 0 < M/(2*T) := by positivity
    linarith
  · rw [← add_div, div_eq_iff hD.ne']
    ring
  · rw [hX, div_div_eq_mul_div, div_mul_eq_mul_div, div_right_comm,
      ← add_div, div_eq_iff hD.ne']
    field_simp [hM.ne']
    ring

private theorem integrable_atom (f : ℝ → ℝ) (x a : ℝ) :
    Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem two_atoms (f : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    (∫ z, f z ∂(ENNReal.ofReal a • Measure.dirac 0 +
      ENNReal.ofReal b • Measure.dirac x)) = a * f 0 + b * f x := by
  rw [integral_add_measure (integrable_atom f 0 a) (integrable_atom f x b),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

theorem represents (h : OneLeaf L M T) : Represented L M T := by
  obtain ⟨a,b,x,ha,hb,hx,hl,hm,ht⟩ := h
  have hd : 0 < 1-L*x := sub_pos.mpr hl
  have hw := div_nonneg hb hd.le
  refine ⟨ENNReal.ofReal a • Measure.dirac 0 +
    ENNReal.ofReal (b/(1-L*x)) • Measure.dirac x,
    (integrable_atom _ 0 _).add_measure (integrable_atom _ x _), ?_, ?_, ?_⟩
  · apply ae_add_measure_iff.mpr
    constructor
    · apply Measure.ae_smul_measure
      simp
    · apply Measure.ae_smul_measure
      simpa using And.intro hx.le hl
  · simpa only [two_atoms _ ha.le hw x, mul_one] using ht
  · rw [two_atoms _ ha.le hw x]
    simpa [div_mul_cancel₀ _ hd.ne'] using hm

theorem representation_iff (hL : 0 < L) (hM : 0 < M) :
    Represented L M T ↔ M ≤ T :=
  ⟨necessary hL, fun h => represents (construct hL hM h)⟩

theorem one_leaf_iff (hL : 0 < L) (hM : 0 < M) :
    OneLeaf L M T ↔ M ≤ T :=
  ⟨fun h => necessary hL (represents h), construct hL hM⟩

/-- A leaf with outward rate b/(a*x), return rate 1/x and ring exit
rate 1/a realizes exactly this normalized diagonal. -/
theorem to_rates {a b x t : ℝ} (ha : 0 < a) (hx : 0 < x) (ht : 0 < 1 - t*x) :
    (1/a - t - (b/(a*x))*t/(1/x-t))/(1/a) = 1 - t*(a+b/(1-t*x)) := by
  have h : 1/x - t ≠ 0 := ne_of_gt (sub_pos.mpr ((lt_div_iff₀ hx).mpr (by linarith)))
  field_simp
  ring

theorem half_angle (z : ℝ) :
    1 - 1 / cosh (2*z) = tanh z * tanh (2*z) := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have hc := cosh_pos z
  have hc' := cosh_pos (2*z)
  field_simp
  rw [cosh_two_mul, sinh_two_mul]
  linear_combination cosh z * (cosh_sq_sub_sinh_sq z)

private theorem tanh_pos' {z : ℝ} (hz : 0 < z) : 0 < tanh z := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hz) (cosh_pos z)

def slope (N μ B : ℝ) := μ / N * tanh (B / (2*N))
def mass (N L B : ℝ) := (1 - 1 / cosh (B / (2*N))) / L

theorem bound_iff (hL : 0 < L) (hN : 0 < N) (hμ : 0 < μ) (hB : 0 < B) :
    slope N μ B ≤ mass N L B ↔ L*μ < N ∧ 4*N*artanh (L*μ/N) ≤ B := by
  have ht := tanh_pos' (show 0 < B / (2*N) by positivity)
  have hf : 1 - 1 / cosh (B / (2*N)) =
      tanh (B/(4*N)) * tanh (B/(2*N)) := by
    simpa only [show 2*(B/(4*N)) = B/(2*N) by ring] using half_angle (B/(4*N))
  have hc : slope N μ B ≤ mass N L B ↔ L*μ/N ≤ tanh (B/(4*N)) := by
    unfold slope mass
    rw [hf, le_div_iff₀' hL, ← mul_assoc, ← mul_div_assoc, mul_le_mul_iff_of_pos_right ht]
  rw [hc]
  have hl : -1 < L*μ/N := by
    have : 0 < L*μ/N := by positivity
    linarith
  have h₁ := tanh_lt_one (B/(4*N))
  have h₂ : tanh (B/(4*N)) ∈ Set.Ioo (-1) 1 := ⟨neg_one_lt_tanh _, h₁⟩
  have hn : 0 < 4*N := by positivity
  constructor
  · intro h
    have hu := h.trans_lt h₁
    have hi := (artanh_le_artanh_iff ⟨hl,hu⟩ h₂).mpr h
    rw [artanh_tanh, le_div_iff₀' hn] at hi
    exact ⟨by simpa using (div_lt_iff₀ hN).mp hu, hi⟩
  · rintro ⟨hu,h⟩
    have huv : L*μ/N < 1 := (div_lt_iff₀ hN).mpr (by simpa)
    rw [← artanh_le_artanh_iff ⟨hl,huv⟩ h₂, artanh_tanh, le_div_iff₀' hn]
    exact h

/-- The entire feasible half-line at the level of the two moment constraints.
The mass representation of a physical network is a separate spectral step. -/
theorem ceiling (hL : 0 < L) (hN : 0 < N) (hμ : 0 < μ) (hB : 0 < B) :
    Represented L (slope N μ B) (mass N L B) ↔
      L*μ < N ∧ 4*N*artanh (L*μ/N) ≤ B :=
  (representation_iff hL (mul_pos (div_pos hμ hN) (tanh_pos' (by positivity)))).trans
    (bound_iff hL hN hμ hB)

theorem three_sites (hB : 0 < B) :
    Represented 4 (slope 3 (3/8) B) (mass 3 4 B) ↔ 6*log 3 ≤ B := by
  rw [ceiling (by norm_num) (by norm_num) (by norm_num) hB,
      artanh_eq_half_log (by constructor <;> norm_num)]
  norm_num
  ring_nf

end ForwardDissipation.Tail
