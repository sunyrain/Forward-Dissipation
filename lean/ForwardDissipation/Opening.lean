module

public import ForwardDissipation.Eight
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# What the first four moments of the reference motor imply (§§2–4)

Compute the moments by certifying the Taylor remainder of the exact analytic
transform. Use them to pin down the cost in the cubic (bare ring) class and
the lower endpoint of the three-site variance test.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Opening
open Eight Filter Topology Real

def cubic (c₀ c₁ c₂ c₃ t : ℝ) := c₀ + c₁*t + c₂*t^2 + c₃*t^3
def spec (t : ℝ) := cubic 730 (-273) 30 (-1) t

theorem bare_equation {t : ℝ} (ht : t < 4) :
    bare t ^ 2 - spec t * bare t + 729 = 0 := by
  have h := (roots ht).1
  rw [show spec t = (a t)^3 - 27*a t by unfold spec cubic a; ring]
  unfold bare
  linear_combination (x t ^ 4 + a t*x t ^ 3 + (a t ^ 2-9)*x t ^ 2 +
    9*a t*x t + 81) * h

def approx₄ (t : ℝ) :=
  1 + 3/8*t + 51/512*t^2 + 383/16384*t^3 + 10935/2097152*t^4

def rest (t : ℝ) :=
  119574225/4398046511104*t^3 + 93767625/17179869184*t^2 -
  70579593/536870912*t + 6965595/8388608

/-- A local identity with a nonvanishing multiplier at zero. -/
theorem taylor {i : ℕ} (hi : i ≤ 4) :
    iteratedDeriv i bare 0 = iteratedDeriv i approx₄ 0 := by
  have hb : AnalyticAt ℝ bare 0 := ana_x.fun_pow 3
  have hp : AnalyticAt ℝ approx₄ 0 := by unfold approx₄; fun_prop
  let k := fun t => approx₄ t + bare t - spec t
  have hk : AnalyticAt ℝ k 0 := by unfold k spec cubic; fun_prop
  have hk0 : k 0 ≠ 0 := by norm_num [k, approx₄, bare, x_zero, spec, cubic]
  have hr : AnalyticAt ℝ rest 0 := by unfold rest; fun_prop
  have horder : analyticOrderAt (fun t => approx₄ t - bare t) 0 = ↑(5 : ℕ) := by
    apply (hp.fun_sub hb).analyticOrderAt_eq_natCast.mpr
    refine ⟨fun t => rest t / k t, hr.fun_div hk hk0,
      div_ne_zero (by norm_num [rest]) hk0, ?_⟩
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 4), hk.continuousAt.eventually_ne hk0]
      with t ht hn
    rw [sub_zero, smul_eq_mul, ← mul_div_assoc]
    apply (eq_div_iff hn).mpr
    have h : approx₄ t ^ 2 - spec t * approx₄ t + 729 = t ^ 5 * rest t := by
      unfold approx₄ spec cubic rest
      ring
    unfold k
    linear_combination h - bare_equation ht
  have he := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hp.fun_sub hb)).mp horder |>.1 i (by omega)
  rw [iteratedDeriv_fun_sub hp.contDiffAt hb.contDiffAt] at he
  exact (sub_eq_zero.mp he).symm

private theorem lin (b : ℝ) (n : ℕ) :
    iteratedDeriv n (HMul.hMul b) (0 : ℝ) = b * (if n = 1 then 1 else 0) := by
  change iteratedDeriv n (fun t => b * id t) (0 : ℝ) = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_id]
  split_ifs <;> first | rfl | omega

theorem first_four :
    iteratedDeriv 1 bare 0 = 3/8 ∧ iteratedDeriv 2 bare 0 = 51/256 ∧
    iteratedDeriv 3 bare 0 = 1149/8192 ∧ iteratedDeriv 4 bare 0 = 32805/262144 := by
  rw [taylor (by decide : 1 ≤ 4), taylor (by decide : 2 ≤ 4),
      taylor (by decide : 3 ≤ 4), taylor (by decide : 4 ≤ 4)]
  unfold approx₄
  repeat' rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  norm_num [lin, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_id_zero, iteratedDeriv_const,
    Nat.factorial]

def mean (f : ℝ → ℝ) := iteratedDeriv 1 f 0
def variance (f : ℝ → ℝ) := iteratedDeriv 2 f 0 - mean f ^ 2
def third (f : ℝ → ℝ) :=
  iteratedDeriv 3 f 0 - 3 * mean f * iteratedDeriv 2 f 0 + 2 * mean f ^ 3

theorem cumulants :
    mean bare = 3/8 ∧ variance bare = 15/256 ∧ third bare = 177/8192 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := first_four
  norm_num [mean, variance, third, h₁, h₂, h₃]

theorem endpoints :
    2 * mean bare ^ 2 / variance bare = 24/5 ∧
    12 * mean bare ^ 4 / (2 * mean bare * third bare - 3 * variance bare ^ 2) = 1728/43 := by
  obtain ⟨h₁,h₂,h₃⟩ := cumulants
  rw [h₁,h₂,h₃]
  norm_num

theorem variance_test {B : ℝ} (hB : 0 < B) :
    1 / tanh (B/6) ≤ 3 * variance bare / mean bare^2 ↔ 6*log 3 ≤ B := by
  obtain ⟨h₁,h₂,_⟩ := cumulants
  rw [h₁,h₂]
  have ht : 0 < tanh (B/6) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  have hl : (4:ℝ)/5 ∈ Set.Ioo (-1) 1 := by constructor <;> norm_num
  have hf : artanh (4/5) = log 3 := by
    rw [artanh_eq_half_log (by constructor <;> norm_num)]
    rw [show (1+(4:ℝ)/5)/(1-4/5) = 3^2 by norm_num, log_pow]
    norm_num
    ring
  have eq := artanh_le_artanh_iff hl
    (show tanh (B/6) ∈ Set.Ioo (-1) 1 from ⟨neg_one_lt_tanh _, tanh_lt_one _⟩)
  rw [hf, artanh_tanh] at eq
  rw [div_le_iff₀ ht]
  exact Iff.trans (show _ ↔ (4:ℝ)/5 ≤ tanh (B/6) by constructor <;> intro h <;> linarith)
    (eq.symm.trans (by constructor <;> intro h <;> linarith))

private theorem kill_cubic (a b c d : ℝ) : iteratedDeriv 4 (cubic a b c d) 0 = 0 := by
  unfold cubic
  repeat' rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  norm_num [lin, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_id_zero, iteratedDeriv_const]

/-- No competing cubic spectral law with the first four moments has another cost.
The identity at zero is included in the matched derivatives. -/
theorem cubic_unique {g : ℝ → ℝ} {B c₀ c₁ c₂ c₃ : ℝ}
    (hg : AnalyticAt ℝ g 0)
    (law : ∀ᶠ t in 𝓝 (0:ℝ), exp (-B) * g t ^ 2 - cubic c₀ c₁ c₂ c₃ t * g t + 1 = 0)
    (same : ∀ i : ℕ, i ≤ 4 → iteratedDeriv i g 0 = iteratedDeriv i bare 0) :
    B = 6 * log 3 := by
  let p := cubic (730/729) (-273/729) (30/729) (-1/729)
  let q := cubic c₀ c₁ c₂ c₃
  let r : ℝ := 1/729
  let b := exp (-B)
  have hb : AnalyticAt ℝ bare 0 := ana_x.fun_pow 3
  have hp : AnalyticAt ℝ p 0 := by unfold p cubic; fun_prop
  have hq : AnalyticAt ℝ q 0 := by unfold q cubic; fun_prop
  let k := fun t => (p t - r*bare t)*(q t - b*(bare t+g t))
  have hk : AnalyticAt ℝ k 0 := by unfold k; fun_prop
  let v := fun t => q t - p t + (r-b)*bare t
  have hv : AnalyticAt ℝ v 0 := by unfold v; fun_prop
  have he : v =ᶠ[𝓝 0] fun t => (bare t - g t)*k t := by
    filter_upwards [law, gt_mem_nhds (by norm_num : (0:ℝ) < 4)] with t ht ht'
    have ha : r*bare t^2 - p t*bare t + 1 = 0 := by
      rw [show p t = spec t / 729 by unfold p spec cubic; ring]
      unfold r
      linear_combination bare_equation ht' / 729
    change b*g t ^ 2 - q t*g t + 1 = 0 at ht
    unfold v k
    linear_combination (q t - b*bare t)*ha - (p t-r*bare t)*ht
  have H : ↑(5 : ℕ) ≤ analyticOrderAt v 0 := by
    rw [analyticOrderAt_congr he, analyticOrderAt_fun_mul (hb.fun_sub hg) hk]
    apply le_trans _ le_self_add
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hb.fun_sub hg)).mpr
    intro i hi
    rw [iteratedDeriv_fun_sub hb.contDiffAt hg.contDiffAt, same i (by omega), sub_self]
  have hd := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hv).mp H 4 (by decide)
  unfold v at hd
  rw [iteratedDeriv_fun_add (hq.fun_sub hp).contDiffAt ((analyticAt_const.fun_mul hb).contDiffAt),
      iteratedDeriv_fun_sub hq.contDiffAt hp.contDiffAt,
      iteratedDeriv_const_mul_field, first_four.2.2.2] at hd
  unfold p q at hd
  rw [kill_cubic, kill_cubic] at hd
  have hr : exp (-B) = 1/729 := by unfold r b at hd; linarith
  have hl := congrArg log hr
  rw [log_exp, one_div, log_inv, show (729:ℝ) = 3^6 by norm_num, log_pow] at hl
  norm_num at hl
  linarith

end ForwardDissipation.Opening
