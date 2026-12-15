module

public import ForwardDissipation.Eight
public import ForwardDissipation.Elimination

/-!
# From actual derivatives to the degree bound

A second proof works directly with analytic functions, so that constructing
a common Hermite interpolant is unnecessary. Multiplicity at zero includes
the free transform value. No assumptions are made at unobserved nodes.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Observations
open Polynomial Filter Topology Elimination

variable {p q d e : ℝ[X]} {ρ σ : ℝ} {f g : ℝ → ℝ}

private theorem eval_analytic (p : ℝ[X]) (a : ℝ) :
    AnalyticAt ℝ (fun t => p.eval t) a := by
  induction p using Polynomial.induction_on with
  | C z => simpa using (analyticAt_const (v := z) (x := a) (𝕜 := ℝ))
  | add p q hp hq => simp only [eval_add]; exact hp.fun_add hq
  | monomial k z _ => simp only [eval_mul, eval_C, eval_pow, eval_X]; fun_prop

theorem multiplicity {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    analyticOrderAt (fun t => p.eval t) a = ↑(rootMultiplicity a p) := by
  obtain ⟨u,hu,hne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  apply (eval_analytic p a).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun t => u.eval t, eval_analytic u a, ?_, ?_⟩
  · exact fun he => hne (dvd_iff_isRoot.mpr he)
  · exact Eventually.of_forall fun t => by
      simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using
        congrArg (eval t) hu

/-- The only model assumption at an observation point. -/
def LocalLaw (p d : ℝ[X]) (ρ : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  AnalyticAt ℝ f s ∧ ∀ᶠ t in 𝓝 s, ρ*d.eval t*f t^2 - p.eval t*f t + d.eval t = 0

/-- Equality of the prescribed initial derivatives, including the free value at zero. -/
def Match (nodes : Multiset ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∀ i < (0 ::ₘ nodes).count s, iteratedDeriv i f s = iteratedDeriv i g s

/-- The polynomial on the left is equal locally to (f-g) times an analytic factor. -/
private theorem factor_at (P D Q E r b u v : ℝ)
    (ha : r*D*u^2 - P*u + D = 0) (hb : b*E*v^2 - Q*v + E = 0) :
    let Z := Q*D - P*E
    let Y := (r-b)*E
    r*Z^2 + P*Z*Y + D^2*Y^2 =
    (u-v) * ((P-r*D*u)*(Q-b*E*(u+v))*(r*Z+P*Y-r*D*Y*u)) := by
  dsimp only
  have hl : Q*D-P*E + D*((r-b)*E)*u =
      (u-v)*((P-r*D*u)*(Q-b*E*(u+v))) := by
    linear_combination (Q-b*E*u)*ha - (P-r*D*u)*hb
  calc
    _ = (Q*D-P*E + D*((r-b)*E)*u) *
        (r*(Q*D-P*E)+P*((r-b)*E)-r*D*((r-b)*E)*u) := by
      linear_combination D*((r-b)*E)^2*ha
    _ = _ := by rw [hl]; ring

private theorem local_order {s : ℝ} {n : ℕ}
    (h₁ : LocalLaw p d ρ f s) (h₂ : LocalLaw q e σ g s)
    (h : ∀ i < n, iteratedDeriv i f s = iteratedDeriv i g s) :
    ↑n ≤ analyticOrderAt (fun t =>
      (eliminant p d ρ (cross p d q e) (shift e ρ σ)).eval t) s := by
  obtain ⟨hf,ef⟩ := h₁
  obtain ⟨hg,eg⟩ := h₂
  let z := cross p d q e
  let y := shift e ρ σ
  let k := fun t => (p.eval t - ρ*d.eval t*f t) *
    (q.eval t - σ*e.eval t*(f t + g t)) *
    (ρ*z.eval t + p.eval t*y.eval t - ρ*d.eval t*y.eval t*f t)
  have hk : AnalyticAt ℝ k s := by
    have hp := eval_analytic p s
    have hd := eval_analytic d s
    have hq := eval_analytic q s
    have he := eval_analytic e s
    have hz := eval_analytic z s
    have hy := eval_analytic y s
    unfold k
    fun_prop
  have heq : (fun t => (eliminant p d ρ z y).eval t) =ᶠ[𝓝 s]
      fun t => (f t - g t) * k t := by
    filter_upwards [ef, eg] with t ht ht'
    simp only [eliminant, k, z, y, cross, shift, eval_add, eval_sub, eval_mul, eval_pow, eval_C]
    exact factor_at _ _ _ _ _ _ _ _ ht ht'
  rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul (hf.fun_sub hg) hk]
  apply le_trans _ le_self_add
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub hg)).mpr
  intro i hi
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, h i hi, sub_self]

/-- Polynomial degree data and local identities supplied by the spectral reduction. -/
structure Model (nodes : Multiset ℝ) (f : ℝ → ℝ) (p d : ℝ[X]) (ρ : ℝ) (m r : ℕ) : Prop where
  numerator : p.natDegree ≤ m + r
  denominator : d.natDegree ≤ r
  nonzero : d ≠ 0
  law : ∀ s ∈ (0 ::ₘ nodes), LocalLaw p d ρ f s

variable {nodes : Multiset ℝ} {m r s : ℕ}

/-- Sharp bookkeeping of the free zero and all repeated observations. -/
theorem count (h₁ : Model nodes f p d ρ m r) (h₂ : Model nodes g q e σ m s)
    (h : Match nodes f g) (edge : HasSimpleEdge p d ρ) (hne : ρ ≠ σ) :
    nodes.card + 1 ≤ 2 * (m + r + s) := by
  let z := cross p d q e
  let y := shift e ρ σ
  let w := eliminant p d ρ z y
  have hy : y ≠ 0 := mul_ne_zero (C_ne_zero.mpr (sub_ne_zero.mpr hne)) h₂.nonzero
  have hw : w ≠ 0 := eliminant_ne_zero edge hy z
  have sub : 0 ::ₘ nodes ≤ w.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    rw [count_roots]
    by_cases ha : 0 < (0 ::ₘ nodes).count a
    · have hm := Multiset.count_pos.mp ha
      apply ENat.natCast_le_natCast.mp
      rw [← multiplicity hw]
      exact local_order (h₁.law a hm) (h₂.law a hm) (h a)
    · omega
  have hcard := Multiset.card_le_card sub
  rw [Multiset.card_cons] at hcard
  refine hcard.trans ((card_roots' w).trans ?_)
  exact eliminant_degree ρ h₁.numerator h₁.denominator
    (cross_degree h₁.numerator h₁.denominator h₂.numerator h₂.denominator)
    ((natDegree_C_mul_le _ _).trans h₂.denominator)

/-- The §14 lower bound for two analytic transforms at different affinities. -/
theorem side_states {A B : ℝ}
    (h₁ : Model nodes f p d (Real.exp (-A)) m r)
    (h₂ : Model nodes g q e (Real.exp (-B)) m s)
    (h : Match nodes f g) (edge : HasSimpleEdge p d (Real.exp (-A))) (hdiff : A ≠ B) :
    nodes.card / 2 + 1 - m - r ≤ s := by
  have hne : Real.exp (-A) ≠ Real.exp (-B) :=
    fun he => hdiff (neg_injective (Real.exp_injective he))
  have := count h₁ h₂ h edge hne
  omega

/-- A common upper bound on the degrees restores uniqueness of the cost. -/
theorem fixed_design {A B : ℝ}
    (h₁ : Model nodes f p d (Real.exp (-A)) m r)
    (h₂ : Model nodes g q e (Real.exp (-B)) m r)
    (h : Match nodes f g) (edge : HasSimpleEdge p d (Real.exp (-A)))
    (many : 2 * (m + 2*r) ≤ nodes.card) : A = B := by
  by_contra hn
  have := side_states h₁ h₂ h edge hn
  omega

end ForwardDissipation.Observations
