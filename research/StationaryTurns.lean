import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Algebra and the finite identification steps of Stationary-Turns.tex.
   The spectral continuation and the Markov path arguments are proved
   on paper. The values on the other branch are hypotheses here. -/

noncomputable section
namespace StationaryTurns

/-- The first-jump quadratic and the reflected equation imply the
    factorization before introducing a scalar spectral variable. -/
theorem two_factors {R : Type*} [Ring R] (H U D B K L : R)
    (hu : H*K = U) (hd : L*H = D) (hb : H = B-D*K) :
    (1-L)*H*(1-K) = B-U-D := by
  rw [sub_mul, one_mul, hd, mul_sub, mul_one, sub_mul, hu, hb]
  abel

/-- Subtract the two first-jump equations without commuting either root. -/
theorem difference {R : Type*} [Ring R] (B D U K L : R)
    (hk : B*K = U + D*K*K) (hl : B*L = U + D*L*L) :
    (B-D*L)*(L-K) = D*(L-K)*K := by
  rw [sub_mul, mul_sub, mul_sub, hl, hk, mul_sub, sub_mul]
  abel

/-- The row update in (7) in a single block. -/
theorem reflected_row (a c d : ℝ) (hd : 0 < d) :
    1 + (Real.exp a*c-d)/d = Real.exp a*c/d := by
  field_simp
  ring

/-- Iterate (7) along a periodic orbit of residue classes. -/
theorem telescope (a : ℝ) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (w : ℕ → ℕ → ℝ) (start : ∀ i, w i 0 = 1)
    (step : ∀ i n, w i (n+1) = Real.exp a * c i / c (i+1) * w (i+1) n)
    (n i : ℕ) : w i n = Real.exp (n*a)*c i/c (i+n) := by
  induction n generalizing i with
  | zero => simp [start, (hc i).ne']
  | succ n ih =>
    rw [step, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add,
      show i+1+n = i+n.succ by omega]
    have hp := hc (i+1)
    have hq := hc (i+n.succ)
    field_simp

/-- On a finite permutation orbit, the mean of positive ratios is at least one. -/
theorem mean_ratios {p : ℕ} (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (e : Equiv.Perm (Fin p)) :
    (p : ℝ) ≤ ∑ i, c i / c (e i) := by
  have h (i : Fin p) : Real.log (c i) - Real.log (c (e i)) ≤ c i / c (e i) - 1 := by
    rw [← Real.log_div (hc i).ne' (hc (e i)).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hc i) (hc (e i)))
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp e (fun i => Real.log (c i))] at s
  simpa using s

/-- The value of each separately continued cumulative transform bounds
    the affinity from above, with no distinctness assumption on the c_i. -/
theorem cost_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (a : ℝ) (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (e : Equiv.Perm (Fin p)) (x : ℝ)
    (hx : x = Real.exp (n*a) * ((∑ i, c i / c (e i)) / p)) :
    a ≤ Real.log x / n := by
  have ep := Real.exp_pos ((n : ℝ)*a)
  have rt : 1 ≤ (∑ i, c i / c (e i)) / (p : ℝ) :=
    (one_le_div (by positivity : 0 < (p : ℝ))).mpr (mean_ratios c hc e)
  have ex : Real.exp (n*a) ≤ x := hx.symm ▸ le_mul_of_one_le_right ep.le rt
  apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
  rw [mul_comm]
  exact (Real.le_log_iff_exp_le (ep.trans_le ex)).mpr ex

/-- The full period gives equality in the bound. -/
theorem full_period {p : ℕ} (hp : 0 < p) (a : ℝ)
    (c : Fin p → ℝ) (hc : ∀ i, 0 < c i)
    (x : ℝ) (hx : x = Real.exp (p*a) * ((∑ i, c i / c i) / p)) :
    Real.log x / p = a := by
  have sum : (∑ i, c i / c i) = (p : ℝ) := by
    simp [div_self, fun i => (hc i).ne']
  have hp' : (0 : ℝ) < p := by positivity
  rw [hx, sum, div_self hp'.ne', mul_one, Real.log_exp]
  field_simp

/-- A specification of the observable continuation values in (8). -/
def StationaryData (h : ℕ → ℝ) (a : ℝ) (p : ℕ) : Prop :=
  ∃ c : Fin p → ℝ, (∀ i, 0 < c i) ∧ ∃ e : ℕ → Equiv.Perm (Fin p),
    (∀ i, e p i = i) ∧ ∀ n : ℕ,
      h n = Real.exp (n*a) * ((∑ i, c i / c (e n i)) / p)

/-- An unknown period below the observation bound suffices for Theorem 1. -/
theorem stationary_identifies {p q b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hu : p ≤ b) (hv : q ≤ b) (a d : ℝ) (h g : ℕ → ℝ)
    (hh : StationaryData h a p) (hg : StationaryData g d q)
    (he : ∀ n, 0 < n → n ≤ b → h n = g n) : a = d := by
  obtain ⟨c,hc,e,hp',H⟩ := hh
  obtain ⟨f,hf,r,hq',G⟩ := hg
  have ep := H p
  have eq := G q
  simp only [hp'] at ep
  simp only [hq'] at eq
  have ha := full_period hp a c hc (h p) ep
  have hd := full_period hq d f hf (g q) eq
  have h₁ := cost_bound hp hq a c hc (e q) (h q) (H q)
  have h₂ := cost_bound hq hp d f hf (r p) (g p) (G p)
  rw [he q hq hv, hd] at h₁
  rw [← he p hp hu, ha] at h₂
  exact le_antisymm h₁ h₂

/-- An additive form of the Fine--Wilf step. On a common prefix up to
    p+q-gcd(p,q), periods of the increments force equal mean increments.
    The proof uses the subtractive Euclidean algorithm. -/
theorem common_increments (x : ℕ → ℝ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (a b : ℝ)
    (h₁ : ∀ i ≤ q - p.gcd q, x (i+p) = x i + a)
    (h₂ : ∀ i ≤ p - p.gcd q, x (i+q) = x i + b) :
    (q : ℝ)*a = (p : ℝ)*b := by
  rcases lt_trichotomy p q with h | h | h
  · have eg := Nat.gcd_sub_self_right h.le
    have aux := common_increments x p (q-p) hp (by omega) a (b-a)
      (by
        intro i hi
        rw [eg] at hi
        apply h₁
        omega)
      (by
        intro i hi
        rw [eg] at hi
        have hs := h₁ (i+(q-p)) (by
          have hd : p.gcd q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
          omega)
        rw [show i+(q-p)+p = i+q by omega, h₂ i hi] at hs
        linarith)
    rw [Nat.cast_sub h.le] at aux
    linarith
  · subst q
    have hs := h₁ 0 (Nat.zero_le _)
    rw [h₂ 0 (Nat.zero_le _)] at hs
    rw [show a = b by linarith]
  · have eg := Nat.gcd_sub_self_left h.le
    have aux := common_increments x (p-q) q (by omega) hq (a-b) b
      (by
        intro i hi
        rw [eg] at hi
        have hs := h₂ (i+(p-q)) (by
          have hd : p.gcd q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
          omega)
        rw [show i+(p-q)+q = i+p by omega, h₁ i hi] at hs
        linarith)
      (by
        intro i hi
        rw [eg] at hi
        apply h₂
        omega)
    rw [Nat.cast_sub h.le] at aux
    linarith
termination_by p+q
decreasing_by all_goals omega

/-- A sequence with the period multiplier obtained in (8) or (9).
    For (9) take n=0 to mean G_1. -/
def Growth (h : ℕ → ℝ) (a : ℝ) (p : ℕ) : Prop :=
  (∀ n, 0 < h n) ∧ ∀ n, h (n+p) = Real.exp (p*a) * h n

theorem growth_identifies {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℝ) (h g : ℕ → ℝ) (hh : Growth h a p) (hg : Growth g b q)
    (he : ∀ n ≤ p+q-p.gcd q, h n = g n) : a = b := by
  have h₁ : ∀ i ≤ q-p.gcd q, Real.log (h (i+p)) = Real.log (h i) + p*a := by
    intro i _
    rw [hh.2 i, Real.log_mul (Real.exp_pos _).ne' (hh.1 i).ne', Real.log_exp, add_comm]
  have h₂ : ∀ i ≤ p-p.gcd q, Real.log (h (i+q)) = Real.log (h i) + q*b := by
    intro i hi
    have hd : p.gcd q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
    rw [he (i+q) (by omega), he i (by omega), hg.2 i,
      Real.log_mul (Real.exp_pos _).ne' (hg.1 i).ne', Real.log_exp, add_comm]
  have hm := common_increments (fun n => Real.log (h n)) p q hp hq _ _ h₁ h₂
  apply mul_left_cancel₀ (by positivity : (p : ℝ)*q ≠ 0)
  linarith

/-- With d common silent turns, two remaining periods either exhaust
    both budgets or use one extra observation for the initial difference. -/
theorem enough (p q u v d : ℕ) (hp : p+d ≤ u) (hq : q+d ≤ v) :
    d + (p+q-p.gcd q) + (if p+d = u ∧ q+d = v then 0 else 1) ≤
    (p+q-p.gcd q) + min (u-p) (v-q) + (if u-p = v-q then 0 else 1) := by
  split_ifs <;> omega

/-- A common pendant prefix and at most one split attain each term. -/
theorem allocate (p q u v : ℕ) (hp : p ≤ u) (hq : q ≤ v) :
    let d := min (u-p) (v-q)
    p+d+(if v-q < u-p then 1 else 0) ≤ u ∧
    q+d+(if u-p < v-q then 1 else 0) ≤ v ∧
    (if v-q < u-p then 1 else 0) + (if u-p < v-q then 1 else 0) =
      (if u-p = v-q then 0 else 1) := by
  dsimp only
  split_ifs <;> omega

/-- The same interval identity yields both parity cases of Theorem 3. -/
theorem single_replacement (m x y : ℝ)
    (hy : (2*m*x + 2*m + 2)*y = (2*m+1)*x*(x+1)) :
    (2*m)*(x*y-y) = (2*m+1)*(x+x^2-2*y) ∧
    (2*m+2)*(y-x*y) = (2*m+1)*(x+x^2-2*x*y) := by
  constructor <;> linarith

/-- The term with two exceptional segments survives after removing
    all contributions involving at most one replacement. -/
theorem double_replacement (x y : ℝ) (hx : 0 < x)
    (hl : x^2 < y) (hr : y < x) :
    (x-y)*(x^2-y) < 0 ∧ 0 < (x-x*y)*(x^2-x*y) := by
  have h₁ : x < 1 := by
    apply (mul_lt_mul_iff_right₀ hx).mp
    nlinarith
  refine ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), ?_⟩
  have h₂ : x*y < x*1 := mul_lt_mul_of_pos_left (hr.trans h₁) hx
  have h₃ : x*y < x*x := mul_lt_mul_of_pos_left hr hx
  exact mul_pos (by linarith) (by linarith)

end StationaryTurns

#print axioms StationaryTurns.two_factors
#print axioms StationaryTurns.difference
#print axioms StationaryTurns.reflected_row
#print axioms StationaryTurns.telescope
#print axioms StationaryTurns.mean_ratios
#print axioms StationaryTurns.cost_bound
#print axioms StationaryTurns.full_period
#print axioms StationaryTurns.stationary_identifies
#print axioms StationaryTurns.common_increments
#print axioms StationaryTurns.growth_identifies
#print axioms StationaryTurns.enough
#print axioms StationaryTurns.allocate
#print axioms StationaryTurns.single_replacement
#print axioms StationaryTurns.double_replacement
