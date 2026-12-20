import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Selected finite lemmas from Generic-Windows.tex.
   The matrix ranks, analytic continuation and path arguments are on paper. -/

noncomputable section
namespace GenericWindows

theorem no_hidden_gap (p m r k : ℕ)
    (hp : p ≤ 2*m+1)
    (left : r ≤ k) (right : k < m ∨ m+r ≤ k) :
    (r ≤ k ∧ k ≤ m) ∨ p+r ≤ k+m+1 := by omega

theorem two_blocks_disjoint (p m r : ℕ) (hp : m+r < p) (hr : r ≤ m)
    (i j : ℕ) (hi : i < r) (hj : j < r) : i < m+j ∧ m+j < p := by omega

/-- Equality of a lag and the variance pins down the shifted word. -/
theorem lag_is_period {p : ℕ} (h : Fin p → ℝ) (e : Equiv.Perm (Fin p))
    (he : ∑ i, h i * h (e i) = ∑ i, h i ^ 2) : ∀ i, h (e i) = h i := by
  have z : ∑ i, (h (e i)-h i)^2 = 0 := by
    simp_rw [show ∀ i, (h (e i)-h i)^2 = h (e i)^2+h i^2-2*(h i*h (e i))
      from fun i => by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      he, Equiv.sum_comp e (fun i => h i ^ 2)]
    ring
  intro i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (h (e i) - h i))).mp z i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

theorem variance_cycle (x y z : ℝ) (h : x ≤ y) (k : y ≤ z) (l : z ≤ x) :
    x = y ∧ x = z := by constructor <;> linarith

/-- The end of the block argument in section 2. -/
theorem opposite_block {p : ℕ} (B : Fin p → ℝ) (e : Equiv.Perm (Fin p))
    (ho : ∑ i, B i * (B i + B (e i)) = 0) : ∀ i, B (e i) = -B i := by
  have z : ∑ i, (B (e i)+B i)^2 = 0 := by
    simp_rw [show ∀ i, (B (e i)+B i)^2 = B (e i)^2-B i^2+2*(B i*(B i+B (e i)))
      from fun i => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ho, Equiv.sum_comp e (fun i => B i ^ 2)]
    ring
  intro i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (B (e i)+B i))).mp z i (Finset.mem_univ _)
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hh)

/-- A zero endpoint pairing kills the remaining variance. -/
theorem recover_block {p : ℕ} (B h : Fin p → ℝ) (e : Equiv.Perm (Fin p))
    (r : ℝ) (ho : ∑ i, B i * (B i + B (e i)) = 0)
    (hm : ∑ i, B i*h (e i) = 0)
    (hv : ∑ i, B i^2 = r * ∑ i, B i*h i) : ∀ i, B i = 0 := by
  have hb := opposite_block B e ho
  have hz := Equiv.sum_comp e (fun i => B i*h i)
  simp only [hb, neg_mul, Finset.sum_neg_distrib, hm, neg_zero] at hz
  rw [← hz, mul_zero] at hv
  intro i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (B i))).mp hv i (Finset.mem_univ _))

theorem block_telescope (left right a b : ℝ) (h : right-left = b-a)
    (hl : left = 0) (hr : right = 0) : a = b := by linarith

/-- A nontrivial proper divisor of a possible period lies below half the bound. -/
theorem proper_period (q p r : ℕ) (hp : p ≤ q) (hr : r < p) (hd : r ∣ p) :
    r ≤ q/2 := by
  obtain ⟨d, rfl⟩ := hd
  have h : 2 ≤ d := by
    by_contra h
    have hh : d = 0 ∨ d = 1 := by omega
    rcases hh with rfl | rfl <;> simp at hr
  have hi := Nat.mul_le_mul_left r h
  omega

/-- The two central lags are present, including at an even period. -/
theorem middle_lags (m r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 2*m) :
    1 ≤ r/2 ∧ r/2 ≤ m ∧ 1 ≤ (r+1)/2 ∧ (r+1)/2 ≤ m ∧
      r/2 + (r+1)/2 = r := by omega

theorem nilpotent_ranks (u k l : ℕ) (h : k ≤ l) (hh : l ≤ k+1) :
    (u+1-k)+(u+1-l) = 2*u+2-(k+l) := by omega

/-- The cycle rank cannot be absorbed by the two nilpotent errors in (7). -/
theorem period_rank_gap (q p r u : ℕ) (hq : q < 2*p) (hr : p < r)
    (hu : u+r ≤ q) :
    (u+1-r/2)+(u+1-(r+1)/2) < p-p.gcd r := by
  have a := Nat.gcd_dvd_left p r
  have b := Nat.gcd_dvd_right p r
  have c := Nat.le_of_dvd (show 0 < r-p by omega) (Nat.dvd_sub b a)
  omega

theorem odd_rank (p r : ℕ) (hp : 3 ≤ p) (h : p < r) (hr : r < 2*p) :
    2 ≤ p-p.gcd r := by
  have a := Nat.gcd_dvd_left p r
  have b := Nat.gcd_dvd_right p r
  have h₁ := Nat.le_of_dvd (show 0 < r-p by omega) (Nat.dvd_sub b a)
  have h₂ := Nat.le_of_dvd (show 0 < p-(r-p) by omega)
    (Nat.dvd_sub a (Nat.dvd_sub b a))
  omega

/-- In the odd Fourier calculation, w is z^(-m) with w^2=z. -/
theorem fourier_exception {K : Type*} [Field K] (x w z : K)
    (hs : w^2 = z) (hw : w ≠ 1) (he : w*(x-1) = z*x-1) :
    x^2*z = 1 := by
  subst z
  have h : (1-w)*(x*w+1) = 0 := by
    calc
      (1-w)*(x*w+1) = w*(x-1) - (w^2*x-1) := by ring
      _ = 0 := sub_eq_zero.mpr he
  have ha := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hw))
  rw [← mul_pow, show x*w = -1 from eq_neg_of_add_eq_zero_left ha]
  ring

theorem no_fourier_exception {K : Type*} [Field K] (x z : K) (p : ℕ)
    (hx : x^p = 1) (hz : z^p ≠ 1) : x^2*z ≠ 1 := by
  intro h
  have ht := congrArg (fun y => y^p) h
  rw [mul_pow, pow_right_comm x, hx, one_pow, one_mul, one_pow] at ht
  exact hz ht

theorem determinant_ratio (left right weight : ℝ) (h : left*right ≠ 0) :
    left*weight*right / (left*right) = weight := by
  apply (div_eq_iff h).mpr
  ring

/-- The three-turn exception has at most one excess phase. -/
theorem short_same_period (p q : ℕ) (hl : 4 ≤ q) (hp : q/2+1 < p) (hu : p ≤ q)
    (hq : q/2+1 < 4) : (p = 4 ∧ q ≤ 5) ∨ (p = 5 ∧ q = 5) := by omega

/-- Entry form of preservation by I + a b^T with determinant one.
    Here v=Ja and c=a^T Ja. No invertible J permits a nonzero a. -/
theorem rank_one_isometry {p : ℕ} (a b v : Fin p → ℝ) (c : ℝ)
    (k : Fin p) (hk : b k ≠ 0) (hd : ∑ i, a i*b i = 0)
    (hc : c = ∑ i, a i*v i)
    (hj : ∀ i j, v i*b j + b i*v j + c*b i*b j = 0) : ∀ i, v i = 0 := by
  have h0 : 2*v k+c*b k = 0 := by
    apply mul_right_cancel₀ hk
    linarith only [hj k k]
  have hv (i : Fin p) : 2*v i+c*b i = 0 := by
    apply mul_right_cancel₀ hk
    linarith only [hj i k, congrArg (fun t => b i*t) h0]
  have he : ∑ i, (2*(a i*v i)+c*(a i*b i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    linarith only [congrArg (fun t => a i*t) (hv i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd, ← hc] at he
  have hh : c = 0 := by linarith
  intro i
  rw [hh] at hv
  linarith only [hv i]

theorem fixed_holding (s w : ℝ) (h : 0 < w) (hs : 0 ≤ s) :
    0 < w/(s+w) ∧ w/(s+w) ≤ 1 := by
  have hsw : 0 < s+w := by positivity
  exact ⟨div_pos h hsw, (div_le_one hsw).mpr (by linarith)⟩

theorem separated_start (w : ℝ) (h : 0 < w) : w/(w+w) = 1/2 := by
  field_simp
  ring

theorem norm_degree (n q : ℕ) : 2*(n*q)+n*(q+1) = n*(3*q+1) := by ring

theorem exceptional_degree (n q c p : ℕ) (hc : c ≤ q) (hp : p ≤ q) :
    (c+p)*(n*(3*q+1)) ≤ 2*n*q*(3*q+1) := by
  calc
    _ ≤ (2*q)*(n*(3*q+1)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- A string of strictly increasing dimensions inside ker X. -/
theorem displacement_rank (l d : ℕ) (g : ℕ → ℕ) (hle : g l ≤ d)
    (hg : ∀ i < l, g i < g (i+1)) : g 0 + l ≤ d := by
  have h : ∀ i ≤ l, g 0+i ≤ g i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        intro hi
        have h₁ := ih (by omega)
        have h₂ := hg i (by omega)
        omega
  exact le_trans (h l le_rfl) hle

/-- Common shift eigenvalues and the unused dimensions. -/
theorem eigenvalue_loss (p r d : ℕ) (h : p < r) (hr : r < 2*p)
    (hd : r = p+d) : d ≤ p-p.gcd r ∧ p-d ≤ p-p.gcd r := by
  have a := Nat.gcd_dvd_left p r
  have b := Nat.gcd_dvd_right p r
  have h₁ := Nat.le_of_dvd (show 0 < r-p by omega) (Nat.dvd_sub b a)
  have h₂ := Nat.le_of_dvd (show 0 < p-(r-p) by omega)
    (Nat.dvd_sub a (Nat.dvd_sub b a))
  omega

theorem excess_one (q p r t : ℕ) (hq : p < r) (hr : r ≤ q)
    (ht : t = q-p+1) (hu : t ≤ q/2) (hd : t ≤ r-p+2) :
    q-r ≤ 1 ∧ t-(q-r) = r-p+1 ∧
    (q-r = 1 → 3 ≤ p-p.gcd r) := by
  have h := eigenvalue_loss p r (r-p) hq (by omega) (by omega)
  omega

theorem gram_stable (p b e l d t D : ℤ)
    (ht : 2 ≤ t) (hg : d ≤ p-l) (hl : p-b-e ≤ l)
    (hr : t*e+l ≤ p+d) (hb : b ≤ D-d) (hd : t-2 ≤ d) :
    2*t^2-6*t+4 ≤ t*D := by
  have he : d-b ≤ e := by linarith
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ t-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ t by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t-2 by linarith)
  linarith

theorem gram_growing (p b e l d t D : ℤ)
    (ht : 2 ≤ t) (hu : l+1 ≤ p) (hl : p-b-e+t-1 ≤ l)
    (hr : t*e+l ≤ p+d) (hb : b ≤ D-d) (hd : t-2 ≤ d) :
    2*t^2-3*t+1 ≤ t*D := by
  have he : t-b ≤ e := by linarith
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ t-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ t by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ t-1 by linarith)
  linarith

theorem gram_impossible (t D : ℤ) (ht : 2 ≤ t) (hl : D+6 ≤ 2*t) :
    t*D < 2*t^2-6*t+4 ∧ t*D < 2*t^2-3*t+1 := by
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ t by linarith)
  constructor <;> linarith

/-- Symmetry of λ c eᵀ − z dᵀ and two rows dual to c,d,e
    force the first coefficient to vanish. -/
theorem symmetric_obstruction {p : ℕ} (c d e z u v : Fin p → ℝ) (a : ℝ)
    (h : ∀ i j, a*c i*e j-z i*d j = a*c j*e i-z j*d i)
    (uc : ∑ i, u i*c i = 1) (ud : ∑ i, u i*d i = 0) (ue : ∑ i, u i*e i = 0)
    (vd : ∑ i, v i*d i = 0) (ve : ∑ i, v i*e i = 1) :
    a = 0 := by
  have h₁ (j : Fin p) : a*e j*(∑ i, u i*c i) - d j*(∑ i, u i*z i) =
      a*c j*(∑ i, u i*e i) - z j*(∑ i, u i*d i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linarith only [congrArg (fun x => u i*x) (h i j)]
  simp only [uc, ue, ud, mul_one, mul_zero, sub_zero] at h₁
  have h₂ : a*(∑ j, v j*e j) - (∑ i, u i*z i)*(∑ j, v j*d j) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro j _
    linarith only [congrArg (fun x => v j*x) (h₁ j)]
  simpa only [vd, ve, mul_one, mul_zero, sub_zero] using h₂

/-- Entry form of the rank-one isometry for any invertible J,
    with v = J a and w = Jᵀ a. The vanishing scalar is bᵀ J a. -/
theorem rank_one_general {p : ℕ} (b v w : Fin p → ℝ) (c : ℝ)
    (k : Fin p) (hk : b k ≠ 0) (hz : ∑ i, b i*v i = 0)
    (hj : ∀ i j, v i*b j + b i*w j + c*b i*b j = 0) :
    ∀ i, v i = 0 := by
  let a := w k + c*b k
  have h (i : Fin p) : b k*v i + b i*a = 0 := by
    dsimp [a]
    linarith only [hj i k]
  have ha : b k * (∑ i, b i*v i) + a * (∑ i, b i^2) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linarith only [congrArg (fun x => b i*x) (h i)]
  rw [hz, mul_zero, zero_add] at ha
  have hn : ∑ i, b i^2 ≠ 0 := by
    intro he
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (b i))).mp he k (Finset.mem_univ _)
    exact hk (sq_eq_zero_iff.mp h₀)
  have h₀ := (mul_eq_zero.mp ha).resolve_right hn
  intro i
  have hi := h i
  rw [h₀, mul_zero, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hk

end GenericWindows

#print axioms GenericWindows.no_hidden_gap
#print axioms GenericWindows.two_blocks_disjoint
#print axioms GenericWindows.lag_is_period
#print axioms GenericWindows.variance_cycle
#print axioms GenericWindows.opposite_block
#print axioms GenericWindows.recover_block
#print axioms GenericWindows.block_telescope
#print axioms GenericWindows.proper_period
#print axioms GenericWindows.middle_lags
#print axioms GenericWindows.nilpotent_ranks
#print axioms GenericWindows.period_rank_gap
#print axioms GenericWindows.odd_rank
#print axioms GenericWindows.fourier_exception
#print axioms GenericWindows.no_fourier_exception
#print axioms GenericWindows.determinant_ratio
#print axioms GenericWindows.short_same_period
#print axioms GenericWindows.rank_one_isometry
#print axioms GenericWindows.fixed_holding
#print axioms GenericWindows.separated_start
#print axioms GenericWindows.norm_degree
#print axioms GenericWindows.exceptional_degree
#print axioms GenericWindows.displacement_rank
#print axioms GenericWindows.eigenvalue_loss
#print axioms GenericWindows.excess_one
#print axioms GenericWindows.gram_stable
#print axioms GenericWindows.gram_growing
#print axioms GenericWindows.gram_impossible
#print axioms GenericWindows.symmetric_obstruction
#print axioms GenericWindows.rank_one_general
