import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Local supplement for Five-Conditional-Laws.tex.
   Proves implications used in the counting, propagation and four-letter
   arguments. The spectral representation, tagged reduction, input theorems
   and assembly into an identification theorem remain paper arguments. -/

namespace FiveConditionalLaws

section Visible

theorem defect_two {k t : ℕ} (hk : 2*t ≤ k) (hd : k ≤ t+2) (ht : 2 ≤ t) :
    k = 4 ∧ t = 2 := by omega

theorem same_lengths {p r g n : ℕ} (hp : p ≤ 2*n-1) (hr : r ≤ 2*n-1)
    (hg : n ≤ g) (hgp : g ∣ p) (hgr : g ∣ r) (pp : 0 < p) (pr : 0 < r) :
    p = r := by
  obtain ⟨a, ha⟩ := hgp
  obtain ⟨b, hb⟩ := hgr
  have ha' : a = 1 := by
    by_contra hn
    have ha0 : a ≠ 0 := by intro h; rw [h, mul_zero] at ha; omega
    have := Nat.mul_le_mul_left g (show 2 ≤ a by omega)
    omega
  have hb' : b = 1 := by
    by_contra hn
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hb; omega
    have := Nat.mul_le_mul_left g (show 2 ≤ b by omega)
    omega
  rw [ha, hb, ha', hb']

theorem few_repeated {p n distinct repeated : ℕ} (hp : p ≤ 2*n-1)
    (hd : n+1 ≤ distinct) (hr : distinct + repeated ≤ p) : repeated < n := by omega

/-- Period relations on the overlap determine the letter after a short gap. -/
theorem overlap_extension {α : Type} (w : ℕ → α) {m q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (h : q+d ≤ m)
    (pd : ∀ i, i+d < m → w i = w (i+d)) (pq : ∀ i, i+q < m → w i = w (i+q)) :
    w (m-q) = w (m-d) := by
  have u := pd (m-q-d) (by omega)
  have v := pq (m-q-d) (by omega)
  rw [show m-q-d+d = m-q by omega] at u
  rw [show m-q-d+q = m-d by omega] at v
  exact u.symm.trans v

theorem no_two_long_gaps {m d a b c e p : ℕ} (hp : p ≤ 2*m+1)
    (h : a+b+c+e ≤ p) (ha : m < a+d) (hb : m < b+d) (hc : d ≤ c) (he : d ≤ e) :
    False := by omega

/-- A nonzero sum discrepancy travels with fixed i+j. It would need n edges. -/
theorem no_path {α : Type} [Zero α] (F : ℕ → ℕ → α) {n k : ℕ} (hk : k < n)
    (first : ∀ j, j+1 < n → F 0 j = 0)
    (last : ∀ i j, i+1 = k → j+1 < n → F i (j+1) = 0)
    (flow : ∀ i j, i+1 < k → j+1 < n → F i (j+1) = F (i+1) j) :
    ∀ i j, i < k → j < n → F i j = 0 := by
  have left : ∀ i j, i < k → j < n → F i j ≠ 0 → i+j < k := by
    intro i j
    induction j generalizing i with
    | zero => intros; omega
    | succ j ih =>
      intro hi hj hn
      have hnext : i+1 < k := by
        by_contra h
        exact hn (last i j (by omega) (by omega))
      rw [flow i j hnext hj] at hn
      have := ih (i+1) hnext (by omega) hn
      omega
  have right : ∀ i j, i < k → j < n → F i j ≠ 0 → n ≤ i+j+1 := by
    intro i
    induction i with
    | zero =>
      intro j _ hj hn
      by_contra h
      exact hn (first j (by omega))
    | succ i ih =>
      intro j hi hj hn
      by_cases h : j+1 < n
      · rw [← flow i j hi h] at hn
        have := ih (j+1) (by omega) h hn
        omega
      · omega
  intro i j hi hj
  by_contra h
  have := left i j hi hj h
  have := right i j hi hj h
  omega

theorem one_departure {n p d k b : ℕ} (hd : d < n) (hp : p < 2*n)
    (hk : 2*d ≤ k) (hb : 1 ≤ b) (hg : k+b*(n-d) ≤ p) :
    b = 1 ∧ k+1 ≤ n+d := by
  have e : b = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right (n-d) (show 2 ≤ b by omega)
    omega
  rw [e, one_mul] at hg
  omega

theorem distinct_uncovered_phases {n d k i j : ℕ} (hk : k+1 ≤ n+d)
    (hi : n ≤ i+1) (hij : i < j) (hj : j < k) (phase : d ∣ j-i) : False := by
  have := Nat.le_of_dvd (show 0 < j-i by omega) phase
  omega

end Visible

section Roots

theorem middle_strict {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) :
    (x₃-x₂)*(x₄-x₂) < (x₃-x₁)*(x₄-x₁) :=
  mul_lt_mul_of_pos_right (sub_lt_sub_left h₁ x₃) (sub_pos.mpr (h₂.trans h₃))
  |>.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ x₄)
    (sub_pos.mpr (h₁.trans h₂)))

theorem same_sum {x y z w a b : ℝ} (ha : a ≠ 0) (hx : x ≠ w)
    (h₁ : a*x-b*y+b*z-a*w = 0) (h₂ : a*x^2-b*y^2+b*z^2-a*w^2 = 0) :
    x+w = y+z := by
  have h : a*(x-w)*((x+w)-(y+z)) = 0 := by linear_combination h₂ - (y+z)*h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hx)))

theorem ratio_product {a b c x y : ℝ} (hxy : x ≠ y)
    (h : (c+b*x+a*x^2)*y = (c+b*y+a*y^2)*x) : c = a*x*y := by
  have h' : (y-x)*(c-a*x*y) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (Ne.symm hxy)))

theorem no_equal_pairs {x y z w : ℝ} (h₁ : x ≠ y) (h₂ : x ≠ z)
    (hs : x+w = y+z) (hp : x*w = y*z) : False := by
  have h : (x-y)*(x-z) = 0 := by linear_combination x*hs - hp
  exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂) h

theorem equal_before_unequal {u v a b : ℕ}
    (h : u ≤ v+2) (h' : v ≤ u+2) (parity : u%2 = v%2)
    (hu : u+a ≤ v+2) (hv : v+b ≤ u+2) (ha : 0 < a) (hb : 0 < b) :
    u = v := by omega

theorem first_jump {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hwa : a ≤ 2) (hwb : b ≤ 2) (hne : a ≠ b) :
    (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega

/-- Starting at (2,1,0,0), the next pair is forced by range and parity.
    The variables are listed in the order i,j,k,l along the quadrilateral. -/
theorem next_jump {a b c d : ℕ}
    (p : (a > 0 ∧ b > 0 ∧ c = 0 ∧ d = 0) ∨
          (a = 0 ∧ b > 0 ∧ c > 0 ∧ d = 0) ∨
          (a = 0 ∧ b = 0 ∧ c > 0 ∧ d > 0) ∨
          (a > 0 ∧ b = 0 ∧ c = 0 ∧ d > 0))
    (h₁ : 2+a ≤ c+2)
    (h₃ : 1+b ≤ d+2) (h₄ : c ≤ d+2)
    (parity : a = 0 → b = 0 → (2+a)%2 = (1+b)%2) :
    a = 0 ∧ b = 1 ∧ (c = 1 ∨ c = 2) ∧ d = 0 := by omega

theorem next_weights {a b c d : ℝ} (hd : 0 < d)
    (total : a-b+c-d = 0) (first : 2*a = b) (second : b = c ∨ b = 2*c) :
    b = c ∧ c = 2*a ∧ d = a := by
  rcases second with h | h <;> constructor <;> first | linarith | constructor <;> linarith

theorem normalize_cut {z : ℤ} (hl : -1 ≤ z) (hu : z+2 ≤ 1) : z = -1 := by omega

theorem neutral_gap {s : ℤ} (h₁ : s+1 ≤ 1) (h₂ : -1 ≤ s-1) : s = 0 := by omega

theorem forced_split {x y : ℕ} (h₁ : x < 2 → y < 2 → (1:ℤ)+1 ≤ 1)
    (h₂ : 2 ≤ x → 2 ≤ y → (-1:ℤ)-1 ≥ -1) : (x < 2 ↔ 2 ≤ y) := by omega

theorem alternation_sum {a b : ℝ} (hs : a = b) (hp : a = -b) : a = 0 := by linarith

theorem discrepancy_visible {a b : ℝ} (h : a < b) : a-b ≠ 0 := by linarith

theorem equal_hats {a b c d k : ℝ} (h : a-b+c-d = 0) :
    a*k-b*k+c*k-d*k = 0 := by linear_combination k*h

end Roots

section VectorExample

theorem same_mean : (-2:ℤ) + 1 + 1 = -1 - 1 + 2 := by decide
theorem same_second : (-2:ℤ)^2 + 1 + 1 = (-1)^2 + (-1)^2 + 2^2 := by decide
theorem same_two_slots : (-2:ℤ)*1 + 1*1 + 1*(-2) = (-1)*(-1) + (-1)*2 + 2*(-1) := by decide
theorem distinct_products : (5-2:ℤ)*(5+1)^2 ≠ (5-1)^2*(5+2) := by decide

end VectorExample
end FiveConditionalLaws

#print axioms FiveConditionalLaws.defect_two
#print axioms FiveConditionalLaws.same_lengths
#print axioms FiveConditionalLaws.few_repeated
#print axioms FiveConditionalLaws.overlap_extension
#print axioms FiveConditionalLaws.no_two_long_gaps
#print axioms FiveConditionalLaws.no_path
#print axioms FiveConditionalLaws.one_departure
#print axioms FiveConditionalLaws.distinct_uncovered_phases
#print axioms FiveConditionalLaws.middle_strict
#print axioms FiveConditionalLaws.same_sum
#print axioms FiveConditionalLaws.ratio_product
#print axioms FiveConditionalLaws.no_equal_pairs
#print axioms FiveConditionalLaws.equal_before_unequal
#print axioms FiveConditionalLaws.first_jump
#print axioms FiveConditionalLaws.next_jump
#print axioms FiveConditionalLaws.next_weights
#print axioms FiveConditionalLaws.normalize_cut
#print axioms FiveConditionalLaws.neutral_gap
#print axioms FiveConditionalLaws.forced_split
#print axioms FiveConditionalLaws.alternation_sum
#print axioms FiveConditionalLaws.discrepancy_visible
#print axioms FiveConditionalLaws.equal_hats
#print axioms FiveConditionalLaws.same_mean
#print axioms FiveConditionalLaws.same_second
#print axioms FiveConditionalLaws.same_two_slots
#print axioms FiveConditionalLaws.distinct_products
