import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Algebraic and finite arguments from Uniform-Omissions.tex.
   The analytic input and the network reduction are on paper. -/

namespace UniformOmissions

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def corr (h : I → J → ℝ) (a : I → ℝ) (j : J) :=
  ∑ i, a i * h i j

theorem corr_sum (h : I → J → ℝ) (a : I → ℝ)
    (h0 : ∀ i, ∑ j, h i j = 0) : ∑ j, corr h a j = 0 := by
  unfold corr
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]

/-- A row Gram identity suffices, with no invertibility assumption on h. -/
theorem gram [DecidableEq I] (h : I → J → ℝ) (a b : I → ℝ) (u v : ℝ)
    (hg : ∀ i k, ∑ j, h i j * h k j = (if i = k then u else 0) - v) :
    ∑ j, corr h a j * corr h b j =
      u * (∑ i, a i * b i) - v * (∑ i, a i) * (∑ k, b k) := by
  have row (i : I) : ∑ j, h i j * corr h b j =
      u * b i - v * (∑ k, b k) := by
    unfold corr
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have cell (k : I) : ∑ j, h i j * (b k * h k j) =
        (if i = k then u * b k else 0) - v * b k := by
      calc
        _ = b k * (∑ j, h i j * h k j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [hg]; split <;> ring
    simp [cell, Finset.sum_sub_distrib]
  calc
    _ = ∑ j, ∑ i, a i * (h i j * corr h b j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [corr,Finset.sum_mul,mul_assoc]
    _ = ∑ i, a i * (u * b i - v * (∑ k, b k)) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, row]
    _ = _ := by
      rw [show v * (∑ i, a i) * (∑ k, b k) = (∑ i, a i) * (v * ∑ k, b k) by ring,
          Finset.sum_mul]
      conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem centered (h : I → J → ℝ) (a b : I → ℝ) (t : ℝ)
    (h0 : ∀ i, ∑ j, h i j = 0) :
    ∑ j, (corr h a j - t) * (corr h b j - t) =
      (∑ j, corr h a j * corr h b j) + (Fintype.card J : ℝ)*t^2 := by
  calc
    _ = ∑ j, (corr h a j * corr h b j - corr h a j * t -
        corr h b j * t + t^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, corr_sum h _ h0, corr_sum h _ h0]
      simp

theorem pairing [DecidableEq I] (h : I → J → ℝ) (a b c d : I → ℝ) (u v t : ℝ)
    (h0 : ∀ i, ∑ j, h i j = 0)
    (hg : ∀ i k, ∑ j, h i j * h k j = (if i = k then u else 0) - v)
    (hp : (∑ i, a i * b i) * (∑ i, c i * d i) =
      (∑ i, a i * c i) * (∑ i, b i * d i)) :
    ∑ j, (corr h (a*b) j - t) * (corr h (c*d) j - t) =
    ∑ j, (corr h (a*c) j - t) * (corr h (b*d) j - t) := by
  rw [centered h _ _ _ h0, centered h _ _ _ h0, gram h _ _ _ _ hg, gram h _ _ _ _ hg]
  simp only [Pi.mul_apply]
  have h4 : ∑ i, a i * b i * (c i * d i) = ∑ i, a i * c i * (b i * d i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h4, mul_assoc v, hp, mul_assoc v]


/-- In the odd case the four columns are at positions 0, 2, 4, 6.
    Off their endpoints only odd slots between the pair can differ from t. -/
theorem odd_third [DecidableEq I] {n : ℕ} (hn : 7 ≤ n)
    (h : I → Fin n → ℝ) (a b c d : I → ℝ) (u v t w : ℝ)
    (h0 : ∀ i, ∑ j, h i j = 0)
    (hg : ∀ i k, ∑ j, h i j * h k j = (if i = k then u else 0) - v)
    (hp : (∑ i, a i * b i) * (∑ i, c i * d i) =
      (∑ i, a i * c i) * (∑ i, b i * d i))
    (hab : ∀ j : Fin n, 2 < j.val → corr h (a*b) j = t)
    (hcd : ∀ j : Fin n, j.val < 4 → corr h (c*d) j = t)
    (hac : ∀ j : Fin n, 4 < j.val ∨ j.val = 2 → corr h (a*c) j = t)
    (hbd : ∀ j : Fin n, j.val < 2 ∨ j.val = 4 → corr h (b*d) j = t)
    (hx : corr h (a*c) ⟨3, by omega⟩ = w)
    (hy : corr h (b*d) ⟨3, by omega⟩ = w) :
    w = t := by
  have H := pairing h a b c d u v t h0 hg hp
  have hz : ∑ j, (corr h (a*b) j - t) * (corr h (c*d) j - t) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 2 < j.val
    · simp [hab j hj]
    · simp [hcd j (by omega)]
  rw [hz, Finset.sum_eq_single (⟨3, by omega⟩ : Fin n)] at H
  · rw [hx, hy] at H
    exact sub_eq_zero.mp (mul_self_eq_zero.mp H.symm)
  · intro j _ hj
    have hj' : j.val ≠ 3 := fun e => hj (Fin.ext e)
    by_cases he : 4 < j.val ∨ j.val = 2
    · simp [hac j he]
    · simp [hbd j (by omega)]
  · simp


/-- One conjugate pair cannot cancel the real roots in powers two to four. -/
theorem conjugate_pair (w : I → ℝ) (a b : ℝ) (hb : b ≠ 0)
    (h2 : (∑ i, (w i)^2) + 2*(a^2 - b^2) = 0)
    (h3 : (∑ i, (w i)^3) + 2*(a^3 - 3*a*b^2) = 0)
    (h4 : (∑ i, (w i)^4) + 2*(a^4 - 6*a^2*b^2 + b^4) = 0) : False := by
  have hq : ∑ i, ((w i)^2-2*a*w i)^2 = (∑ i, (w i)^4) -
      4*a*(∑ i, (w i)^3) + 4*a^2*(∑ i, (w i)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx : (∑ i, ((w i)^2-2*a*w i)^2) + 2*(a^2+b^2)^2 = 0 := by
    rw [hq]
    linear_combination h4 - 4*a*h3 + 4*a^2*h2
  have hp : 0 < 2*(a^2+b^2)^2 := by positivity
  have hs : 0 ≤ ∑ i, ((w i)^2-2*a*w i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- A change in the length of a normalized window leaves the two partial
    overlaps unchanged. This form clears the period from the denominator. -/
theorem slope (t d n a x c : ℝ) :
    ((t - (n+a) - d + 1) + (n+a-d+1)*x + c) -
    ((t - n - d + 1) + (n-d+1)*x + c) = a*(x-1) := by ring

/-- The two constant norms and the proper convex combination force a
    quadratic independent of the transform argument. -/
theorem mixture (x y u v z : ℝ) (hz : z ≠ 0) (hz' : z ≠ 1)
    (h : x*y = u*v)
    (hm : (1-z+z*x)*(1-z+z*y) = (1-z+z*u)*(1-z+z*v)) :
    x = u ∨ x = v := by
  have ht : z*(1-z)*(x+y-u-v) = 0 := by linear_combination hm - z^2*h
  have hw := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hz (sub_ne_zero.mpr (Ne.symm hz')))
  have hs : (x-u)*(x-v) = 0 := by linear_combination x*hw - h
  simpa only [mul_eq_zero, sub_eq_zero] using hs

theorem all_four (x y b c d : ℝ) (hn : x ≠ y)
    (hxx : x*x = b*x+c*x+d) (hxy : x*y = b*x+c*y+d)
    (hyx : y*x = b*y+c*x+d) (hyy : y*y = b*y+c*y+d) : False := by
  have hx : (x-y)*(x-y) = 0 := by linear_combination hxx - hxy - hyx + hyy
  exact hn (sub_eq_zero.mp (mul_self_eq_zero.mp hx))

theorem alternating_pole (a b c d : ℝ) (h : a*d-b*c = 0)
    (h1 : a = 0) (h2 : d = 0) (h3 : b = -c) : b = 0 := by
  rw [h1,h2,h3] at h
  rw [h3]
  have e : c*c = 0 := by linarith
  exact neg_eq_zero.mpr (mul_self_eq_zero.mp e)

theorem proper_lag (p j : ℕ) (hj : 6 ≤ j) (hk : j+6 ≤ p)
    (hd : p ∣ 2*j) : p = 2*j := by
  obtain ⟨k,he⟩ := hd
  by_cases h : k ≤ 1
  · rcases show k = 0 ∨ k = 1 by omega with hk0 | hk1
    · rw [hk0, mul_zero] at he
      omega
    · rw [hk1, mul_one] at he
      exact he.symm
  · have hl := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega


/-- The observations force one of exactly these five period pairs after
    eliminating short labels and taking a common period directly. -/
theorem five_pairs (p r q : ℕ) (hq : 81 ≤ q) (hl : q-2 ≤ r)
    (hr : r ≤ p) (hp : p ≤ q) (hu : q-2 < p) :
    (p=q ∧ r=q) ∨ (p=q-1 ∧ r=q-1) ∨ (p=q-1 ∧ r=q-2) ∨
    (p=q ∧ r=q-1) ∨ (p=q ∧ r=q-2) := by omega

theorem hyperplane (n N u : ℕ) (h : N ≤ n) (ht : 3*N > 2*n+6*u) :
    ¬ (N-2*u ≤ 2*(n-N+2*u)) := by omega

theorem equal_mixed (p : ℕ) (hp : 53 ≤ p) :
    ¬ ((p-2)-2*8 ≤ 2*((p-1)-(p-2)+2*8)) := by
  apply hyperplane <;> omega

theorem retained_pairs (m n : ℕ) (hm : 41 ≤ m) (hn : m-2 ≤ n) (hu : n ≤ m) :
    ¬ (n-2*3 ≤ 2*(m-n+2*3)) := by
  apply hyperplane <;> omega

theorem marker (p L i j b : ℕ) (hl : p-2 ≤ L) (hi : 5 ≤ i) (hu : i+5 ≤ p)
    (hj : j ≤ 3) (hb : b ≤ 3) :
    b ≤ i ∧ i+j ≤ L ∧ j+2 ≤ p-i ∧ p-i+b ≤ L := by omega

theorem slope_lengths (t d a : ℕ) (ht : 79 ≤ t) (hd : d ≤ 23) (ha : a ≤ 2) :
    d ≤ 30 ∧ 30+a ≤ t-d := by omega

theorem block_offset (g l : ℕ) (hp : 1 ≤ g) (hg : g < 3) (hl : 6 ≤ g+l) :
    3 ≤ l-(3-g) ∧ g+(3-g)=3 ∧ 3-g ≤ 2 := by omega

/-- At odd p=2n+1, even j=n-1 leaves enough space for three odd gaps. -/
theorem three_odd_gaps (n j : ℕ) (hj : 3 ≤ j) (hu : j ≤ n-1) :
    3*3+2*(j-3) + 2*(n-1-j) = 2*n+1 := by omega

theorem two_odd_gaps (n j : ℕ) (hj : 3 ≤ j) (hu : j ≤ n-1) :
    2*3+2*(j-2) + 2*(n-1-j) = 2*n := by omega

theorem gap_choice (a b : ℕ) (ha : 21 ≤ a) :
    ∃ k, (k=2 ∨ k=4) ∧ 16 ≤ a-k-1 ∧ a-k ≠ b ∧ b+k ≠ a := by
  by_cases h : b+2 = a
  · exact ⟨4, by omega⟩
  · exact ⟨2, by omega⟩

theorem weighted_test (x y a b w z : ℝ) (hw : w ≠ 0)
    (h : a*b+w*x+z = a*b+w*y+z) : x=y := by
  exact mul_left_cancel₀ hw (show w*x = w*y by linarith)

end UniformOmissions

#print axioms UniformOmissions.corr_sum
#print axioms UniformOmissions.gram
#print axioms UniformOmissions.centered
#print axioms UniformOmissions.pairing
#print axioms UniformOmissions.odd_third
#print axioms UniformOmissions.conjugate_pair
#print axioms UniformOmissions.slope
#print axioms UniformOmissions.mixture
#print axioms UniformOmissions.all_four
#print axioms UniformOmissions.alternating_pole
#print axioms UniformOmissions.proper_lag
#print axioms UniformOmissions.five_pairs
#print axioms UniformOmissions.hyperplane
#print axioms UniformOmissions.equal_mixed
#print axioms UniformOmissions.retained_pairs
#print axioms UniformOmissions.marker
#print axioms UniformOmissions.slope_lengths
#print axioms UniformOmissions.block_offset
#print axioms UniformOmissions.three_odd_gaps
#print axioms UniformOmissions.two_odd_gaps
#print axioms UniformOmissions.gap_choice
#print axioms UniformOmissions.weighted_test
