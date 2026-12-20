import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Finite consequences of the tensor argument in Residue-Blocks.tex.
   Analytic continuation and the splitting theorem are treated on paper. -/

noncomputable section
namespace ResidueBlocks

/-- Increment in the sum of the dimensions in a two-factor expansion. -/
theorem basis_increment (a b c l : ℕ)
    (hproj : a + b ≤ l + 1) (hoverlap : c + 1 ≤ b) :
    a + c ≤ l := by omega

/-- The complete relation gives a lower bound on the number of terms. -/
theorem part_size {m : ℕ} (d : Fin m → ℕ) (a b r : ℕ)
    (hind : ∀ j, a ≤ d j)
    (hs : 1 + ∑ j, (d j - 1) ≤ r) (hrel : r < a+b) :
    2 + m*(a-1) ≤ a+b := by
  have hh : ∑ _j : Fin m, (a-1) ≤ ∑ j, (d j - 1) :=
    Finset.sum_le_sum (fun j _ => Nat.sub_le_sub_right (hind j) 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  omega

theorem unique_weight {ι : Type*} (c d : ι → ℝ) (t : ℝ)
    (hc : ∀ i, c i ≠ 0) (h : ∀ i, c i * d i = t*c i) : ∀ i, d i = t := by
  intro i
  apply mul_left_cancel₀ (hc i)
  rw [h, mul_comm t]

/-- A part with at least two first-model terms must satisfy (9). -/
theorem nonmultiple (a b p r m : ℝ)
    (hmass : p*b = r*a) (hp : 0 < p)
    (hsplit : 2 + m*(a-1) ≤ a+b) :
    (m-2)*p*(a-1) ≤ (r-p)*a := by
  nlinarith [mul_le_mul_of_nonneg_left hsplit hp.le]

theorem compare_ratio (a p g : ℝ) (h : p ≤ a*g) :
    a*(p-g) ≤ p*(a-1) := by linarith

theorem uniform_count (k a b : ℝ) (hk : 1 ≤ k) (ha : 2 ≤ a)
    (hb : b ≤ (k+1)*a-1) :
    b-a ≤ (2*k-1)*(a-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ha)]

theorem exceptional_period (p r g : ℕ) (hg : g ≤ p) (hr : p ≤ r) :
    r-p = p-g ↔ r+g = 2*p := by omega

/-- If there are b copies and 2b+1 factors, a component is a singleton
    on the first side. -/
theorem singleton (a b : ℝ) (hb : 1 ≤ b)
    (h : 2 + (2*b+1)*(a-1) ≤ a+b*a) : a < 2 := by
  by_contra! hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ b by linarith)]

/-- An actual shared good position exists for two consecutive blocks. -/
theorem common_position (b : ℕ) (hb : 1 ≤ b)
    (X Y : Finset (Fin (2*b))) (hx : X.card ≤ b-1) (hy : Y.card ≤ b-1) :
    ∃ i, i ∉ X ∧ i ∉ Y := by
  by_contra! h
  have hall : (Finset.univ : Finset (Fin (2*b))) ⊆ X ∪ Y := by
    intro i _
    by_cases hi : i ∈ X
    · exact Finset.mem_union.mpr (Or.inl hi)
    · exact Finset.mem_union.mpr (Or.inr (h i hi))
  have hlow := Finset.card_le_card hall
  rw [Finset.card_univ, Fintype.card_fin] at hlow
  have hu := Finset.card_union_le X Y
  omega

theorem odd_shift (p r : ℕ) (hp : p % 2 = 1) (hr : r % 2 = 1) :
    2*((p+r)/2) = p+r := by omega

theorem reflected_lag (b j : ℕ) (hj : 0 < j) (hb : j < b) :
    (0 < j ∧ j ≤ b/2) ∨ (0 < b-j ∧ b-j ≤ b/2) := by omega

/-- The nonzero multiples of p plus their sum determine the lag zero. -/
theorem fill_lag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ℝ) (j : ι) (z : ℝ) (hs : ∑ i, C i = ∑ _i : ι, z)
    (h : ∀ i, i ≠ j → C i = z) : C j = z := by
  have hsum : ∑ i, (C i-z) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [h i hi, sub_self])
    (by simp)] at hsum
  exact sub_eq_zero.mp hsum

/-- Once the sum of squares is recovered, all labels equal their group mean.
    This holds for every finite partition into equally sized groups. -/
theorem recover_means {p b : ℕ} (x : Fin p → Fin b → ℝ) (v : Fin p → ℝ)
    (hm : ∀ i, ∑ j, x i j = (b : ℝ) * v i)
    (he : ∑ i, ∑ j, (x i j)^2 = ∑ i, (b : ℝ)*(v i)^2) :
    ∀ i j, x i j = v i := by
  have ht (i : Fin p) : ∑ j, (x i j-v i)^2 = ∑ j, (x i j)^2 - (b : ℝ)*(v i)^2 := by
    simp_rw [show ∀ j, (x i j-v i)^2 = (x i j)^2-2*v i*(x i j)+(v i)^2
      from fun j => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hz : ∑ i, ∑ j, (x i j-v i)^2 = 0 := by
    simp_rw [ht]
    rw [Finset.sum_sub_distrib, he, sub_self]
  intro i j
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    Finset.sum_nonneg (fun t _ => sq_nonneg (x k t-v k)))).mp hz i (Finset.mem_univ i)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
    sq_nonneg (x i t-v i))).mp h₁ j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)

theorem sharp_cutoff (h p k : ℕ) (hh : 1 ≤ h) (hp : 13 ≤ p)
    (hk : k ≤ 2*h+1) : 4*k+2 ≤ h*p+1 := by
  have hmul := Nat.mul_le_mul_left h hp
  omega

theorem coefficient_degree (u n q : ℕ) :
    2*u*n*q + u*n*(q+1) = u*n*(3*q+1) := by ring

end ResidueBlocks

#print axioms ResidueBlocks.basis_increment
#print axioms ResidueBlocks.part_size
#print axioms ResidueBlocks.unique_weight
#print axioms ResidueBlocks.nonmultiple
#print axioms ResidueBlocks.compare_ratio
#print axioms ResidueBlocks.uniform_count
#print axioms ResidueBlocks.exceptional_period
#print axioms ResidueBlocks.singleton
#print axioms ResidueBlocks.common_position
#print axioms ResidueBlocks.odd_shift
#print axioms ResidueBlocks.reflected_lag
#print axioms ResidueBlocks.fill_lag
#print axioms ResidueBlocks.recover_means
#print axioms ResidueBlocks.sharp_cutoff
#print axioms ResidueBlocks.coefficient_degree
