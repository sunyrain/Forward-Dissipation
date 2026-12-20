import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Selected arguments from Two-Grids.tex. The analytic continuation,
   spectral restrictions and overall identifiability proof are on paper. -/
namespace TwoGrids


section Interpolation

variable {I K : Type*} [Field K] [Fintype I]

def readMatrix (n : ℕ) (z w : I → K) : Matrix I (Fin n) K :=
  Matrix.of fun i j => w i * z i ^ j.val

omit [Fintype I] in
theorem read_apply (n : ℕ) (z w : I → K) (c : Fin n → K) (i : I) :
    (readMatrix n z w).mulVecLin c i = w i * ∑ j, c j * z i ^ j.val := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change w i * z i ^ j.val * c j = _
  ring

theorem read_injective (n : ℕ) (z w : I → K) (hn : n ≤ Fintype.card I)
    (hz : Function.Injective z) (hw : ∀ i, w i ≠ 0) :
    Function.Injective (readMatrix n z w).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := I) (by simpa)
  intro c hc
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hz.comp e.injective)
  intro j
  have h := congrFun hc (e j)
  rw [read_apply, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (hw _)

theorem transpose_surjective {n : ℕ} (A : Matrix I (Fin n) K)
    (hA : Function.Injective A.mulVecLin) :
    Function.Surjective A.transpose.mulVecLin := by
  classical
  have hi : Function.Injective (Matrix.toLin' A) := hA
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot.mpr hi)
  have he := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at he
  intro v
  refine ⟨(LinearMap.toMatrix' g).transpose.mulVec v,?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, he,
      Matrix.transpose_one, Matrix.one_mulVec]

theorem transpose_kernel {m n : ℕ} (A : Matrix I (Fin m) K) (B : Matrix I (Fin n) K)
    (hc : Fintype.card I=m+n)
    (hA : Function.Injective A.mulVecLin) (hB : Function.Injective B.mulVecLin)
    (h : A.transpose * B=0) :
    LinearMap.range B.mulVecLin = LinearMap.ker A.transpose.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨c,rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have he := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [LinearMap.range_eq_top.mpr (transpose_surjective A hA),
      finrank_top, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, hc] at he
  rw [LinearMap.finrank_range_of_inj hB, Module.finrank_pi, Fintype.card_fin]
  omega


theorem signed_power (z ε : I → K) (τ : Equiv.Perm I) (ζ : K)
    (hτ : ∀ i, z (τ i)=ζ*z i) (hε : ∀ i, ε (τ i)=ε i)
    (hs : ∑ i, ε i=0) (a : ℤ) (ha : a ≠ 0 → ζ^a ≠ 1) :
    ∑ i, ε i * z i ^ a=0 := by
  by_cases he : a=0
  · simpa [he] using hs
  have hf := Equiv.sum_comp τ (fun i => ε i * z i ^ a)
  have hg : ζ^a * (∑ i, ε i * z i ^ a) = ∑ i, ε i * z i ^ a := by
    refine Eq.trans ?_ hf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hτ,hε,mul_zpow]
    ring
  have hx : (ζ^a-1)*(∑ i, ε i * z i ^ a)=0 := by rw [sub_mul,hg,one_mul,sub_self]
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr (ha he))

theorem orthogonality (m r : ℕ) (z ε : I → K) (hz : ∀ i, z i ≠ 0)
    (hs : ∀ a : ℤ, -(m:ℤ)-r ≤ a → a ≤ m+(r:ℤ) → ∑ i, ε i * z i ^ a=0) :
    (readMatrix (2*m+1) z (fun i => ε i * z i ^ (-(m:ℤ)))).transpose *
      readMatrix (2*r+1) z (fun i => z i ^ (-(r:ℤ))) = 0 := by
  ext j k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Eq.trans ?_ (hs (-(m:ℤ)+j.val+(-(r:ℤ)+k.val)) (by omega) (by omega))
  apply Finset.sum_congr rfl
  intro i _
  simp only [readMatrix, Matrix.transpose_apply, Matrix.of_apply,
    zpow_add₀ (hz i), zpow_natCast]
  ring

/-- The grid points are distinct, each carries a nonzero weight, and a
    rotation preserves the weights. In the paper ε is +1 on the first
    grid and -1 on the second. The conclusion is (7) with uniqueness. -/
theorem two_grids (m r : ℕ) (z ε : I → K) (τ : Equiv.Perm I) (ζ : K)
    (hc : Fintype.card I = 2*(m+r+1)) (hz : ∀ i, z i ≠ 0)
    (hi : Function.Injective z) (hε : ∀ i, ε i ≠ 0) (hs : ∑ i, ε i = 0)
    (hτ : ∀ i, z (τ i)=ζ*z i) (he : ∀ i, ε (τ i)=ε i)
    (hζ : ∀ a : ℤ, -(m:ℤ)-r ≤ a → a ≤ m+(r:ℤ) → a ≠ 0 → ζ^a ≠ 1)
    (y : I → K)
    (hy : ∀ a : ℤ, -(m:ℤ) ≤ a → a ≤ m → ∑ i, ε i * z i ^ a * y i=0) :
    ∃! c : Fin (2*r+1) → K, ∀ i,
      z i ^ (-(r:ℤ)) * (∑ j, c j * z i ^ j.val) = y i := by
  let A := readMatrix (2*m+1) z (fun i => ε i * z i ^ (-(m:ℤ)))
  let B := readMatrix (2*r+1) z (fun i => z i ^ (-(r:ℤ)))
  have hA : Function.Injective A.mulVecLin := read_injective _ z _ (by omega) hi
    (fun i => mul_ne_zero (hε i) (zpow_ne_zero _ (hz i)))
  have hB : Function.Injective B.mulVecLin := read_injective _ z _ (by omega) hi
    (fun i => zpow_ne_zero _ (hz i))
  have h1 := orthogonality m r z ε hz (fun a l u =>
    signed_power z ε τ ζ hτ he hs a (hζ a l u))
  have h2 := transpose_kernel A B (by omega) hA hB h1
  have h3 : y ∈ LinearMap.range B.mulVecLin := by
    rw [h2, LinearMap.mem_ker]
    funext j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Pi.zero_apply]
    refine Eq.trans ?_ (hy (-(m:ℤ)+j.val) (by omega) (by omega))
    apply Finset.sum_congr rfl
    intro i _
    change ε i * z i ^ (-(m:ℤ)) * z i ^ j.val * y i = _
    rw [zpow_add₀ (hz i),zpow_natCast,mul_assoc (ε i)]
  obtain ⟨c,h4⟩ := h3
  refine ⟨c,?_,?_⟩
  · intro i
    exact (read_apply _ _ _ c i).symm.trans (congrFun h4 i)
  · intro d hd
    apply hB
    rw [h4]
    funext i
    exact (read_apply _ _ _ d i).trans (hd i)

end Interpolation


section Blocks

open Polynomial
variable {I K : Type*} [Field K]

theorem root_test (z : I → K) (hz : Function.Injective z) (s : Finset I)
    (p : K[X]) (hs : p.natDegree < s.card)
    (hp : ∀ i ∈ s, p.eval (z i)=0) : p=0 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (p.natDegree+1)) (β := ↥s) (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
  have hi : Function.Injective (fun j => z (e j).val) :=
    hz.comp (Subtype.val_injective.comp e.injective)
  have hc : (fun j : Fin (p.natDegree+1) => p.coeff j.val) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
    intro j
    rw [Fin.sum_univ_eq_sum_range (fun b => p.coeff b * z (e j).val ^ b),
      ← Polynomial.eval_eq_sum_range]
    exact hp _ (e j).property
  ext i
  rw [Polynomial.coeff_zero]
  by_cases h : i < p.natDegree+1
  · exact congrFun hc ⟨i,h⟩
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem polynomial_form (r : ℕ) (z f : I → K) (hz : ∀ i, z i ≠ 0)
    (c : Fin (2*r+1) → K)
    (h : ∀ i, z i ^ (-(r:ℤ)) * (∑ j, c j * z i ^ j.val)=f i) :
    ∃ p : K[X], p.natDegree ≤ 2*r ∧ ∀ i, p.eval (z i)=z i ^ r * f i := by
  refine ⟨∑ j, C (c j) * X ^ j.val,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  · intro i
    rw [eval_finsetSum,← h,zpow_neg,zpow_natCast,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (hz i)),one_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

theorem shared_split (a b c d : K) :
    (a*d)*(b*c)=(a*c)*(b*d) := by ring

theorem shared_step (a b c d e : K) (h : a*b=c*d) (h1 : c=e*b) (hb : b ≠ 0) :
    a=e*d := by
  apply mul_right_cancel₀ hb
  rw [h,h1]
  ring

/-- Clear the negative powers in (8). At length k+1 the extra power
    on the left is d. The factor on the right is evaluated after rotation. -/
noncomputable def link (d k : ℕ) (ζ : K) (a b c : K[X]) : K[X] :=
  X^d*c*C (ζ^(d+k)) - a*(b.comp (C ζ*X))

theorem link_bound (d k : ℕ) (ζ : K) (a b c : K[X])
    (ha : a.natDegree ≤ 2*(d+1)) (hb : b.natDegree ≤ 2*(d+k))
    (hc : c.natDegree ≤ 2*(d+(k+1))) :
    (link d k ζ a b c).natDegree ≤ 2*(2*d+(k+1)) := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have h1 := natDegree_mul_le (p := X^d) (q := c)
    rw [natDegree_X_pow] at h1
    rw [natDegree_C]
    omega
  · apply natDegree_mul_le.trans
    have ht := natDegree_comp_le (p := b) (q := C ζ*X)
    have hs : (C ζ*X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
    have hu := Nat.mul_le_mul_left b.natDegree hs
    omega

theorem link_eval (d k : ℕ) (ζ z u v w : K) (a b c : K[X])
    (ha : a.eval z=z^(d+1)*u) (hb : b.eval (ζ*z)=(ζ*z)^(d+k)*v)
    (hc : c.eval z=z^(d+(k+1))*w) :
    (link d k ζ a b c).eval z = z^d*z^(d+(k+1))*ζ^(d+k)*(w-u*v) := by
  simp only [link,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_comp,ha,hb,hc,
    mul_pow,pow_add,pow_one]
  ring

theorem link_degree (d k : ℕ) (ζ : K) (a b c : K[X]) (hζ : ζ ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (he : link d k ζ a b c=0) : d+c.natDegree = a.natDegree+b.natDegree := by
  have h2 : (C ζ*X).natDegree=1 := by
    rw [natDegree_mul (C_ne_zero.mpr hζ) X_ne_zero,natDegree_C,natDegree_X]
  have hu := sub_eq_zero.mp he
  have hw : X^d*c*C (ζ^(d+k)) ≠ (0:K[X]) := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hc) (C_ne_zero.mpr (pow_ne_zero _ hζ))
  have hv : b.comp (C ζ*X) ≠ 0 := by
    intro h
    rw [hu,h,mul_zero] at hw
    exact hw rfl
  have ht := congrArg Polynomial.natDegree hu
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hc)
      (C_ne_zero.mpr (pow_ne_zero _ hζ)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hc,natDegree_X_pow,natDegree_C,
      natDegree_mul ha hv,natDegree_comp,h2,mul_one,add_zero] at ht
  exact ht


/-- The overlap argument and interpolation induction, including the
    degree identity. Applying this with inverted parameters exchanges
    the two ends of the Laurent support. -/
theorem factor_induction (d L : ℕ) (z : I → K) (τ : I → I) (ζ : K)
    (f : ℕ → I → K) (p : ℕ → K[X])
    (hz : ∀ i, z i ≠ 0) (hζ : ζ ≠ 0) (hi : Function.Injective z)
    (ht : ∀ i, z (τ i)=ζ*z i) (h0 : ∀ i, f 0 i=1)
    (hf : ∀ k ≤ L, ∀ i, f k i ≠ 0)
    (hp : ∀ k, 1 ≤ k → k ≤ L → p k ≠ 0 ∧ (p k).natDegree ≤ 2*(d+k))
    (hev : ∀ k, 1 ≤ k → k ≤ L → ∀ i, (p k).eval (z i)=z i^(d+k)*f k i)
    (hs : ∀ k, 1 ≤ k → k+1 ≤ L → ∃ s : Finset I,
      2*(2*d+(k+1)) < s.card ∧
      ∀ i ∈ s, f (k+1) i*f (k-1) (τ i)=f k i*f k (τ i))
    (k : ℕ) (hk : 1 ≤ k) (hL : k ≤ L) :
    (∀ i, f k i=f 1 i*f (k-1) (τ i)) ∧
      k*(p 1).natDegree=(k-1)*d+(p k).natDegree := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k=0
    · subst k
      simp [h0]
    have h1 : 1 ≤ k := by omega
    have h2 : k ≤ L := by omega
    obtain ⟨hv,hd⟩ := ih h1 h2
    obtain ⟨s,hc,hb⟩ := hs k h1 hL
    obtain ⟨ha,had⟩ := hp 1 le_rfl (by omega)
    obtain ⟨_,hbd⟩ := hp k h1 h2
    obtain ⟨he,hed⟩ := hp (k+1) (by omega) hL
    have hcalc (i : I) :
        (link d k ζ (p 1) (p k) (p (k+1))).eval (z i) =
        z i ^ d*z i ^ (d+(k+1))*ζ^(d+k)*(f (k+1) i-f 1 i*f k (τ i)) := by
      apply link_eval
      · exact hev 1 le_rfl (by omega) i
      · rw [← ht]
        exact hev k h1 h2 _
      exact hev (k+1) (by omega) hL i
    have hid : link d k ζ (p 1) (p k) (p (k+1)) = 0 := by
      apply root_test z hi s
      · exact (link_bound _ _ _ _ _ _ had hbd hed).trans_lt hc
      intro i hi'
      have hh := shared_step _ _ _ _ _ (hb i hi') (hv i)
        (hf (k-1) (by omega) (τ i))
      rw [hcalc,hh,sub_self,mul_zero]
    constructor
    · intro i
      have h := hcalc i
      rw [hid, eval_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hz i)) (pow_ne_zero _ (hz i)))
          (pow_ne_zero _ hζ)))
    · have h := link_degree _ _ _ _ _ _ hζ ha he hid
      rw [Nat.sub_mul,one_mul] at hd
      rw [add_mul,one_mul,Nat.add_sub_cancel]
      have he' := Nat.mul_le_mul_right d h1
      rw [one_mul] at he'
      omega

end Blocks


theorem rounding (p q Q L N h F B : ℕ)
    (hp : p=N*h) (hq : q=p+Q) (hL : 2*L ≥ q+7*h)
    (hF : L < (F+1)*h) (hB : B*h < Q+h) :
    N+B+5 ≤ 2*F := by
  have he : (N+B+4)*h < 2*F*h := by
    rw [add_mul,add_mul,mul_assoc]
    rw [add_mul,one_mul] at hF
    omega
  have ht := Nat.lt_of_mul_lt_mul_right he
  omega

theorem slot_count (B N F d : ℕ) (h : N+B+5 ≤ 2*F)
    (hd : N=F+d) (he : 1 ≤ d) :
    N ≥ 7 ∧ F ≥ B+min (d+1) 4+4 ∧ N-B ≥ 2*d+5 := by omega

theorem bad_positions (B Q h k b : ℕ)
    (hk : 3 ≤ k) (hb : 0 < b) (hQ : Q ≤ B*h)
    (hc : (k-2)*h+1+(b-1)*h ≤ Q) :
    b+k ≤ B+2 := by
  have h1 : (k-2+(b-1))*h < B*h := by rw [add_mul]; omega
  have h2 := Nat.lt_of_mul_lt_mul_right h1
  omega

theorem interpolation_budget (B d N k c : ℕ)
    (hd : 2*d+B+5 ≤ N)
    (hu : k ≤ B+min (d+1) 4)
    (hc : 2*N ≤ c+2*(B+2-k)) :
    2*(2*d+k) < c := by omega

theorem degree_budget (d L m a b : ℕ)
    (ha : a=d+1+m) (hb : b ≤ 2*(d+L))
    (he : L*a=(L-1)*d+b) (hL : 1 ≤ L) :
    L*m ≤ L+d := by
  rw [ha,mul_add,mul_add,mul_one] at he
  rw [Nat.sub_mul,one_mul] at he
  have hx := Nat.mul_le_mul_right d hL
  rw [one_mul] at hx
  omega

theorem impossible_marks (B d N M : ℕ) (hN : B+2*d+5 ≤ N)
    (hM : (B+min (d+1) 4)*M ≤ B+min (d+1) 4+d)
    (hd : 1 ≤ d) (h : 2*(N-B) ≤ 3*(4*M)) : False := by
  by_cases hl : d ≤ 3
  · have hL : d+1 ≤ B+min (d+1) 4 := by omega
    have hc := Nat.mul_le_mul_left (B+min (d+1) 4) (show 2 ≤ M by omega)
    omega
  have he := Nat.mul_le_mul_left B (show 1 ≤ M by omega)
  rw [min_eq_right (by omega : 4 ≤ d+1),add_mul] at hM
  rw [mul_one] at he
  omega

theorem window_support (L n r : ℕ) (hr : 0 < r)
    (hrank : 2*(L/r) ≤ n) : 2*L < (n+2)*r := by
  have h1 := Nat.lt_div_mul_add hr (a := L)
  have h2 := Nat.mul_le_mul_right r hrank
  rw [add_mul]
  rw [mul_assoc] at h2
  omega

theorem density (n r p L : ℝ) (hn : 41 ≤ n) (hp : 0 < p)
    (hl : p*(n+24) ≤ 2*L*(n-8)) (hr : 2*L < (n+2)*r) :
    p*(n+30) < r*n^2 := by
  have hx := mul_lt_mul_of_pos_right hr (show 0 < n-8 by linarith)
  have hy := mul_lt_mul_of_pos_right (lt_of_le_of_lt hl hx) (show 0 < n^2 by nlinarith)
  apply (mul_lt_mul_iff_left₀ (show 0 < (n+2)*(n-8) by nlinarith)).mp
  have ht : 0 < (196*n+480)*p := mul_pos (by linarith) hp
  linarith

theorem distance_coefficient (n : ℝ) (hn : 41 ≤ n) :
    3/2 < (n-15)*(n+30)/(30*n) := by
  apply (lt_div_iff₀ (by linarith : 0 < 30*n)).mpr
  nlinarith


theorem smooth_error (n a b : ℝ) (h : n ≤ 10*a) (he : (b-a)^2 ≤ 2) :
    n-15 < 10*b := by nlinarith

theorem angle_bound (x y c n : ℝ) (hn : 41 ≤ n)
    (hx : 0 ≤ x) (hy : 6*x ≤ y)
    (hc : (n-15)*(n+30) ≤ 30*n*c)
    (hp : 2*y^2*c^2 ≤ 1) :
    x*((n-15)*(n+30)) < 4*n := by
  have h1 : 0 < c := by
    apply (lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ 30*n))
    rw [mul_zero]
    nlinarith
  have h2 : y*c < 4/5 := by
    by_contra! h
    nlinarith [sq_nonneg (y*c-4/5)]
  have h3 := mul_le_mul_of_nonneg_left hc hx
  have h4 := mul_le_mul_of_nonneg_right hy (show 0 ≤ n*c by positivity)
  have h5 := mul_lt_mul_of_pos_left h2 (show 0 < n by linarith)
  linarith

theorem diameter_fraction (n t u N : ℝ) (hn : 41 ≤ n) (hN : 0 < N)
    (ht : 2*t*N*(n+30) ≤ 9*u*n^2)
    (hu : u*((n-15)*(n+30)) < 4*N*n) :
    t*((n-15)*(n+30)^2) < 18*n^3 := by
  have h1 := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (n-15)*(n+30) by nlinarith)
  have h2 := mul_lt_mul_of_pos_right hu (show 0 < 9*n^2 by nlinarith)
  apply (mul_lt_mul_iff_left₀ (show 0 < 2*N by positivity)).mp
  linarith

theorem diameter_polynomial (n : ℝ) (hn : 41 ≤ n) :
    72*n^3 < (n-2)*(n-15)*(n+30)^2 := by
  let x := n-41
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : (n-2)*(n-15)*(n+30)^2-72*n^3 =
      x^4+135*x^3+6429*x^2+108557*x+149262 := by
    dsimp [x]
    ring
  rw [← sub_pos,he]
  positivity

theorem correction_cost (n t : ℝ) (hn : 41 ≤ n)
    (ht : t*((n-15)*(n+30)^2) < 18*n^3) :
    4*t+2 < n := by
  have h1 : 0 < n-15 := by linarith
  apply (mul_lt_mul_iff_left₀ (show 0 < (n-15)*(n+30)^2 by positivity)).mp
  linarith [diameter_polynomial n hn]

theorem refine_diameter (n t u N : ℝ) (hn : 41 ≤ n) (hu : 0 < u)
    (ht : 2*t*N*(n+30) ≤ 9*u*n^2) (hc : 4*t+2 < n)
    (hl : u*n ≤ N+2*t*u) (hi : t < 9 → t ≤ 8) :
    t < 5 := by
  have h1 : u*n < 2*N := by nlinarith
  have h2 : 0 < N := by nlinarith
  have h3 : t < 9 := by
    by_contra! h
    have hs := mul_le_mul_of_nonneg_right h (show 0 ≤ N*(n+30) by positivity)
    linarith [mul_lt_mul_of_pos_right h1 (show 0 < n by linarith)]
  have h4 : u*(n-16) ≤ N := by nlinarith [hi h3]
  have h5 : u*n^2 < N*(n+30) := by
    have hs := mul_le_mul_of_nonneg_right h4 (show 0 ≤ n+30 by linarith)
    linarith [mul_lt_mul_of_pos_right (show n^2 < (n-16)*(n+30) by nlinarith) hu]
  by_contra! he
  have hw : 0 < N*(n+30) := by positivity
  linarith [mul_le_mul_of_nonneg_right he hw.le]

theorem higher_width (n N u D : ℕ) (hn : 41 ≤ n)
    (hu : 1 ≤ u) (h : u*(n-8) ≤ N)
    (hw : 2*D+2 ≥ N+32*u) (hv : D < n+2*u) : u=1 := by
  by_contra! he
  have hl := Nat.mul_le_mul_right n (show 2 ≤ u by omega)
  rw [Nat.mul_sub,mul_comm u 8] at h
  omega

theorem occupancy (n a b : ℕ) (ha : a ≤ (n+1)/2) (hb : b ≤ 8) :
    a+b+2 ≤ n/2+16 := by omega

theorem bounded_order (q p L D n : ℕ) (h : 44*D ≤ q)
    (hs : 1 ≤ D) (hL : L+D=q) (hp : p ≤ q)
    (hn : n*(2*L-q) < 8*(2*L-q)+32*p) :
    n+2 ≤ 43 ∧ 43*(p-L) < p ∨ p ≤ L := by
  by_cases h0 : p ≤ L
  · exact Or.inr h0
  have he : n ≤ 41 := by
    by_contra! he
    have hc := Nat.mul_le_mul_right (2*L-q) (show 42 ≤ n by omega)
    omega
  exact Or.inl (by omega)

end TwoGrids

#print axioms TwoGrids.read_apply
#print axioms TwoGrids.read_injective
#print axioms TwoGrids.transpose_surjective
#print axioms TwoGrids.transpose_kernel
#print axioms TwoGrids.signed_power
#print axioms TwoGrids.orthogonality
#print axioms TwoGrids.two_grids
#print axioms TwoGrids.root_test
#print axioms TwoGrids.polynomial_form
#print axioms TwoGrids.shared_split
#print axioms TwoGrids.shared_step
#print axioms TwoGrids.link_bound
#print axioms TwoGrids.link_eval
#print axioms TwoGrids.link_degree
#print axioms TwoGrids.factor_induction
#print axioms TwoGrids.rounding
#print axioms TwoGrids.slot_count
#print axioms TwoGrids.bad_positions
#print axioms TwoGrids.interpolation_budget
#print axioms TwoGrids.degree_budget
#print axioms TwoGrids.impossible_marks
#print axioms TwoGrids.window_support
#print axioms TwoGrids.density
#print axioms TwoGrids.distance_coefficient
#print axioms TwoGrids.smooth_error
#print axioms TwoGrids.angle_bound
#print axioms TwoGrids.diameter_fraction
#print axioms TwoGrids.diameter_polynomial
#print axioms TwoGrids.correction_cost
#print axioms TwoGrids.refine_diameter
#print axioms TwoGrids.higher_width
#print axioms TwoGrids.occupancy
#print axioms TwoGrids.bounded_order
