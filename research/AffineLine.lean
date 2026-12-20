import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Selected finite arguments from Affine-Line.tex. The support bound
   doubles over an arbitrary finite real array. The argument relating
   it to observations, the spectral analysis and the full identification
   and sharpness statements are on paper. -/
namespace AffineLine

section Tensor

abbrev Op (I : Type*) := (I → ℝ) → (I → ℝ)
variable {I : Type*} [Fintype I]

noncomputable def wt (x : I → ℝ) : ℕ := ∑ i, if x i = 0 then 0 else 1

theorem wt_zero : wt (0 : I → ℝ) = 0 := by simp [wt]

theorem wt_scale {a : ℝ} (ha : a ≠ 0) (x : I → ℝ) :
    wt (fun i => a * x i) = wt x := by simp [wt, ha]

theorem wt_pos {x : I → ℝ} (hx : x ≠ 0) : 1 ≤ wt x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have h := Finset.single_le_sum (s := (Finset.univ : Finset I))
    (f := fun j => if x j = 0 then 0 else (1 : ℕ)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  simpa [wt,hi] using h

def slice (x : Bool × I → ℝ) (b : Bool) := fun i => x (b,i)

theorem wt_split (x : Bool × I → ℝ) :
    wt x = wt (slice x true) + wt (slice x false) := by
  rw [wt, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem wt_proj (x y z : I → ℝ) (h : ∀ i, y i = 0 → z i = 0 → x i = 0) :
    wt x ≤ wt y + wt z := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hy : y i = 0
  · by_cases hz : z i = 0
    · simp [hy,hz,h i hy hz]
    · simp [hy,hz]
      split <;> omega
  · simp only [ite_eq_right hy]
    split <;> omega

def Step (T : Op I) (a b c d : ℝ) : Op (Bool × I) := fun x p =>
  let y := T (slice x true) p.2
  let z := T (slice x false) p.2
  if p.1 then a*y+b*z else c*y+d*z

def Bound (T : Op I) (n : ℕ) :=
  T 0 = 0 ∧ ∀ x : I → ℝ, x ≠ 0 → n ≤ wt x * wt (T x)

theorem base : Bound (id : Op Unit) 1 := by
  refine ⟨rfl, fun x hx => ?_⟩
  exact Nat.mul_pos (wt_pos hx) (wt_pos hx)

theorem linear_zero {a b c d y z : ℝ} (hd : a*d-b*c ≠ 0)
    (h1 : a*y+b*z = 0) (h2 : c*y+d*z = 0) : y = 0 ∧ z = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by
      linear_combination d*h1 - b*h2)).resolve_left hd
  · apply (mul_eq_zero.mp (show (a*d-b*c)*z = 0 by
      linear_combination a*h2 - c*h1)).resolve_left hd

theorem project (T : Op I) {a b c d : ℝ} (hd : a*d-b*c ≠ 0)
    (x : Bool × I → ℝ) (s : Bool) :
    wt (T (slice x s)) ≤ wt (Step T a b c d x) := by
  rw [wt_split]
  apply wt_proj
  intro i h1 h2
  have h : T (slice x true) i = 0 ∧ T (slice x false) i = 0 :=
    linear_zero hd h1 h2
  cases s
  · exact h.2
  · exact h.1

theorem double {T : Op I} {n : ℕ} (ht : Bound T n)
    {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hdet : a*d-b*c ≠ 0) : Bound (Step T a b c d) (2*n) := by
  constructor
  · funext i
    have h : ∀ s, slice (0 : Bool × I → ℝ) s = 0 := fun _ => rfl
    simp [Step,h,ht.1]
  intro x hx
  have hn : slice x true ≠ 0 ∨ slice x false ≠ 0 := by
    by_contra! hh
    apply hx
    funext ⟨s,i⟩
    cases s
    · exact congrFun hh.2 i
    · exact congrFun hh.1 i
  rw [wt_split x]
  by_cases hs : slice x true = 0
  · have he : wt (Step T a b c d x) =
        wt (T (slice x false)) + wt (T (slice x false)) := by
      rw [wt_split]
      have h1 : slice (Step T a b c d x) true = fun i => b * T (slice x false) i := by
        funext i
        change a * T (slice x true) i + b * T (slice x false) i = _
        rw [hs, ht.1]
        simp
      have h2 : slice (Step T a b c d x) false = fun i => d * T (slice x false) i := by
        funext i
        change c * T (slice x true) i + d * T (slice x false) i = _
        rw [hs, ht.1]
        simp
      rw [h1,h2,wt_scale hb,wt_scale hd]
    rw [hs, wt_zero, zero_add, he, Nat.mul_add]
    have h := ht.2 _ (hn.resolve_left (not_not.mpr hs))
    omega
  by_cases hu : slice x false = 0
  · have he : wt (Step T a b c d x) =
        wt (T (slice x true)) + wt (T (slice x true)) := by
      rw [wt_split]
      have h1 : slice (Step T a b c d x) true = fun i => a * T (slice x true) i := by
        funext i
        change a * T (slice x true) i + b * T (slice x false) i = _
        rw [hu,ht.1]
        simp
      have h2 : slice (Step T a b c d x) false = fun i => c * T (slice x true) i := by
        funext i
        change c * T (slice x true) i + d * T (slice x false) i = _
        rw [hu,ht.1]
        simp
      rw [h1,h2,wt_scale ha,wt_scale hc]
    rw [hu, wt_zero, add_zero, he, Nat.mul_add]
    have h := ht.2 _ hs
    omega
  rw [Nat.add_mul, two_mul]
  exact Nat.add_le_add
    ((ht.2 _ hs).trans (Nat.mul_le_mul_left _ (project T hdet x true)))
    ((ht.2 _ hu).trans (Nat.mul_le_mul_left _ (project T hdet x false)))

end Tensor


inductive TensorMap : {I : Type} → [Fintype I] → Op I → ℕ → Prop where
  | atom : TensorMap (id : Op Unit) 0
  | step {I : Type} [Fintype I] {T : Op I} {k : ℕ} {a b c d : ℝ}
      (p : TensorMap T k) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
      (hdet : a*d-b*c ≠ 0) : TensorMap (Step T a b c d) (k+1)

theorem uncertainty {I : Type} [Fintype I] {T : Op I} {k : ℕ} (h : TensorMap T k) :
    Bound T (2^k) := by
  induction h with
  | atom => exact base
  | step _ ha hb hc hd hdet ih =>
    rw [pow_succ']
    exact double ih ha hb hc hd hdet

theorem sparse {I : Type} [Fintype I] {T : Op I} {k m n : ℕ} (h : TensorMap T k)
    (hc : (m+n)^2 < 2^k) (x y : I → ℝ) (hx : wt x ≤ m+n) (hy : wt y ≤ m+n)
    (he : T x + y = 0) : x = 0 ∧ y = 0 := by
  have hp := uncertainty h
  have hz : x = 0 := by
    by_contra hn
    have ht : wt (T x) ≤ m+n := by
      rw [eq_neg_of_add_eq_zero_left he]
      simpa [wt] using hy
    apply Nat.not_lt_of_ge (hp.2 _ hn)
    rw [sq] at hc
    exact (Nat.mul_le_mul hx ht).trans_lt hc
  rw [hz,hp.1,zero_add] at he
  exact ⟨hz,he⟩

theorem exponential {m n : ℕ} (hm : 6 ≤ m) (hn : n < m) :
    (m+n)^2 < 2^(m+1) := by
  suffices h : (2*(m-1)+1)^2 < 2^(m+1) by
    exact (Nat.pow_le_pow_left (by omega : m+n ≤ 2*(m-1)+1) 2).trans_lt h
  clear hn
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 (m+1), Nat.add_sub_cancel]
    have he : m - 1 + 1 = m := by omega
    have he' : m-6+6=m := by omega
    nlinarith [Nat.zero_le ((m-6)^2)]


section FiniteAlgebra

theorem sign_product (a b c d : ℝ) :
    (a-c)*(a-d)*((b-c)*(b-d)) = (c-a)*(c-b)*((d-a)*(d-b)) := by ring

theorem same_sign {u v x y t w : ℝ} (ht : t ≠ 0) (hw : w ≠ 0)
    (hu : 0 < t*u) (hv : 0 < t*v) (he : u*v = x*y) : 0 < (w*x)*(w*y) := by
  have h : 0 < t^2*(u*v) := by
    rw [show t^2*(u*v) = (t*u)*(t*v) by ring]
    exact mul_pos hu hv
  have huv := pos_of_mul_pos_right h (sq_pos_of_ne_zero ht).le
  rw [show w*x*(w*y) = w^2*(x*y) by ring, ← he]
  exact mul_pos (sq_pos_of_ne_zero hw) huv

theorem antipodes {u v a b c d : ℝ}
    (hu : u*(a-b) ≠ 0) (h : u*(a-b)+v*(c-d)=0)
    (h2 : u*(a^2-b^2)+v*(c^2-d^2)=0) : a+b=c+d := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show u*(a-b)*(a+b-(c+d)) = 0 by
    linear_combination h2 - (c+d)*h)).resolve_left hu

theorem repeated {t r c d m n : ℝ} (ht : t+2*c = m)
    (hr : r+2*d = n) (h : t=r) (hm : m=n) : c = d := by linarith

theorem parity {a b c d m n : ℝ} (hb : b ≠ 0)
    (hm : m=n) (ht : a*m+b*c=a*n+b*d) : c=d := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show b*(c-d)=0 by linear_combination ht-a*hm)).resolve_left hb

theorem quantized {a b x gc L : ℝ} {k : ℤ}
    (hg : 0 < gc) (hl : gc < L) (hk : gc*(a-b)=k)
    (ha : 0 ≤ L*a+x) (ha' : L*a+x ≤ 1)
    (hb : 0 ≤ L*b+x) (hb' : L*b+x ≤ 1) : a = b := by
  by_cases h : k=0
  · rw [h,Int.cast_zero] at hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hg.ne')
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  rw [← hk,abs_mul,abs_of_pos hg] at h1
  have hpos : 0 < |a-b| := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h1) hg.le
  have hh := h1.trans_lt (mul_lt_mul_of_pos_right hl hpos)
  rcases le_total b a with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hh
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hh
    linarith

end FiniteAlgebra


section Small

theorem feasible {m n : ℕ} (hm : m ≤ 5) (hn : n < m) (h : m < 2*n) :
    (m=3 ∧ n=2) ∨ (m=4 ∧ n=3) ∨ (m=5 ∧ n=3) ∨ (m=5 ∧ n=4) := by omega

theorem small_multiple {s x : ℤ} (hs : -s < x) (he : x < s) (hd : s ∣ x) :
    x = 0 := by
  have h := Nat.eq_zero_of_dvd_of_lt (Int.natAbs_dvd_natAbs.mpr hd)
    (by omega : x.natAbs < s.natAbs)
  omega

theorem odd_lags {s t x y : ℤ} (hc : IsCoprime s t)
    (hs : -s < x) (he : x < s) (h : t*x = s*y) : x=0 ∧ y=0 := by
  have hx := small_multiple hs he (hc.dvd_of_dvd_mul_left (show s ∣ t*x from ⟨y,h⟩))
  rw [hx,mul_zero] at h
  exact ⟨hx,(mul_eq_zero.mp h.symm).resolve_left (by omega)⟩

theorem odd_range {s r u x y : ℤ} (hs : s = 2*r+1)
    (hx : -u ≤ x ∧ x ≤ u) (hx' : -(s-u) ≤ x ∧ x ≤ s-u)
    (hy : -u ≤ y ∧ y ≤ u) (hy' : -(s-u) ≤ y ∧ y ≤ s-u) :
    -s < x+y ∧ x+y < s := by omega

theorem constant_word {s u w : ℤ} (hs : Prime s) (ho : ¬s ∣ 2)
    (hu : 0 ≤ u ∧ u ≤ s) (hw : 0 ≤ w ∧ w ≤ s)
    (hd : s ∣ 2*u*w) : (u=0 ∨ u=s) ∨ (w=0 ∨ w=s) := by
  rw [hs.dvd_mul,hs.dvd_mul] at hd
  rcases hd with ((hh | h) | h)
  · exact (ho hh).elim
  · left
    by_cases he : u=s
    · exact Or.inr he
    · exact Or.inl (small_multiple (by omega) (by omega) h)
  · right
    by_cases he : w=s
    · exact Or.inr he
    · exact Or.inl (small_multiple (by omega) (by omega) h)

theorem cleared {s t A B C Ah Bh Ch k : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : k*(t*C-s*B)=A*s)
    (he : k^2*((s*Ch-C^2)/s^2-(t*Bh-B^2)/t^2)=(t*Ah-A^2)/t^2) :
    A^2*(t^2*(s*Ch-C^2)-s^2*(t*Bh-B^2)) = (t*C-s*B)^2*(t*Ah-A^2) := by
  field_simp at he
  have h2 := congrArg (fun z => z^2) h
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  linear_combination
    (t*C-s*B)^2*he - (t^2*(s*Ch-C^2)-s^2*(t*Bh-B^2))*h2

theorem prime_lag {s t A B C Ah Bh Ch : ℤ} (hs : Prime s)
    (ht : ¬s ∣ t) (hc : 0 < C ∧ C < s)
    (h : A^2*(t^2*(s*Ch-C^2)-s^2*(t*Bh-B^2)) = (t*C-s*B)^2*(t*Ah-A^2)) :
    s ∣ Ah := by
  have hd : s ∣ t^3*C^2*Ah := by
    refine ⟨A^2*(t^2*Ch-s*t*Bh+2*s*B^2-2*B*t*C)+2*B*t^2*C*Ah-s*B^2*t*Ah, ?_⟩
    linear_combination -h
  rw [hs.dvd_mul,hs.dvd_mul] at hd
  rcases hd with ((h1|h2)|h3)
  · exact (ht (hs.dvd_of_dvd_pow h1)).elim
  · exact (not_le.mpr hc.2 (Int.le_of_dvd hc.1 (hs.dvd_of_dvd_pow h2))).elim
  · exact h3

theorem lag_zero {s t A Ah : ℤ} (hs : 1 < s) (ht : t ≤ s+1) (ha : 2*A ≤ t)
    (hu : 0 ≤ Ah ∧ Ah ≤ A) (hd : s ∣ Ah) : Ah = 0 :=
  small_multiple (by omega) (by omega) hd

theorem one_even {A : ℤ} (ha : 0 < A) (hz : A*(A-1)=0) : A=1 := by
  rw [mul_eq_zero] at hz
  omega

theorem half_odd {t B : ℤ} (hb : 0 < B ∧ B < t)
    (hd : t ∣ 2*B) : t = 2*B := by
  have h : t ∣ 2*B-t := dvd_sub hd (dvd_refl _)
  have := small_multiple (by omega) (by omega) h
  omega

theorem four_case {B B1 B2 B3 : ℤ}
    (hb : 4 = 2*B) (h1 : B1=B2) (h2 : B1=B3)
    (he : B1+B2+B3=B*(B-1)) : False := by
  have : B=2 := by omega
  subst B
  omega

theorem two_case (k : ℝ)
    (h : k^2*((-1)/9-(-1)/4) = (-1)/4) : False := by
  nlinarith [sq_nonneg k]

end Small

end AffineLine

#print axioms AffineLine.wt_zero
#print axioms AffineLine.wt_scale
#print axioms AffineLine.wt_pos
#print axioms AffineLine.wt_split
#print axioms AffineLine.wt_proj
#print axioms AffineLine.base
#print axioms AffineLine.linear_zero
#print axioms AffineLine.project
#print axioms AffineLine.double
#print axioms AffineLine.uncertainty
#print axioms AffineLine.sparse
#print axioms AffineLine.exponential
#print axioms AffineLine.sign_product
#print axioms AffineLine.same_sign
#print axioms AffineLine.antipodes
#print axioms AffineLine.repeated
#print axioms AffineLine.parity
#print axioms AffineLine.quantized
#print axioms AffineLine.feasible
#print axioms AffineLine.small_multiple
#print axioms AffineLine.odd_lags
#print axioms AffineLine.odd_range
#print axioms AffineLine.constant_word
#print axioms AffineLine.cleared
#print axioms AffineLine.prime_lag
#print axioms AffineLine.lag_zero
#print axioms AffineLine.one_even
#print axioms AffineLine.half_odd
#print axioms AffineLine.four_case
#print axioms AffineLine.two_case
