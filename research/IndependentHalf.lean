import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Selected results from Independent-Half.tex. The finite lag criterion
   and product cancellation are over finite additive groups. The existence
   proof for the continuous-time models, including the pole certificate
   and the stopping argument, is on paper. -/
namespace IndependentHalf


section Cover

variable {I J : Type*} [AddCommGroup I] [Fintype I]

def Covers (s : J → I) : Prop :=
  (∃ a b, a ≠ b ∧ s a = s b) ∨ ∀ h : I, h ≠ 0 → ∃ a b, s a - s b = h

def corr (x : I → ℝ) (h : I) := ∑ i, x i * x (i+h)

theorem sum_corr (x : I → ℝ) :
    ∑ h, corr x h = (∑ i, x i)^2 := by
  unfold corr
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  exact congrArg (fun a => x i*a) (Equiv.sum_comp (Equiv.addLeft i) x)

theorem reverse (x : I → ℝ) (h : I) : corr x (-h) = corr x h := by
  unfold corr
  have he := Equiv.sum_comp (Equiv.addRight h) (fun i => x i * x (i + -h))
  simpa [mul_comm] using he.symm

theorem vanishing (x : I → ℝ) (h : corr x 0 = 0) : x = 0 := by
  unfold corr at h
  simp only [add_zero] at h
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _)).mp h
  exact funext fun i => mul_self_eq_zero.mp (he i (Finset.mem_univ _))

theorem sufficient (s : J → I) (hs : Covers s) (x : I → ℝ)
    (hx : ∑ i, x i = 0) (hp : ∀ a b, a ≠ b → corr x (s a - s b) = 0) : x = 0 := by
  apply vanishing
  rcases hs with ⟨a,b,hab,he⟩ | hc
  · simpa [he] using hp a b hab
  · have hz : ∀ h, h ≠ 0 → corr x h = 0 := by
      intro h hh
      obtain ⟨a,b,he⟩ := hc h hh
      rw [← he]
      exact hp _ _ (fun e => hh (by rw [← he,e,sub_self]))
    have he := sum_corr x
    rw [hx, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun i _ hi => hz i hi)] at he
    exact he

variable [DecidableEq I]

def defect (h i : I) : ℝ :=
  (if i = h then 1 else 0) - (if i = 0 then 1 else 0)

theorem pair_sum (h : I) (f : I → ℝ) :
    ∑ i, defect h i * f i = f h - f 0 := by
  simp [defect,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem defect_centered (h : I) : ∑ i, defect h i = 0 := by
  simpa using pair_sum h (fun _ => 1)

omit [Fintype I] in
theorem defect_nonzero (h : I) (hh : h ≠ 0) : defect h ≠ 0 := by
  intro he
  have := congrFun he h
  simp [defect, hh] at this

theorem lag (h k : I) : corr (defect h) k = defect h (h+k) - defect h k := by
  unfold corr
  simpa using pair_sum h (fun i => defect h (i+k))

theorem first_visible (h : I) (hh : h ≠ 0) :
    corr (defect h) h = if h+h=0 then -2 else -1 := by
  rw [lag]
  have hn : h+h ≠ h := by
    intro he
    exact hh (add_left_cancel (he.trans (add_zero h).symm))
  split <;> simp only [defect, ite_eq_right hn, ite_eq_right hh] <;>
    split <;> first | contradiction | norm_num

omit [Fintype I] [DecidableEq I] in
theorem missed (s : J → I) (hs : ¬ Covers s) :
    Function.Injective s ∧ ∃ h : I, h ≠ 0 ∧ ∀ a b, s a - s b ≠ h := by
  unfold Covers at hs
  push Not at hs
  exact ⟨fun a b he => by by_contra hn; exact hs.1 a b hn he, hs.2⟩

theorem missed_corr (s : J → I) (hs : Function.Injective s) (h : I)
    (hh : ∀ a b, s a - s b ≠ h) (a b : J) (hab : a ≠ b) :
    corr (defect h) (s a - s b) = 0 := by
  rw [lag]
  have hk := sub_ne_zero.mpr (hs.ne hab)
  have hm : h+(s a-s b) ≠ h := by
    intro he
    exact hk (add_left_cancel (he.trans (add_zero h).symm))
  have hn : h+(s a-s b) ≠ 0 := by
    intro he
    exact hh b a (by rw [← neg_sub]; exact (eq_neg_of_add_eq_zero_left he).symm)
  simp [defect, hm, hn, hk, hh a b]

/-- The complete finite criterion for vanishing tested correlations. -/
theorem lag_criterion (s : J → I) :
    Covers s ↔ ∀ x : I → ℝ, ∑ i, x i = 0 →
                 (∀ a b, a ≠ b → corr x (s a-s b) = 0) → x = 0 := by
  refine ⟨sufficient s,?_⟩
  intro hc
  by_contra hn
  obtain ⟨hs,h,hh,hm⟩ := missed s hn
  exact defect_nonzero h hh (hc (defect h) (defect_centered _) (missed_corr s hs h hm))


omit [Fintype I] in
theorem active (h i : I) (hi : defect h i ≠ 0) : i=0 ∨ i=h := by
  by_contra! hn
  exact hi (by simp [defect,hn])

omit [Fintype I] in
theorem at_most_one (s : J → I) (hs : Function.Injective s) (h i : I)
    (hh : ∀ a b, s a - s b ≠ h) (a b : J)
    (ha : defect h (i+s a) ≠ 0) (hb : defect h (i+s b) ≠ 0) : a = b := by
  have pair : ∀ a b, i+s a = 0 → i+s b = h → False := by
    intro j k h₁ h₂
    apply hh k j
    rw [eq_neg_of_add_eq_zero_left h₁] at h₂
    rw [← h₂, sub_eq_add_neg, add_comm]
  rcases active _ _ ha with he | he <;> rcases active _ _ hb with hf | hf
  · exact hs (add_left_cancel (he.trans hf.symm))
  · exact False.elim (pair _ _ he hf)
  · exact False.elim (pair _ _ hf he)
  · exact hs (add_left_cancel (he.trans hf.symm))

variable [Fintype J] [DecidableEq J]

theorem one_correction (B D v : J → ℝ)
    (hu : ∀ a b, v a ≠ 0 → v b ≠ 0 → a = b) :
    ∏ j, (B j+D j*v j) =
      (∏ j, B j) + ∑ j, v j * (D j * ∏ k ∈ Finset.univ.erase j, B k) := by
  by_cases hv : ∀ j, v j = 0
  · simp [hv]
  push Not at hv
  obtain ⟨j,hj⟩ := hv
  have he (k : J) (hk : k ≠ j) : v k = 0 := by
    by_contra hn
    exact hk (hu k j hn hj)
  have hp : (∏ k ∈ Finset.univ.erase j, (B k+D k*v k)) =
      ∏ k ∈ Finset.univ.erase j, B k := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [he k (Finset.mem_erase.mp hk).1]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [← Finset.mul_prod_erase _ (fun k => B k+D k*v k) (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ B (Finset.mem_univ j),hp]
    ring
  · intro k _ hk
    simp [he k hk]

/-- Equality at all separate arguments for an arbitrary uncovered
    selection of turn indices. The sums are left unnormalized. -/
theorem hidden_product (s : J → I) (hs : Function.Injective s) (h : I)
    (hh : ∀ a b, s a - s b ≠ h) (B D : J → ℝ) :
    ∑ i, ∏ j, (B j+D j*defect h (i+s j)) = ∑ _ : I, ∏ j, B j := by
  have hp (i : I) := one_correction B D (fun j => defect h (i+s j))
    (at_most_one s hs h i hh)
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j =>
     defect h (i+s j) * (D j * ∏ k ∈ Finset.univ.erase j, B k))]
  have he (j : J) : ∑ i, defect h (i+s j) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (s j)) (defect h)).trans (defect_centered h)
  simp_rw [← Finset.sum_mul, he, zero_mul, Finset.sum_const_zero, add_zero]

end Cover


section Cycles

def window (p L : ℕ) (j : Fin L) : ZMod p := j.val

variable {p L : ℕ} [NeZero p]

theorem cover_half (hL : p/2 < L) : Covers (window p L) := by
  right
  intro h _
  let z : Fin L := ⟨0, by omega⟩
  have hz : window p L z = 0 := by simp [window,z]
  by_cases hh : h.val < L
  · refine ⟨⟨h.val,hh⟩, z, ?_⟩
    rw [hz, sub_zero]
    exact ZMod.natCast_zmod_val _
  · have ht := h.val_lt
    refine ⟨z, ⟨p-h.val,by omega⟩,?_⟩
    rw [hz, zero_sub]
    change -((p-h.val:ℕ) : ZMod p) = h
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

omit [NeZero p] in
theorem no_cover_half (hp : 2 ≤ p) (hL : L ≤ p/2) :
    ¬ Covers (window p L) := by
  have val (j : Fin L) : (window p L j).val = j.val :=
    ZMod.val_natCast_of_lt (by omega)
  rintro (⟨a,b,hab,he⟩ | hall)
  · apply hab
    exact Fin.ext (by rw [← val a,he,val b])
  · have hh : ((p/2:ℕ) : ZMod p) ≠ 0 := by
      intro he
      have ht := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at ht
      omega
    obtain ⟨a,b,he⟩ := hall _ hh
    rw [sub_eq_iff_eq_add] at he
    have ht := congrArg ZMod.val he
    rw [val a] at ht
    change a.val = (((p/2:ℕ) : ZMod p)+(b.val:ZMod p)).val at ht
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at ht
    omega

/-- The sharp consecutive threshold for the finite test in (3). -/
theorem sharp_half (hp : 2 ≤ p) :
    (∀ x : ZMod p → ℝ, ∑ i, x i = 0 →
      (∀ a b, a ≠ b → corr x (window p L a-window p L b) = 0) → x = 0) ↔ p/2 < L := by
  rw [← lag_criterion]
  exact ⟨fun hs => lt_of_not_ge (fun h => no_cover_half hp h hs), cover_half⟩

omit [NeZero p] in
theorem half_antipode (hp : 2 ≤ p) :
    ((p/2:ℕ) : ZMod p) + ((p/2:ℕ) : ZMod p) = 0 ↔ p%2 = 0 := by
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have := Nat.le_of_dvd (show 0 < p/2+p/2 by omega) h
    omega
  · intro h
    rw [show p/2+p/2 = p by omega]
end Cycles

section Variance

theorem near_zero {I : Type*} [AddCommGroup I] [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : ∑ i, x i = 0) (ε : ℝ)
    (he : ∀ h, h ≠ 0 → -ε ≤ corr x h) :
    corr x 0 ≤ ((Fintype.card I : ℝ)-1)*ε := by
  have h₀ : ∑ h, corr x h = 0 := by rw [sum_corr,hx]; norm_num
  have h₁ := Finset.sum_erase_add Finset.univ (corr x) (Finset.mem_univ 0)
  have h₂ : ∑ _ ∈ (Finset.univ : Finset I).erase 0, (-ε) ≤
      ∑ h ∈ Finset.univ.erase 0, corr x h :=
    Finset.sum_le_sum fun i hi => he i (Finset.mem_erase.mp hi).1
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos), Nat.cast_one] at h₂
  linarith

theorem reference_variance (a u : ℝ) (ha : a ≠ 1) :
    ((u-1)/(a-1))*(a-u)^2+(1-(u-1)/(a-1))*(1-u)^2 = (u-1)*(a-u) := by
  field_simp [sub_ne_zero.mpr ha]
  ring

theorem quadratic_compare (a b c u V W : ℝ) (ha : a ≤ 0) (hw : W ≤ V) :
    a*(u^2+V)+b*u+c ≤ a*(u^2+W)+b*u+c := by
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonpos_left
    (add_le_add_right hw _) ha) _) _

end Variance


section Links

theorem split (x s b : ℝ) (h : s+b ≠ 0) :
    let D := (b-1)*x^2*(1-x)/(s+b)
    x^3-D = x^2*((s+2*b-1)*x-b+1)/(s+b) ∧
    x^3+D = x^2*((s+1)*x+b-1)/(s+b) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem strict_split (x s b : ℝ) (hx : 0 < x) (hx' : x < 1) (hb : 1 < b)
    (hs : 0 ≤ s) : 0 < (b-1)*x^2*(1-x)/(s+b) := by
  have := sub_pos.mpr hb
  have := sub_pos.mpr hx'
  positivity

theorem cubic (x c T : ℝ) (h : x^2-T*x+c=0) :
    x^3 = (T^2-c)*x-c*T := by
  linear_combination (x+T)*h

theorem conjugate_product (x c T a d : ℝ) (h : x^2-T*x+c=0) :
    (a+d*x)*(a+d*(T-x)) = a^2+T*a*d+c*d^2 := by
  linear_combination -(d^2)*h

/-- Cancellation at the junction of any allowed pair of links.
    The passage equations have been multiplied by the outgoing value. -/
theorem junction (x T a d b e w v r t : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) (hr : r ≠ 0)
    (hn : w*((b+e*x)*(b+e*(T-x))) = t*v) :
    w*((a/d+T/2)+(b/e+T/2))*(b+e*x) =
      (r*w/d)/r*(a+d*x)*(b+e*x)+t*v/e := by
  rw [← hn]
  field_simp
  ring

theorem diagonal_budget (u d T c w v r : ℝ) (hd : d ≠ 0)
    (hn : w*(u^2+T*u*d+c*d^2) = r*v) :
    let M := u/d+T/2
    (w*M)*(v*M)-r*(v/d)^2 = w*v*(T^2-4*c)/4 := by
  dsimp
  field_simp
  linear_combination 16*v*hn

theorem residue_signs (u v r w : ℝ) (hu : 0 < u) (hv : v ≠ 0)
    (hr : r*w = v^2) (hw : w = -u*v) (hs : v < 0) :
    0 < w ∧ 0 < r := by
  have hw' : 0 < w := hw.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hu) hs
  exact ⟨hw', pos_of_mul_pos_left (hr.symm ▸ sq_pos_of_ne_zero hv) hw'.le⟩

theorem allocate (v t l r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (he : t*t*r = l) (hv : v^2 ≤ l*r) :
    |v| * t ≤ l ∧ |v| / t ≤ r := by
  have h : |v| ≤ t*r := by
    have h1 : (t*r)^2 = l*r := by rw [← he]; ring
    have h2 : |v|^2 ≤ (t*r)^2 := by rw [sq_abs,h1]; exact hv
    exact le_of_sq_le_sq h2 (mul_pos ht hr).le
  refine ⟨?_,(div_le_iff₀ ht).mpr (by rwa [mul_comm r t])⟩
  rw [← he]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h ht.le

theorem path_determinant (l m t r s z : ℝ) (hz : z^2 = t*r) :
    (s*(t+r)+l*t+m*r)*(s*(t+r)+l*r+m*t)-((l-m)*z)^2 =
      (t+r)^2*(s+l)*(s+m) := by
  linear_combination -(l-m)^2*hz

theorem path_cross (l m s t r z p q v : ℝ)
    (he : p*q*z=v*(t+r)) (ht : t+r ≠ 0)
    (hl : s+l ≠ 0) (hm : s+m ≠ 0) :
    p*q*(m-l)*z/((t+r)*(s+l)*(s+m)) = v/(s+l)-v/(s+m) := by
  field_simp
  linear_combination (m-l)*he

theorem path_left (l m s t r p v : ℝ)
    (hp : p^2=v*(t+r)) (ht : t+r ≠ 0)
    (hl : s+l ≠ 0) (hm : s+m ≠ 0) :
    p^2*(s*(t+r)+l*r+m*t)/((t+r)*(s+l)*(s+m)) =
      v*t/(s+l)+v*r/(s+m) := by
  rw [hp]
  field_simp
  ring

theorem path_ratio (p q z h k a : ℝ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0)
    (hh : h ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    (p*h)/(p/h)*(z*k/h)/(z*h/k)*(q*a/k)/(q*k/a) = a^2 := by field_simp

theorem route_gap (p : ℕ) (hp : 2 ≤ p) :
    let c := (21:ℝ)/10
    let b := (11:ℝ)/10
    (c^3)^p*440 = (2*c^2)*(2*b*c^2)*(c^3)^(p-2)*441 := by
  dsimp
  rw [show p = (p-2)+2 by omega, pow_add, Nat.add_sub_cancel]
  ring

theorem phase_bound (m n p : ℕ) (hn : n ≤ 6) (hm : m ≤ n-1) :
    p*(1+2*m+4) ≤ 15*p := by
  rw [mul_comm 15]
  exact Nat.mul_le_mul_left _ (by omega)

end Links

end IndependentHalf

#print axioms IndependentHalf.sum_corr
#print axioms IndependentHalf.reverse
#print axioms IndependentHalf.vanishing
#print axioms IndependentHalf.sufficient
#print axioms IndependentHalf.pair_sum
#print axioms IndependentHalf.defect_centered
#print axioms IndependentHalf.defect_nonzero
#print axioms IndependentHalf.lag
#print axioms IndependentHalf.first_visible
#print axioms IndependentHalf.missed
#print axioms IndependentHalf.missed_corr
#print axioms IndependentHalf.lag_criterion
#print axioms IndependentHalf.active
#print axioms IndependentHalf.at_most_one
#print axioms IndependentHalf.one_correction
#print axioms IndependentHalf.hidden_product
#print axioms IndependentHalf.cover_half
#print axioms IndependentHalf.no_cover_half
#print axioms IndependentHalf.sharp_half
#print axioms IndependentHalf.half_antipode
#print axioms IndependentHalf.near_zero
#print axioms IndependentHalf.reference_variance
#print axioms IndependentHalf.quadratic_compare
#print axioms IndependentHalf.split
#print axioms IndependentHalf.strict_split
#print axioms IndependentHalf.cubic
#print axioms IndependentHalf.conjugate_product
#print axioms IndependentHalf.junction
#print axioms IndependentHalf.diagonal_budget
#print axioms IndependentHalf.residue_signs
#print axioms IndependentHalf.allocate
#print axioms IndependentHalf.path_determinant
#print axioms IndependentHalf.path_cross
#print axioms IndependentHalf.path_left
#print axioms IndependentHalf.path_ratio
#print axioms IndependentHalf.route_gap
#print axioms IndependentHalf.phase_bound
