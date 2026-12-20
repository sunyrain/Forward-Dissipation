import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Finite steps in Paired-Axes.tex. The Hamming bound, comparison with an
   endpoint and rank-increment obstruction are independent lemmas. The
   assembly into the cyclic-window theorem is in the paper. -/
namespace PairedAxes

section Signs

theorem two_weights {K : Type*} [Field K] {a b u v : K}
    (ha : a ≠ 0) (hu : u ≠ 0) (huv : u ≠ v) (h : a*u+b*v=0) :
    a*u^2+b*v^2 ≠ 0 := by
  intro he
  have hp : a*u*(u-v)=0 := by linear_combination he - v*h
  exact mul_ne_zero (mul_ne_zero ha hu) (sub_ne_zero.mpr huv) hp

theorem opposite_diagonal {a b x y z : ℝ} (h : x*y<0)
    (h₁ : a*x+b*z=0) (h₂ : b*y+a*z=0) : a=0 ∧ b=0 := by
  have he : (a*x)^2 - b^2*(x*y)=0 := by
    linear_combination (a*x)*h₁ - (b*x)*h₂
  have hn : b^2*(x*y)≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
  have hu : a*x=0 := eq_zero_of_pow_eq_zero (show (a*x)^2=0 by linarith [sq_nonneg (a*x)])
  have hx := (mul_ne_zero_iff.mp h.ne).1
  have ha := (mul_eq_zero.mp hu).resolve_right hx
  rw [ha] at h₂
  have hy := (mul_ne_zero_iff.mp h.ne).2
  exact ⟨ha,(mul_eq_zero.mp (show b*y=0 by simpa using h₂)).resolve_right hy⟩

theorem axis_square {K : Type*} [Field K] (a b : K) (hb : b≠0) :
    a+b*(-a/b)^2=a*(a+b)/b := by field_simp; ring

end Signs

section Lift

theorem power_bound {p : ℕ} (hp : 2≤p) (l : ℕ) : 2*l≤p^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (p^l) hp
    by_cases h0 : l=0
    · simp [h0]
      exact hp
    omega

theorem copy_bound {p d l : ℕ} (hp : 2≤p) (hd : 0<d) (h : p^l ∣ d) :
    l ≤ d/2 := by
  have := (power_bound hp l).trans (Nat.le_of_dvd hd h)
  omega

theorem block_length {d t N m : ℕ} (h : d*t=N) (hm : N≤2*m+1) :
    (d/2)*t ≤ m := by
  have hx := Nat.mul_le_mul_right t (show 2*(d/2)≤d by omega)
  rw [Nat.mul_assoc, h] at hx
  omega

theorem product_error {R : Type*} [CommRing R] (p : R) (l : ℕ) (a b c : R)
    (ha : p^l ∣ a) (hb : p ∣ b-c) : p^(l+1) ∣ a*b-a*c := by
  rw [pow_succ, ← mul_sub]
  exact mul_dvd_mul ha hb

theorem sum_coefficient {R I : Type*} [CommRing R] [Fintype I]
    (p : R) (l : ℕ) (w : I → R) (hw : ∀ i, p^(l+1) ∣ w i)
    (d : R) (hd : ∑ i, w i=d) : p^(l+1) ∣ d := by
  rw [← hd]
  exact Finset.dvd_sum fun i _ => hw i

theorem isolate_endpoint {R : Type*} [CommRing R] (p : R) (l : ℕ)
    (a b c : R) (ht : p^(l+1) ∣ a+b) (he : p^(l+1) ∣ c)
    (hd : p^(l+1) ∣ c-b) : p^(l+1) ∣ a := by
  have hs := dvd_sub ht (dvd_sub he hd)
  simpa using hs

variable {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]

def edits (x y : I → J) : Finset I := Finset.univ.filter (fun i => x i ≠ y i)

theorem edit_triangle (x y c : I → J) :
    (edits x y).card+(edits x c ∩ edits y c).card ≤
    (edits x c).card+(edits y c).card := by
  have h : edits x y ⊆ edits x c ∪ edits y c := by
    intro i hi
    simp [edits] at hi ⊢
    by_cases he : x i = c i
    · exact Or.inr fun hu => hi (he.trans hu.symm)
    · exact Or.inl he
  have hh := Finset.card_le_card h
  have hu := Finset.card_union_add_card_inter (edits x c) (edits y c)
  omega

theorem shared_output (x y c : I → J) {k l : ℕ} (h : l≤k)
    (hxy : 2*k≤(edits x y).card)
    (hx : (edits x c).card≤l) (hy : (edits y c).card≤l) :
    l=k ∧ (edits x c).card=k ∧ (edits y c).card=k ∧
    (∀ i, x i ≠ c i → y i=c i) := by
  have ht := edit_triangle x y c
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i hxi
  by_contra hyi
  have hpos : 0 < (edits x c ∩ edits y c).card :=
    Finset.card_pos.mpr ⟨i,by simp [edits,hxi,hyi]⟩
  omega

end Lift

section Ranks

theorem commuting_increment {K : Type*} [CommRing K] (A B : K → Prop)
    (x y z f : K)
    (hsub : ∀ a b, B a → B b → B (a-b))
    (hx : ∀ a, A a → B (x*a)) (hy : ∀ a, A a → B (y*a))
    (hf : A (x*f-z)) (hg : A (y*f)) : B (y*z) := by
  have h := hsub _ _ (hx _ hg) (hy _ hf)
  rwa [show x*(y*f)-y*(x*f-z)=y*z by ring] at h

theorem rank_extreme {N m k h r b : ℕ} (hn : N≤2*m+1) (hh : 1≤h)
    (hr : h+k+m≤r) (hb : h+m≤b+k+1) (hs : r+b≤N) :
    h=1 ∧ N=2*m+1 ∧ r=h+k+m := by omega

theorem no_plateau {N m k r b : ℕ} (hn : N≤2*m+1)
    (hr : 2+k+m≤r) (hb : m≤b+k) (hs : r+b≤N) : False := by omega

theorem overlap {h s u : ℕ} (hs : 3*h≤2*s+1) (hu : u<h) :
    h≤2*s-h-u+1 := by omega

theorem enough_interior {k s : ℕ} (h : s≤k+1) (hs : 6≤s) : 2<k-1 := by omega

theorem thinning_pair {u w : ℕ} (hu : 0<u) (hw : w≤4) (h : 8*u=3*w) :
    False := by omega

end Ranks
end PairedAxes

#print axioms PairedAxes.two_weights
#print axioms PairedAxes.opposite_diagonal
#print axioms PairedAxes.axis_square
#print axioms PairedAxes.power_bound
#print axioms PairedAxes.copy_bound
#print axioms PairedAxes.block_length
#print axioms PairedAxes.product_error
#print axioms PairedAxes.sum_coefficient
#print axioms PairedAxes.isolate_endpoint
#print axioms PairedAxes.edit_triangle
#print axioms PairedAxes.shared_output
#print axioms PairedAxes.commuting_increment
#print axioms PairedAxes.rank_extreme
#print axioms PairedAxes.no_plateau
#print axioms PairedAxes.overlap
#print axioms PairedAxes.enough_interior
#print axioms PairedAxes.thinning_pair
