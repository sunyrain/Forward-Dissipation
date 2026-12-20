import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected steps for Two-Class-Reduction.tex.
The cyclic comparisons, construction of selectors and induction remain
in the paper. Only the explicitly stated finite implications are checked. -/

namespace TwoClassReduction

section Indices

theorem extra_endpoint {m p r : ℕ} (hp : p ≤ 2*m+1) (hr : r < p) :
    p ≤ (m+1)+m ∧ r ≤ (m+1)+m := by omega

theorem two_dimensions {m p r : ℕ} (hp : p ≤ 2*m+1) (hr : r < p) :
    p ≤ 2*(m+1) ∧ r ≤ 2*(m+1) := by omega

theorem nullity_budget {m p r d : ℕ} (hp : p ≤ 2*m+1) (hr : r < p)
    (h : d+m < r) : d<m := by omega

theorem farther_indices {m p r : ℕ} (hp : p ≤ 2*m+1) (hr : r < p) :
    r ≤ m+1+(m-1) := by omega

theorem farther_even {m p : ℕ} (hp : p=2*m) : p ≤ m+1+(m-1) := by omega

theorem farther_nullity {m p r d : ℕ} (hp : p ≤ 2*m+1) (hr : r<p)
    (h : d+(m+1)<r) : d<m-1 := by omega

theorem signed_limit {r m : ℕ} (h : r=m+1) (hbudget : m+1<r) :
    False := by omega

theorem enough_slots {p h m : ℕ} (hp : 3*h≤p) (hh : 2≤h) (hm : m=p/2) :
    h+1 ≤ m ∧ h+h/2 ≤ m := by omega

theorem refine_copies {h d m : ℕ} (h1 : 2*d ≤ h) (h2 : h+h/2 ≤ m) :
    3*d ≤ m := by omega

theorem four_slots {m d : ℕ} (hd : 1 ≤ d) (hm : 3*d ≤ m) :
    4+2*(d-1) ≤ 2*m-1 := by omega

theorem early_copy {e h j : ℕ} (hj : j<e) : h+j<h+e := by omega

theorem late_copy {e h j : ℕ} (hj : h-e<j) (hl : j<h) :
    h-j ≤ h+e-j ∧ h+(h-j)<h+e := by omega

theorem exceptional_motion {e h j : ℕ} (he : e=h/2) (hj : e≤j) (ht : j≤h-e) :
    h-1 ≤ h+e-j := by omega

theorem sole_possible_missing {e h t : ℕ} (he : e=h/2)
    (hlo : e≤t) (hhi : t<h-e) :
    t=e ∧ h=2*e+1 := by omega

theorem single_copy_budget {p d : ℕ} (hp : 3*d ≤ p) (hd : 1<d) :
    2*d ≤ p-1 := by omega

theorem odd_final_pair {p d l : ℕ} (hp : p=2*l+1) (hd : 2≤d) :
    d*l+1 ≤ (d*p)/2 := by
  rw [hp, mul_add, mul_one, mul_left_comm d 2]
  omega

theorem odd_selector {l a b : ℕ} (h : a+b≤2*l) : a<l+1 ∨ b<l := by omega

theorem even_selector {l a b : ℕ} (hl : 0<l) (h : a+b≤2*l-1) :
    a<l ∨ b<l := by omega

theorem degree_after_selection {d l : ℕ} (hd : 2≤d) (hl : 2≤l) :
    2*l+2*(d-1) ≤ 2*(d*l)-1 := by
  have h : 2*l+2*d ≤ 2*(d*l) := by
    nlinarith [Nat.mul_le_mul_left d hl, Nat.mul_le_mul_left l hd]
  omega

end Indices

section MomentIdentities

theorem centered_residual (x y a b : ℝ) :
    (x-a)*(y-b)=x*y-a*y-b*x+a*b := by ring

theorem square_from_total (z s : ℝ) : z*(s-(s-z))=z^2 := by ring

theorem mixed_from_totals (u v : ℝ) : (u+v)^2-(u^2+v^2)=2*u*v := by ring

theorem pair_of_squares (u v a b : ℝ) (h : u^2+v^2=a^2+b^2)
    (ht : (u+v)^2=(a+b)^2) : u*v=a*b := by nlinarith

theorem one_missing (allSq S t r0 z q : ℝ) (h1 : allSq=(S-t)^2+q)
    (h2 : t^2=q+2*r0) (h3 : z=S-t) :
    2*q=allSq-S^2+2*S*t-2*r0 ∧ allSq=z^2+q := by
  exact ⟨by nlinarith,by rw [h3,h1]⟩

theorem mixed_coordinates (x y z a b c d k l : ℝ)
    (h1 : (x-a)*(y-b)=k) (h2 : (y-c)*(z-d)=l) :
    (k+(b-c)*(x-a))*(z-d)=l*(x-a) := by
  rw [← h1, ← h2]
  ring

theorem projective_determinant (a b c d k l : ℝ) :
    (d*(b-c)+l)*(k-a*(b-c))-(d*(k-a*(b-c))-l*a)*(b-c)=k*l := by ring

theorem three_fixed (a b c x y z : ℝ) (hx : a*x^2+b*x+c=0)
    (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) (h1 : x≠y) (h2 : x≠z)
    (h3 : y≠z) : a=0 ∧ b=0 ∧ c=0 := by
  have hxy : a*(x+y)+b=0 :=
    (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b)=0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr h1)
  have hxz : a*(x+z)+b=0 :=
    (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b)=0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr h2)
  have ha := (mul_eq_zero.mp (show a*(y-z)=0 by nlinarith)).resolve_right
    (sub_ne_zero.mpr h3)
  rw [ha,zero_mul,zero_add] at hxy
  rw [ha,hxy,zero_mul,zero_mul,add_zero,zero_add] at hx
  exact ⟨ha,hxy,hx⟩

theorem constant_at_change (v w z a : ℝ) (h : v ≠ w)
    (he : (z-a)*(v-w)=0) : z=a :=
  sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h))

theorem isolated_predecessor (x y a b c d u k : ℝ)
    (h : (x-a)*(y-b)=k) (h' : (y-c)*(u-d)=0)
    (hu : u ≠ d) : (x-a)*(c-b)=k := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hu))
  rwa [he] at h

theorem base_identity (x a c b k d : ℝ) (hk : k ≠ 0)
    (hd : (d-a)*(c-b)=k) (h : (x-a)*(c-b)=k) : x=d := by
  have hn : c-b ≠ 0 := by intro hz; rw [hz,mul_zero] at hd; exact hk hd.symm
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-d)*(c-b)=0 by nlinarith)).resolve_right hn

theorem zero_neighbors (x a y b z c : ℝ)
    (hl : (z-c)*(x-a)=0) (hr : (x-a)*(y-b)=0) (h : x ≠ a) :
    z=c ∧ y=b := by
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right (sub_ne_zero.mpr h)),
    sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr h))⟩

theorem forced_step (x a y b c d z : ℝ) (hx : x≠a) (hy : b≠c)
    (h1 : (x-a)*(y-b)=0) (h2 : (y-c)*(z-d)=0) :
    y=b ∧ z=d := by
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hx))
  rw [hb] at h2
  exact ⟨hb,sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hy))⟩

end MomentIdentities

#print axioms extra_endpoint
#print axioms two_dimensions
#print axioms nullity_budget
#print axioms farther_indices
#print axioms farther_even
#print axioms farther_nullity
#print axioms signed_limit
#print axioms enough_slots
#print axioms refine_copies
#print axioms four_slots
#print axioms early_copy
#print axioms late_copy
#print axioms exceptional_motion
#print axioms sole_possible_missing
#print axioms single_copy_budget
#print axioms odd_final_pair
#print axioms odd_selector
#print axioms even_selector
#print axioms degree_after_selection
#print axioms centered_residual
#print axioms square_from_total
#print axioms mixed_from_totals
#print axioms pair_of_squares
#print axioms one_missing
#print axioms mixed_coordinates
#print axioms projective_determinant
#print axioms three_fixed
#print axioms constant_at_change
#print axioms isolated_predecessor
#print axioms base_identity
#print axioms zero_neighbors
#print axioms forced_step

end TwoClassReduction
