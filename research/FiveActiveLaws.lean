import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Algebraic checks for Five-Active-Laws.tex.  The reductions to the root
   levels and the decomposition of the cyclic lists are proved on paper. -/
namespace FiveActiveLaws

section Roots

theorem first_level {a b c d e : ℝ} (h1 : a+b=1/2)
    (h2 : a+b+c+2*e=1) (h3 : a+b+c+d+e=1) (hc : 0<c) :
    d=e ∧ e<1/4 := by constructor <;> linarith

theorem third_alone {d : ℝ} (h : d<1/4) : 2*d<1/2 ∧ 3*d<1 := by
  constructor <;> linarith

theorem third_with_e {d e : ℝ} (h : d=e) (he : e<1/4) : 3*d+e<1 := by linarith

theorem changes {a b c d e : ℝ} (h0 : a+b+c+d+e=0)
    (h1 : a+b=0) (h2 : a+b+c+2*e=0) : c= -2*e ∧ d=e := by
  constructor <;> linarith

theorem forced_coefficients {a b c d e : ℝ} (h0 : a+b+c+d+e=0)
    (h1 : a+b=0) (h2 : a+b+c+2*e=0) (h3 : 2*a+b+c+2*d+2*e=0) :
    a= -2*e ∧ b=2*e ∧ c= -2*e ∧ d=e := by
  obtain ⟨hc,hd⟩ := changes h0 h1 h2
  exact ⟨by linarith,by linarith,hc,hd⟩

theorem coordinate_constraint {a b c d e t : ℝ} (ht : t≠0)
    (h : -2*t*a+2*t*b-2*t*c+t*d+t*e=0) : d+e=2*(a+c-b) := by
  apply mul_left_cancel₀ ht
  linear_combination h

theorem same_direction {a b c d e : ℝ} (h1 : d+e=2*(a+c-b))
    (h2 : 2*a*c=b*(d+e)) : a=b ∨ c=b := by
  have hp : (a-b)*(c-b)=0 := by
    linear_combination (b/2)*h1 + (1/2)*h2
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

theorem third_signs {j k : ℤ} (hj : 1≤j ∧ j≤2) (hk : 1≤k ∧ k≤3)
    (ha : (1+j)%2=0) (hd : k%2=0) : j=1 ∧ k=2 := by omega

end Roots

section Blocks

theorem sign_product (z b : ℝ) : (z+b)*(z-b)=z^2-b^2 := by ring

theorem cross_forward (z b a u v x y : ℝ) :
    (z+b)*((u-x)*(z-b)+a*x) + (z-b)*((v-y)*(z+b)+a*y) =
    (z^2-b^2)*(u+v-(x+y))+a*(z*(x+y)+b*(x-y)) := by ring

theorem cross_backward (z b c u v x y : ℝ) :
    (z+b)*((u-y)*(z-b)+c*y) + (z-b)*((v-x)*(z+b)+c*x) =
    (z^2-b^2)*(u+v-(x+y))+c*(z*(x+y)-b*(x-y)) := by ring

theorem no_change_in_pairs {q u v : ℝ} (hq : q≠0) (h : q*u=q*v) : u=v :=
  mul_left_cancel₀ hq h

theorem opposite {q t a b c w : ℝ} (hq : q≠0) (ht : t≠0)
    (h1 : q*t+a*b*w=0) (h2 : q*t-c*b*w=0) : c= -a := by
  have h : b*w≠0 := by
    intro hz
    have hp : q*t=0 := by linear_combination h1 - a*hz
    exact mul_ne_zero hq ht hp
  apply mul_right_cancel₀ h
  linear_combination h1 - h2

theorem symmetric_cross {a b c t w : ℝ} (hc : c= -a)
    (h : ((a+c)^2-b^2)*t+a*b*w=0) : a*b*w=b^2*t := by
  rw [hc] at h
  linear_combination h

theorem signs_of_long {p n t b : ℝ} (ht : p+n=t) (hb : b≠0) (he : b*p-b*n=0) :
    p=t/2 ∧ n=t/2 := by
  have hpn : p=n := mul_left_cancel₀ hb (sub_eq_zero.mp he)
  constructor <;> linarith

theorem long_boundary (a b t w : ℝ) :
    -a*(a*w/2+(t/2-w/2)*(-b) + a*(-w/2)+(t/2+w/2)*b) = -a*b*w := by ring

theorem short_boundary (a b t w : ℝ) :
    b*(a*(t/2-w/2)+(-b)*(-t/2-t+w/2)) +
    (-b)*(a*(t/2+w/2)+b*(-t/2-t-w/2)) = -a*b*w+3*b^2*t := by ring

theorem last_moment {a b t w : ℝ} (h1 : a*b*w=b^2*t)
    (h2 : -a^2*t-2*a*b*w+3*b^2*t=0) : (b^2-a^2)*t=0 := by
  linear_combination 2*h1 + h2

theorem incompatible {a b t w : ℝ} (ht : t≠0) (hp : a≠b) (hn : a≠ -b)
    (h1 : a*b*w=b^2*t) (h2 : -a^2*t-2*a*b*w+3*b^2*t=0) : False := by
  have h := last_moment h1 h2
  have hz : (a-b)*(a- -b)*t=0 := by linear_combination -h
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hn)) ht hz

end Blocks

section Pairing

theorem first_star {u v a b : ℝ} (h : (u-a)*(v-b)=0) (hn : u≠a) : v=b :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn))

theorem second_star {u v a b : ℝ} (h : (u-a)*(v-b)=0) (hn : v≠b) : u=a :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn))

theorem unordered_pair {a b c d : ℝ} (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (a-c)*(a-d)=0 := by linear_combination a*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem equal_weights {u v a b c d : ℝ} (ha : a≠c) (hb : a≠d)
    (hs : u*(a+b)+(1-u)*(c+d)=v*(a+b)+(1-v)*(c+d))
    (hp : u*(a*b)+(1-u)*(c*d)=v*(a*b)+(1-v)*(c*d)) : u=v := by
  by_contra hn
  have hs' : a+b=c+d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hs
  have hp' : a*b=c*d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hp
  rcases unordered_pair hs' hp' with h|h
  · exact ha h.1
  · exact hb h.1

theorem forced_predecessor {u v prev a b c : ℝ} (hu : u=a ↔ v≠b)
    (he : v=b) (hp : (prev-c)*(u-a)=0) : prev=c := by
  exact second_star hp (fun h => hu.mp h he)

end Pairing

end FiveActiveLaws

#print axioms FiveActiveLaws.first_level
#print axioms FiveActiveLaws.third_alone
#print axioms FiveActiveLaws.third_with_e
#print axioms FiveActiveLaws.changes
#print axioms FiveActiveLaws.forced_coefficients
#print axioms FiveActiveLaws.coordinate_constraint
#print axioms FiveActiveLaws.same_direction
#print axioms FiveActiveLaws.third_signs
#print axioms FiveActiveLaws.sign_product
#print axioms FiveActiveLaws.cross_forward
#print axioms FiveActiveLaws.cross_backward
#print axioms FiveActiveLaws.no_change_in_pairs
#print axioms FiveActiveLaws.opposite
#print axioms FiveActiveLaws.symmetric_cross
#print axioms FiveActiveLaws.signs_of_long
#print axioms FiveActiveLaws.long_boundary
#print axioms FiveActiveLaws.short_boundary
#print axioms FiveActiveLaws.last_moment
#print axioms FiveActiveLaws.incompatible
#print axioms FiveActiveLaws.first_star
#print axioms FiveActiveLaws.second_star
#print axioms FiveActiveLaws.unordered_pair
#print axioms FiveActiveLaws.equal_weights
#print axioms FiveActiveLaws.forced_predecessor
