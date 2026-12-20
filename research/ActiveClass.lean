import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Finite implications of Active-Class.tex. In particular, (10) is a
hypothesis and the two-direction elimination is proved for any group
of positions and any field of scalars. -/

namespace ActiveClass
variable {K G : Type*} [Field K] [AddCommGroup G] [DecidableEq G]

def edge (r : G → K) (t : G) (a z c : K) : Prop :=
  ∀ x, r x - r (x+t) =
    a*((if x=0 then 1 else 0) - z*(if x+t=0 then 1 else 0) - c)

omit [DecidableEq G] in
theorem commutation (r : G → K) (x t s : G) :
    (r x - r (x+t)) - (r (x+s) - r (x+s+t)) =
    (r x - r (x+s)) - (r (x+t) - r (x+t+s)) := by
  rw [add_right_comm x s t]
  ring

/-- The two readings in Section 4.1 of the paper. -/
theorem two_directions (r : G → K) (s t : G) (a b z w c d : K)
    (ht : t ≠ 0) (hs : s ≠ 0) (hst : s ≠ t) (hopp : s ≠ -t)
    (htest : edge r t a z c) (hsamp : edge r s b w d) :
    a = b ∧ z*a = b := by
  have hu : s+t ≠ 0 := mt eq_neg_of_add_eq_zero_left hopp
  have hv : t+s ≠ 0 := by rwa [add_comm]
  have hst' : -t+s ≠ 0 := by
    rw [add_comm]
    intro h
    exact hst (by simpa using eq_neg_of_add_eq_zero_left h)
  have h0 := commutation r 0 t s
  rw [htest, htest, hsamp, hsamp] at h0
  simp [ht, hs, hu, hv] at h0
  have h1 := commutation r (-t) t s
  rw [htest, htest, hsamp, hsamp] at h1
  have hlast : -t+s+t = s := by rw [add_right_comm, neg_add_cancel, zero_add]
  simp [ht, hs, hlast, hst'] at h1
  constructor
  · linear_combination h0
  · linear_combination -h1

theorem wave_elimination (z a b : K) (h : a=b) (hh : z*a=b) (hz : z≠1) :
    a=0 ∧ b=0 := by
  have eq : (z-1)*a=0 := by linear_combination hh - h
  have e := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hz)
  exact ⟨e, h ▸ e⟩

theorem edge_zero (r : G → K) (t : G) (z c : K) (h : edge r t 0 z c) (x : G) :
    r x = r (x+t) := by
  apply sub_eq_zero.mp
  rw [h, zero_mul]

/-- At least one step sees a nontrivial character. Every step has a
nonopposite partner. These hypotheses imply (10) has no exceptional mass. -/
theorem eliminate_steps (r : G → K) (S : Set G) (a z c : G → K)
    (hn : ∀ t ∈ S, t ≠ 0) (he : ∀ t ∈ S, edge r t (a t) (z t) (c t))
    (hp : ∀ t ∈ S, ∃ s ∈ S, s ≠ t ∧ s ≠ -t)
    (hz : ∃ t ∈ S, z t ≠ 1) :
    ∀ t ∈ S, a t = 0 ∧ ∀ x, r x = r (x+t) := by
  obtain ⟨u, hu, huz⟩ := hz
  obtain ⟨v, hv, hvu, hvm⟩ := hp u hu
  have equal : ∀ j ∈ S, ∀ k ∈ S, k ≠ j → k ≠ -j →
      a j = a k ∧ z j * a j = a k :=
    fun j hj k hk h1 h2 => two_directions r k j _ _ _ _ _ _
      (hn j hj) (hn k hk) h1 h2 (he j hj) (he k hk)
  have uv := equal u hu v hv hvu hvm
  obtain ⟨eu, ev⟩ := wave_elimination _ _ _ uv.1 uv.2 huz
  intro t ht
  have ez : a t = 0 := by
    by_cases te : t=u
    · rwa [te]
    by_cases tm : t= -u
    · have h₁ : v ≠ t := by rwa [tm]
      have h₂ : v ≠ -t := by rwa [tm, neg_neg]
      exact (equal t ht v hv h₁ h₂).1.trans ev
    exact (equal u hu t ht te tm).1.symm.trans eu
  refine ⟨ez, ?_⟩
  have hh := he t ht
  rw [ez] at hh
  exact edge_zero r t _ _ hh

theorem antisymmetric (a b : K) (h : a+b=0) : b= -a := eq_neg_of_add_eq_zero_right h

theorem overlap (a b z w : K) (h : a + w*b=0) (hzw : z*w=1) : b= -z*a := by
  linear_combination z*h - b*hzw

theorem center_edge (b e z r t c δ δ' n : K) (hb : b ≠ 0) (hn : n ≠ 0)
    (hB : b*(r-t)+c=e*(δ-z*δ')) (hav : n*c=e*(1-z)) :
    r-t=e/b*(δ-z*δ'-(1-z)/n) := by
  field_simp
  linear_combination n*hB - hav

theorem sine_factor (z w : K) :
    (z^2-1)*w + (w^2-1)*z - ((z*w)^2-1) = -((z-1)*(w-1)*(z*w-1)) := by
  ring

theorem sine_nonzero (z w : K) (hz : z≠1) (hw : w≠1) (hzw : z*w≠1) :
    (z^2-1)*w + (w^2-1)*z - ((z*w)^2-1) ≠ 0 := by
  rw [sine_factor]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz)
    (sub_ne_zero.mpr hw)) (sub_ne_zero.mpr hzw))

theorem ratio_step (r s u v : K) (hs : s≠0) (huv : u≠v)
    (h : r/s*u-r/s*v=u-v) : r=s := by
  field_simp at h
  exact h

/-- Two independent lines with a common point. Independence is witnessed
by a nonvanishing two-coordinate minor. -/
theorem distinct_lines {ι : Type*} (x y z : ι → K) (a b : K) (i j : ι)
    (hx : ∀ t, z t=a*x t) (hy : ∀ t, z t=b*y t)
    (h : x i*y j - x j*y i ≠ 0) : ∀ t, z t=0 := by
  have e : a*(x i*y j - x j*y i) = 0 := by
    linear_combination y j*(hy i) - y j*(hx i) - y i*(hy j) + y i*(hx j)
  have ha := (mul_eq_zero.mp e).resolve_right h
  intro t
  rw [hx, ha, zero_mul]

theorem character_choice (x y w : K) (h : x*x ≠ 1) (hw : y*w=1) :
    x*y≠1 ∨ x*w≠1 := by
  by_cases hy : x*y=1
  · right
    intro he
    apply h
    linear_combination x*w*hy + he - x*x*hw
  exact Or.inl hy

theorem one_class (x y w u v v' : K) (h : x*x≠1) (hw : y*w=1)
    (hu : u≠0) (hv : v≠0 → v'≠0) (h₁ : x*y≠1 → u*v=0)
    (h₂ : x*w≠1 → u*v'=0) : v=0 := by
  rcases character_choice x y w h hw with e | e
  · exact (mul_eq_zero.mp (h₁ e)).resolve_left hu
  by_contra hvv
  exact hv hvv ((mul_eq_zero.mp (h₂ e)).resolve_left hu)

theorem common_baseline (x y r s : K) (hr : r≠0) (hs : r=s)
    (h : x*r=y*s) : x=y := by
  rw [← hs] at h
  exact mul_right_cancel₀ hr h

theorem common_products (x y i : K) (h : x+i=y+i) : x=y := add_right_cancel h

theorem remove_distractors (a b c d t : K) (ha : a-b=t) (hc : c-d=t) :
    a-c=b-d := by
  linear_combination ha - hc

theorem insertion (a b c d e f g h : K) (hx : a*b + e = c*d+f)
    (hy : a*g + e = c*h+f) : a*(b-g)=c*(d-h) := by
  linear_combination hx - hy

theorem long_class (p q D h m : ℕ) (hp : p+D>q) (hq : q≥10000000000000*D)
    (hh : h≤D) (he : p=h*m) : m>2000000000000 := by
  by_contra! hem
  have := Nat.mul_le_mul hh hem
  omega

theorem few_exclusions (p q D h m t : ℕ) (hp : p+D>q) (hq : q≥10000000000000*D)
    (he : p=h*m) (ht : h*t≤4*D) : 1000*t<m := by
  by_contra! hem
  have hle := Nat.mul_le_mul_left h hem
  rw [mul_left_comm] at hle
  omega

theorem gap_budget (p q D d h : ℕ) (hp : p+D>q) (hq : q≥10000000000000*D)
    (hd : d≤D) (hh : h≤d) : 2*h+4*d<p ∧ 1000000000000*d<p := by
  omega

#print axioms commutation
#print axioms two_directions
#print axioms wave_elimination
#print axioms edge_zero
#print axioms eliminate_steps
#print axioms antisymmetric
#print axioms overlap
#print axioms center_edge
#print axioms sine_factor
#print axioms sine_nonzero
#print axioms ratio_step
#print axioms distinct_lines
#print axioms character_choice
#print axioms one_class
#print axioms common_baseline
#print axioms common_products
#print axioms remove_distractors
#print axioms insertion
#print axioms long_class
#print axioms few_exclusions
#print axioms gap_budget

end ActiveClass
