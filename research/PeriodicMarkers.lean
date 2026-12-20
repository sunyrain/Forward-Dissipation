import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Finite steps of Periodic-Markers.tex.  The full tensor and analytic
   arguments, including the application to jump networks, remain on paper. -/
namespace PeriodicMarkers

section Slots

theorem nonzero_index {p r n u v : ℕ} (hp : p < 2*n) (hr : r < 2*n)
    (hu : n*u < p) (hv : n*v < r) : u ≤ 1 ∧ v ≤ 1 := by
  constructor
  · by_contra! hx
    have h := Nat.mul_le_mul_left n (show 2 ≤ u by omega)
    omega
  · by_contra! hx
    have h := Nat.mul_le_mul_left n (show 2 ≤ v by omega)
    omega

theorem small_side {r n v : ℕ} (hr : r ≤ n) (hv : n*v < r) : v = 0 := by
  by_contra hx
  have h := Nat.mul_le_mul_left n (show 1 ≤ v by omega)
  omega

theorem ratio {p g M : ℕ} (hg : 3*g ≤ p) (hm : p/2=M) : g+g/2 ≤ M := by
  omega

theorem room_for_four {g h M : ℕ} (hg : 2*h ≤ g) (hm : g+g/2 ≤ M) :
    3*h+1 ≤ M+1 := by omega

theorem room_for_two {g j M : ℕ} (hm : g+g/2 ≤ M) (hj : 0<j) (hj' : j<g) :
    j+g ≤ M ∨ 2*g-j ≤ M := by omega

theorem displaced_copies {g j : ℕ} (hg : g ≠ 0) (hj : g < j) (hd : ¬ g ∣ j) :
    j-g ≠ g ∧ j-g ≠ 0 ∧ j-g < j ∧ g ≠ 0 := by
  refine ⟨?_, by omega, by omega, hg⟩
  intro he
  exact hd ⟨2, by omega⟩

theorem same_residue {g j : ℕ} (hj : 0 < j) (hd : g ∣ j) :
    j=g ∨ 2*g ≤ j := by
  obtain ⟨k,rfl⟩ := hd
  rcases Nat.eq_zero_or_pos k with he|hp
  · simp [he] at hj
  rcases eq_or_ne k 1 with he|he
  · simp [he]
  have h := Nat.mul_le_mul_left g (show 2 ≤ k by omega)
  omega

theorem marker_copy {g t M : ℕ} (hm : g+g/2 ≤ M) (ht : 0<t) (ht' : t<g) :
    (0<t ∧ t<g ∧ g<t+g ∧ t+g ≤ M) ∨
      (0<g-t ∧ g-t<g ∧ g<2*g-t ∧ 2*g-t ≤ M) := by omega

theorem replace_repetition {I : Type*} [Fintype I] [DecidableEq I] (x y : I → ℝ) (t : I) :
    x t * y t = x t * ((∑ j, y j) - ∑ j ∈ Finset.univ.erase t, y j) := by
  have h := Finset.add_sum_erase Finset.univ y (Finset.mem_univ t)
  rw [← h,add_sub_cancel_right]

theorem block_partition {h d : ℕ} (hh : 0<h) (hd : 0<d) :
    h-1 + (d-1)*h = d*h-1 := by
  rw [Nat.sub_mul,one_mul]
  have h' := Nat.mul_le_mul_right h (show 1 ≤ d by omega)
  omega

end Slots


section Rotation

variable {I : Type*} [Fintype I]

def energy (x : I → ℝ) : ℝ := ∑ i, (x i)^2

theorem energy_zero {x : I → ℝ} (hx : energy x = 0) : x = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => (x i)^2)
    (s := Finset.univ) (fun _ _ => sq_nonneg _)).mp hx
  exact funext fun i => eq_zero_of_pow_eq_zero (h i (Finset.mem_univ _))

theorem affine_energy (x y : I → ℝ) (t : ℝ) :
    energy (fun i => x i + t*(y i - x i)) =
      (1-t)*energy x + t*energy y + t*(t-1)*energy (y-x) := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem line_intersection (x y : I → ℝ) (t : ℝ) (hne : x ≠ y) (he : energy y = energy x)
    (hl : energy (fun i => x i + t*(y i - x i)) = energy x) :
    t=0 ∨ t=1 := by
  rw [affine_energy,he] at hl
  have h : energy (y-x) ≠ 0 := by
    intro hs
    exact hne (sub_eq_zero.mp (energy_zero hs)).symm
  have hp : t*(t-1)*energy (y-x) = 0 := by linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right h) with ha|hb
  · exact Or.inl ha
  · exact Or.inr (sub_eq_zero.mp hb)

theorem affine_three (x y z : I → ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : energy y = energy x) (h2 : energy z = energy x) (a b c : ℝ)
    (hs : a+b+c=0) (hv : ∀ i, a*x i+b*y i+c*z i=0) : a=0 ∧ b=0 ∧ c=0 := by
  have hc : c=0 := by
    by_contra hc
    have hl : (fun i => x i + (-b/c)*(y i - x i)) = z := by
      funext i
      field_simp
      linear_combination x i * hs - hv i
    have ht := line_intersection x y (-b/c) hxy h1 (by rw [hl,h2])
    rcases ht with hk|hk
    · rw [hk] at hl
      simp at hl
      exact hxz hl
    · rw [hk] at hl
      simp at hl
      exact hyz hl
  subst c
  have hb : b=0 := by
    by_contra hb
    apply hxy
    funext i
    apply mul_left_cancel₀ hb
    linear_combination x i * hs - hv i
  exact ⟨by linarith,hb,rfl⟩

end Rotation

section Short

theorem odd_zero {v s : ℝ} (hs : v+s=0) (hl : v+2*s=0) : v=0 := by
  linarith

theorem even_flip {v c s : ℝ} (hs : v+s=0) (hl : v+2*s-c=0) : v+c=0 := by
  linarith

theorem quantized {i j g n : ℤ} (hg : 0 < g) (hn : g<n)
    (h1 : n*(i-j) ≤ g) (h2 : n*(j-i) ≤ g) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ j-i by omega)
      (show 0≤n by omega)
    omega
  · exact h
  · have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ i-j by omega)
      (show 0≤n by omega)
    omega

theorem support_three {x y z a b c : ℝ} (hy : x ≠ y) (hz : x ≠ z) (ha : a ≠ 0)
    (hs : a+b+c=0) (hl : a*x+b*y+c*z=0) :
    a*x^2+b*y^2+c*z^2 ≠ 0 := by
  intro hq
  have h : a*(x-y)*(x-z) = 0 := by
    linear_combination hq - (y+z)*hl + y*z*hs
  exact mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hy)) (sub_ne_zero.mpr hz) h

end Short

section Cuts

theorem midpoint {l u c d : ℤ}
    (hc : -1-l ≤ c ∧ c ≤ 1-u) (hd : -1-l ≤ d ∧ d ≤ 1-u)
    (hlo : 2*l < -c-d) (hhi : -c-d < 2*u) : -c-d = l+u := by
  omega

theorem translated_midpoint {l u v t : ℝ} (hm : 2*v = l+u) :
    2*(v-t) = (l-t)+(u-t) := by linarith

theorem constant_midpoint {a b c w : ℝ} (hab : a<b)
    (h1 : 2*(c+w*a) = a) (h2 : 2*(c+w*b) = b) : w=1/2 := by
  have h : (w - 1/2)*(b-a) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab.ne'))

theorem unchanged_extremes {l u x y : ℤ} (he : 2 ≤ u-l) (hx : x≤l) (hy : u≤y)
    (hh : y-x≤2) : x=l ∧ y=u := by omega

theorem nonzero_jump {a b w : ℝ} (hw : 0<w) (ha : a<b) : w*a ≠ w*b :=
  ne_of_lt (mul_lt_mul_of_pos_left ha hw)

theorem triple_values {a b c : ℤ} (h : a+c=2*b)
    (ha : -1 ≤ a ∧ a≤1) (hc : -1 ≤ c ∧ c≤1) (hn : a≠c) :
    b=0 ∧ ((a= -1 ∧ c=1) ∨ (a=1 ∧ c= -1)) := by omega

theorem opposite_endpoints {l m r : ℤ} (hl : -1≤l ∧ l≤1) (hr : -1≤r ∧ r≤1)
    (hm : m=1 ∨ m= -1) (hl' : l≠m) (hr' : r≠m) :
    (l-m < 0 ∧ m-r > 0) ∨ (l-m > 0 ∧ m-r < 0) := by omega

end Cuts

section NormPolynomial

noncomputable def poly (k x z : ℝ) := x*(x-1)/2*z^2 + (1-x^2)*z + x*(x+1)*(1-k^2)/2

theorem norm_interpolation (k x z : ℝ) :
    poly k x z = z + ((1-k^2-z^2)/2)*x + ((z^2+1-k^2)/2-z)*x^2 := by
  unfold poly
  ring

theorem discriminant (k x : ℝ) :
    (1-x^2)^2 - 4*(x*(x-1)/2)*(x*(x+1)*(1-k^2)/2) =
      (1-x^2)*(1-k^2*x^2) := by ring

theorem root_discriminant {k x z : ℝ} (h : poly k x z = 0) :
    0 ≤ (1-x^2)*(1-k^2*x^2) := by
  unfold poly at h
  have h' : (1-x^2)*(1-k^2*x^2) = (x*(x-1)*z+(1-x^2))^2 := by
    linear_combination -(2*x*(x-1))*h
  rw [h']
  exact sq_nonneg _

theorem exterior {k x z : ℝ} (h : poly k x z = 0)
    (hh : 1 < x^2) (hx : 0 < 1+k*x) : 1 ≤ k*x := by
  have h1 := root_discriminant h
  by_contra! h2
  have h3 := mul_pos hx (sub_pos.mpr h2)
  have h4 := mul_neg_of_neg_of_pos (sub_neg.mpr hh) (show 0 < 1-k^2*x^2 by
    nlinarith only [h3])
  exact (not_lt.mpr h1) h4

theorem at_lower (k x : ℝ) :
    poly k x (1-k) = (1-k)*(1+k*x) := by unfold poly; ring

theorem at_upper (k x : ℝ) :
    poly k x (1+k) = (1+k)*(1-k*x) := by unfold poly; ring

theorem interior_quadratic {k z : ℝ} (h1 : 1-k<z) (h2 : z<1+k) :
    (z^2+1-k^2)/2-z < 0 := by
  nlinarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

theorem unique_positive_root {a b c x y : ℝ} (ha : a≤0) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (h1 : a*x^2+b*x+c=0) (h2 : a*y^2+b*y+c=0) : x=y := by
  have hp : (c-a*x*y)*(x-y)=0 := by linear_combination x*h2 - y*h1
  have hne : 0 < c-a*x*y :=
    sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha hx.le) hy.le) hc)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hne.ne')

theorem interior_sign {k x : ℝ} (hk : k^2<1) (hx : x^2<1) (hn : x≠0) :
    x*(x-1)/2 * (x*(x+1)*(1-k^2)/2) < 0 := by
  have h0 : 0 < x^2 := sq_pos_of_ne_zero hn
  have h1 := mul_pos (mul_pos h0 (sub_pos.mpr hx)) (sub_pos.mpr hk)
  nlinarith only [h1]

end NormPolynomial

section Six

theorem three_pairs {wA wB wC : ℝ} (ha : 2*wA=1) (hs : wA+wB+wC=1)
    (hB : 1/2 ≤ 2*wB) (hC : 1/2 ≤ 2*wC) :
    wB=1/4 ∧ wC=1/4 := by constructor <;> linarith

theorem third_maximum {wA wB wC : ℝ} (ha : 2*wA=1) (hs : wA+wB+wC=1)
    (hB : 1/2 ≤ 2*wB) : 3*wC<1 := by linarith

theorem pair_increment {w v a b : ℝ} (hw : 0<w) (hv : 0<v)
    (ha : a≤2) (hb : b≤2) (hs : w*a+v*b=2*(w+v)) : a=2 ∧ b=2 := by
  have h1 := mul_nonneg hw.le (sub_nonneg.mpr ha)
  have h2 := mul_nonneg hv.le (sub_nonneg.mpr hb)
  have h3 : w*(2-a)=0 := by linarith
  have h4 : v*(2-b)=0 := by linarith
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hw.ne')).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hv.ne')).symm⟩

theorem incompatible {b B c C : ℕ} (hb : (b<c ∧ C<B) ∨ (B<c ∧ C<b))
    (hc : (c<b ∧ B<C) ∨ (C<b ∧ B<c)) (hB : b<B) (hC : c<C) : False := by
  omega

end Six
end PeriodicMarkers

#print axioms PeriodicMarkers.nonzero_index
#print axioms PeriodicMarkers.small_side
#print axioms PeriodicMarkers.ratio
#print axioms PeriodicMarkers.room_for_four
#print axioms PeriodicMarkers.room_for_two
#print axioms PeriodicMarkers.displaced_copies
#print axioms PeriodicMarkers.same_residue
#print axioms PeriodicMarkers.marker_copy
#print axioms PeriodicMarkers.replace_repetition
#print axioms PeriodicMarkers.block_partition
#print axioms PeriodicMarkers.energy_zero
#print axioms PeriodicMarkers.affine_energy
#print axioms PeriodicMarkers.line_intersection
#print axioms PeriodicMarkers.affine_three
#print axioms PeriodicMarkers.odd_zero
#print axioms PeriodicMarkers.even_flip
#print axioms PeriodicMarkers.quantized
#print axioms PeriodicMarkers.support_three
#print axioms PeriodicMarkers.midpoint
#print axioms PeriodicMarkers.translated_midpoint
#print axioms PeriodicMarkers.constant_midpoint
#print axioms PeriodicMarkers.unchanged_extremes
#print axioms PeriodicMarkers.nonzero_jump
#print axioms PeriodicMarkers.triple_values
#print axioms PeriodicMarkers.opposite_endpoints
#print axioms PeriodicMarkers.norm_interpolation
#print axioms PeriodicMarkers.discriminant
#print axioms PeriodicMarkers.root_discriminant
#print axioms PeriodicMarkers.exterior
#print axioms PeriodicMarkers.at_lower
#print axioms PeriodicMarkers.at_upper
#print axioms PeriodicMarkers.interior_quadratic
#print axioms PeriodicMarkers.unique_positive_root
#print axioms PeriodicMarkers.interior_sign
#print axioms PeriodicMarkers.three_pairs
#print axioms PeriodicMarkers.third_maximum
#print axioms PeriodicMarkers.pair_increment
#print axioms PeriodicMarkers.incompatible
