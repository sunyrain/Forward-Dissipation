import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Selected steps in Finite-Network-Queries.tex. The main finite
   calculation proves the loss in degree for every Sylvester permutation.
   This file does not construct the analytic roots or the resultant. -/

open Finset

namespace NetworkQueries

/-- Twice the distance from column i to the center of 2*n columns. -/
def offset (n i : ℕ) : ℤ := |2*(i : ℤ)+1-2*n|

def displacement (i j : ℕ) : ℤ := |(i : ℤ)-j|

theorem total_offset (n : ℕ) :
    ∑ i ∈ range (2*n), offset n i = 2*(n : ℤ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have shift : (fun i => offset (n+1) (i+1)) = offset n := by
      funext i
      unfold offset
      push_cast
      congr 1
      ring
    have lo : offset (n+1) 0 = 2*(n : ℤ)+1 := by
      unfold offset
      rw [abs_of_nonpos (by omega)]
      omega
    have hi : offset (n+1) (2*n+1) = 2*(n : ℤ)+1 := by
      unfold offset
      rw [abs_of_nonneg (by omega)]
      omega
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ',
        shift, lo, hi, ih]
    push_cast
    ring

/-- All rows of the first polynomial; swap a and b for the other block. -/
theorem block_offset (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (2*b), offset (a+b) (f i) ≤
    2*(∑ i ∈ range (2*b), displacement (f i) (a+i)) + 2*(b : ℤ)^2 := by
  rw [← total_offset b, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold offset displacement
  push_cast
  rw [show 2*(f i : ℤ)+1-2*(a+b) =
    2*((f i : ℤ)-(a+i))+(2*(i : ℤ)+1-2*b) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 2)])

/-- Every permutation term loses at least 2ab degrees before scaling by g. -/
theorem sylvester_displacement (a b : ℕ) (σ : ℕ → ℕ)
    (h : Set.BijOn σ (↑(range (2*(a+b)))) (↑(range (2*(a+b))))) :
    2*(a : ℤ)*b ≤
      (∑ i ∈ range (2*b), displacement (σ i) (a+i)) +
       ∑ i ∈ range (2*a), displacement (σ (2*b+i)) (b+i) := by
  have cover : ∑ i ∈ range (2*(a+b)), offset (a+b) (σ i) = 2*((a+b : ℕ) : ℤ)^2 := by
    rw [← total_offset]
    exact sum_nbij σ h.mapsTo h.injOn h.surjOn (fun _ _ => rfl)
  rw [show 2*(a+b) = 2*b+2*a by omega, sum_range_add] at cover
  have h' := block_offset b a (fun i => σ (2*b+i))
  rw [Nat.add_comm b a] at h'
  push_cast at cover
  linarith [block_offset a b σ]

/-- Combine the loss and the two rectangular row degree ceilings. -/
theorem term_degree (a b n m g loss degree : ℤ) (hg : 0 ≤ g)
    (hl : 2*a*b ≤ loss) (h : degree ≤ 2*b*n + 2*a*m - g*loss) :
    degree ≤ 2*(b*n+a*m-g*a*b) := by
  linarith [mul_le_mul_of_nonneg_left hl hg]

/-- Use the declared bounds instead of actual extreme exponents. -/
theorem enlarge (d e u v n m : ℤ)
    (hd : d ≤ u) (he : e ≤ v) (hn : u ≤ n) (hm : v ≤ m) :
    2*(e*n+d*m-d*e) ≤ 2*(v*n+u*m-u*v) := by
  linarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (he.trans hm)),
            mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hn)]

/-- At the first simple root, two unit factors may be removed locally. -/
theorem pole_order {R : Type*} [CommRing R] (d a b p q u v t : R)
    (h : d ∣ a*q-b*p) (hp : p = 0) (hq : q = v*t)
    (hu : u*(a*v) = 1) : d ∣ t := by
  rw [hp, mul_zero, sub_zero, hq, ← mul_assoc] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨u*r, ?_⟩
  calc
    t = u*(a*v)*t := by rw [hu, one_mul]
    _ = d*(u*r) := by rw [mul_assoc, hr]; ring

/-- A vanished relation after removing common powers of w gives the
    same divisibility for the lowest nonzero coefficient. -/
theorem lowest {R : Type*} [CommRing R] (d w a b : R)
    (h : a+w*b = 0) (hw : d ∣ w) : d ∣ a := by
  rw [eq_neg_of_add_eq_zero_left h]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hw b)

/-- A pair of reciprocal spectral factors under the Cayley substitution. -/
theorem cayley {R : Type*} [CommRing R] (v t : R) :
    ((v-1)-t*(v+1))*((v+1)-t*(v-1)) = (1-t)^2*v^2-(1+t)^2 := by
  ring

/-- The final polynomial degree after clearing the two leading coefficients.
    Here j and k stand for the two ceiling terms in (6), M is half the
    number of sign choices. -/
theorem norm_degree (n m u v j k M : ℕ) :
    2*M*(n*u+m*v)+n*M*(u+j)+m*M*(v+k) =
      M*(n*(3*u+j)+m*(3*v+k)) := by
  ring

end NetworkQueries

#print axioms NetworkQueries.total_offset
#print axioms NetworkQueries.block_offset
#print axioms NetworkQueries.sylvester_displacement
#print axioms NetworkQueries.term_degree
#print axioms NetworkQueries.enlarge
#print axioms NetworkQueries.pole_order
#print axioms NetworkQueries.lowest
#print axioms NetworkQueries.cayley
#print axioms NetworkQueries.norm_degree
