import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Selected algebra and counting steps of Four-Landings.tex.
   The finite graph itself is checked separately by check_four_landings.py. -/

noncomputable section
namespace FourLandings

/-- The skew lag distinguishes the orientation of the two squares. -/
theorem lag_orientation (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    a*d-b*c ≠ b*c-a*d := by
  intro he
  apply h
  linarith

/-- Reflection across a unit axis preserves the projection onto it. -/
theorem reflection_pair (p q x y : ℝ) (h : p^2+q^2 = 1) :
    p*(2*(p*x+q*y)*p-x)+q*(2*(p*x+q*y)*q-y) = p*x+q*y := by
  calc
    _ = 2*(p*x+q*y)*(p^2+q^2)-(p*x+q*y) := by ring
    _ = _ := by rw [h]; ring

theorem det_normalization (a b x y u v : ℝ) :
    (a*x)*(b*v) - (a*y)*(b*u) = a*b*(x*v-y*u) := by ring

theorem hat_det (x y u v : ℝ) : u*y-v*x = -(x*v-y*u) := by ring

/-- The two full poles, and a bound of two on each other order, give (3). -/
theorem order_table (m a b : ℤ) (hm : 1 ≤ m) (hu : m ≤ 2)
    (ha : a ≤ b) (hb : b ≤ 2) (h : -m-m+a+b = 0) :
    (m = 1 ∧ ((a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1))) ∨
    (m = 2 ∧ a = 2 ∧ b = 2) := by omega

theorem ramification_contact (m a b c d : ℤ) (h : a+b+c+d = 4*m) :
    (m+a-1)+(m+b-1)+(m+c-1)+(m+d-1) = 8*m-4 := by omega

/-- In (8), p,q are the cosine and sine of the angular midpoint,
    c,s those of the half gap. h,k denote the two corresponding velocities. -/
theorem angular_differential (p q c s h k : ℝ)
    (hp : p^2+q^2 = 1) (hc : c^2+s^2 = 1) :
    ((-p)*(-p*h)-(-q)*(q*h))^2 -
      ((-q)*(-s*k)-c*(-p*h))^2 -
      (c*(q*h)-(-p)*(-s*k))^2 =
      s^2*(h-k)*(h+k) := by
  calc
    _ = (p^2+q^2)^2*h^2-(p^2+q^2)*(c^2*h^2+s^2*k^2) := by ring
    _ = _ := by rw [hp, show c^2 = 1-s^2 by linarith]; ring

theorem cross_scaling (x y u v a b : ℝ) :
    (a*x)*(b*y+a*v)-(a*y)*(b*x+a*u) = a^2*(x*v-y*u) := by ring

theorem derivative_total (d n g i : ℤ)
    (h : 8*d-4*n+i ≤ 4*d+4*g-4) :
    4*(d-n)+i ≤ 4*(g-1) := by omega

theorem genus_lower (g j : ℤ) (h : 2 ≤ j) (hg : j ≤ 4*(g-1)) :
    2 ≤ g := by omega

theorem det_budget (g p z : ℤ) (h : 1+z+(g+1) ≤ p) :
    g+2 ≤ p-z := by omega

/-- One more zero at the physical origin is unavailable to each axis. -/
theorem axis_budget (d consumed : ℤ) (h : 1+consumed ≤ d) :
    consumed-d ≤ -1 := by omega

theorem resolvent_zero (a b : ℤ) (ha : -1 ≤ a) (hb : b ≤ 1)
    (h : a-b = -2) : a = -1 ∧ b = 1 := by omega

theorem adjacent_poles (u v w : ℤ) (hu : -1 ≤ u) (hw : w ≤ 1)
    (h : u-v = -1) (k : v-w = -1) : u = -1 ∧ v = 0 ∧ w = 1 := by omega

/-- A simple pole bound on two neighboring factors excludes a common pole. -/
theorem no_physical_pole (a : ℤ) (h : -1 ≤ 2*a) : 0 ≤ a := by omega

theorem zero_projection_entry (x u v : ℝ) (h : x^2 ≤ u*v) (hz : u = 0) :
    x = 0 := by
  rw [hz, zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))

theorem incoming_zero (c f g : ℝ) (hc : 0 < c) (hg : 0 < g)
    (h : c*f*g = 0) : f = 0 := by
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hg.ne')).resolve_left hc.ne'

theorem phase_cost (p q atom e a : ℤ) (ha : e ≤ a) (hp : p = 4*a+q) :
    atom+4*e+q ≤ atom+p := by omega

/-- A move carries two integers controlling the spectral count and four
    signed offsets. A visit to 0 can be followed by another portion. -/
structure Move where
  src : ℕ
  dst : ℕ
  shared : ℤ
  start : ℤ
  entry : ℤ
  credit : ℤ
  angular : ℤ
  offset : Fin 4 → ℤ

def reward (m : Move) : ℤ := 4*m.credit-m.angular

def charge (m : Move) : ℤ := m.shared-2*m.credit-4*m.start-2*m.entry

/-- Covers arbitrary walk lengths. Each step's certificate depends only on
    its endpoints, so it telescopes also across the zero-cost vertex. -/
inductive Walk (ok : Move → Prop) : ℕ → ℕ → List Move → Prop where
  | nil (i : ℕ) : Walk ok i i []
  | cons {i : ℕ} {m : Move} {tail : List Move} :
      ok m → Walk ok m.dst i tail → Walk ok m.src i (m :: tail)

theorem telescope {ok : Move → Prop} {i j : ℕ} {xs : List Move}
    (pot : ℕ → ℤ) (cert : ∀ m, ok m → pot m.dst-pot m.src ≤ charge m)
    (hw : Walk ok i j xs) : pot j-pot i ≤ (xs.map charge).sum := by
  induction hw with
  | nil => simp
  | @cons i m tail hm _ ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith only [cert m hm, ih]

theorem shared_bound (shared credit starts entries g : ℤ)
    (hs : 1 ≤ starts) (he : 1 ≤ entries) (hg : 2 ≤ g)
    (h : 0 ≤ shared-2*credit-4*starts-2*entries)
    (hc : g+2 ≤ credit) : 2*g+10 ≤ shared ∧ 14 ≤ shared := by omega

theorem reward_lower (credit angular g : ℤ)
    (hc : g+2 ≤ credit) (ha : angular ≤ 4*(g-1)) :
    12 ≤ 4*credit-angular := by omega

theorem keep_larger (a b s : ℤ) (h : a ≤ b) (hs : 12 ≤ a+s) :
    12 ≤ b+s := by omega

/-- A suffix cap applies to the sum of reward minus any chosen offsets. -/
theorem pruning_test (test : Finset (Fin 4)) (a b : Fin 4 → ℤ)
    (r s cap : ℤ) (hscore : 12 ≤ r+s) (hoff : ∀ i ∈ test, a i+b i ≤ -1)
    (hcap : s-∑ i ∈ test, b i ≤ cap) :
    12+∑ i ∈ test, (1+a i) ≤ r+cap := by
  have hs : ∑ i ∈ test, (1+a i) ≤ ∑ i ∈ test, -b i := by
    exact Finset.sum_le_sum fun i hi => by have := hoff i hi; omega
  rw [Finset.sum_neg_distrib] at hs
  omega

theorem suffix_cap (first rest best cap : ℤ)
    (h : rest ≤ best) (hh : first+best ≤ cap) : first+rest ≤ cap := by omega

theorem size_lower (ell n deg spent : ℤ) (hl : 1 ≤ ell) (hn : n = 4*ell+deg)
    (hc : spent ≤ deg) (ht : ¬spent ≤ 129) :
    130+4*ell ≤ n ∧ 134 ≤ n := by omega

end FourLandings

#print axioms FourLandings.lag_orientation
#print axioms FourLandings.reflection_pair
#print axioms FourLandings.det_normalization
#print axioms FourLandings.hat_det
#print axioms FourLandings.order_table
#print axioms FourLandings.ramification_contact
#print axioms FourLandings.angular_differential
#print axioms FourLandings.cross_scaling
#print axioms FourLandings.derivative_total
#print axioms FourLandings.genus_lower
#print axioms FourLandings.det_budget
#print axioms FourLandings.axis_budget
#print axioms FourLandings.resolvent_zero
#print axioms FourLandings.adjacent_poles
#print axioms FourLandings.no_physical_pole
#print axioms FourLandings.zero_projection_entry
#print axioms FourLandings.incoming_zero
#print axioms FourLandings.phase_cost
#print axioms FourLandings.telescope
#print axioms FourLandings.shared_bound
#print axioms FourLandings.reward_lower
#print axioms FourLandings.keep_larger
#print axioms FourLandings.pruning_test
#print axioms FourLandings.suffix_cap
#print axioms FourLandings.size_lower
