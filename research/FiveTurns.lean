import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-! Finite geometry of Five-Turns.tex. Work in orthonormal coordinates on
the centered plane. The input from analytic continuation, the connected
tensor bound and the interpretation of the matrix ranks are on paper. -/
namespace FiveTurns

abbrev Plane := ℝ × ℝ

noncomputable def dot (u v : Plane) := u.1*v.1 + u.2*v.2

theorem symm (u v : Plane) : dot u v = dot v u := by unfold dot; ring

theorem units {u v : Plane} (hu : dot u u = 1) (hv : dot v v = 1)
    (hp : dot u v = 1) : u = v := by
  unfold dot at *
  have hh : (u.1-v.1)^2+(u.2-v.2)^2=0 := by linarith
  apply Prod.ext
  · nlinarith [sq_nonneg (u.2-v.2)]
  · nlinarith [sq_nonneg (u.1-v.1)]

theorem opposite {u v : Plane} (hp : dot u v = 1)
    (h : -u = u ∨ dot u (-u) = 1) : False := by
  rcases h with h | h
  · have e := congrArg (fun w => dot w v) h
    change -u.1*v.1 + -u.2*v.2 = dot u v at e
    unfold dot at e hp
    linarith
  · change u.1*(-u.1)+u.2*(-u.2) = 1 at h
    nlinarith [sq_nonneg u.1, sq_nonneg u.2]

/-- Two distinct vectors admit at most one common partner. -/
theorem partner {a b v w : Plane} (h : a ≠ b) (u : dot a v = 1)
    (t : dot b v = 1) (r : dot a w = 1) (s : dot b w = 1) : v = w := by
  unfold dot at *
  have hd : a.1*b.2-a.2*b.1 ≠ 0 := by
    intro eq
    apply h
    apply Prod.ext
    · linear_combination b.1*u - a.1*t + v.2*eq
    · linear_combination b.2*u - a.2*t - v.1*eq
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v.1-w.1)*(a.1*b.2-a.2*b.1) = 0 by
      linear_combination b.2*u - b.2*r - a.2*t + a.2*s)).resolve_right hd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (v.2-w.2)*(a.1*b.2-a.2*b.1) = 0 by
      linear_combination a.1*t - a.1*s - b.1*u + b.1*r)).resolve_right hd

/-- Coordinate-free version of the cancellation in (9). -/
theorem copy_pair {z a b l r : Plane}
    (hz : dot z z ≠ 1)
    (hl : dot z l = 1) (ha : dot z a = 1)
    (hb : dot z b = 1) (hr : dot z r = 1)
    (hlb : dot l b = 1) (hlr : dot l r = 1) (har : dot a r = 1) :
    l = a ∧ r = b := by
  have hzr : z ≠ r := by rintro rfl; exact hz hr
  have hzl : z ≠ l := by rintro rfl; exact hz hl
  constructor
  · exact partner hzr hl ((symm r l).trans hlr) ha ((symm r a).trans har)
  · exact partner hzl hr hlr hb hlb

theorem triangle {z a b : Plane} (hz : dot z z ≠ 1)
    (hab : a ≠ b) (ha : dot z a = 1) (hb : dot z b = 1)
    (hp : dot a b = 1) : dot a a ≠ 1 ∧ b ≠ z := by
  have h : z ≠ a := by rintro rfl; exact hz ha
  constructor
  · intro hu
    exact hab (partner h ha hu hb hp)
  · rintro rfl
    exact hz hb

structure Lags (x y : ℕ → Plane) : Prop where
  two : ∀ k, dot (x k) (x (k+2)) = 1
  three : ∀ k, dot (x k) (x (k+3)) = 1
  first : ∀ k, dot (x k) (y (k+2)) = 1
  next : ∀ k, dot (x k) (y (k+3)) = 1
  last : ∀ k, dot (x k) (y (k+4)) = 1

variable {x y : ℕ → Plane}

theorem common (h : Lags x y) (k : ℕ) (hc : x (k+2) ≠ x (k+3)) :
    x (k+5) = x k ∧ dot (x k) (x (k+1)) = 1 ∧ dot (x k) (x (k+4)) = 1 := by
  have a := (symm _ _).trans (h.two k)
  have b := (symm _ _).trans (h.three k)
  have e : y (k+5) = x k := partner hc (h.next (k+2)) (h.first (k+3)) a b
  have f : y (k+6) = x k := partner hc (h.last (k+2)) (h.next (k+3)) a b
  refine ⟨partner hc (h.three (k+2)) (h.two (k+3)) a b, ?_, ?_⟩
  · rw [symm, ← e]
    exact h.last (k+1)
  · rw [symm, ← f]
    exact h.first (k+4)

theorem step (h : Lags x y) (k : ℕ) (hc : x (k+2) ≠ x (k+3))
    (hn : dot (x k) (x k) ≠ 1) :
    x (k+1) = x (k+2) ∧ x (k+4) = x (k+3) ∧ x (k+5) = x k ∧
    x (k+4) ≠ x (k+5) ∧ dot (x (k+2)) (x (k+2)) ≠ 1 := by
  obtain ⟨he,hl,hr⟩ := common h k hc
  obtain ⟨hal,hbr⟩ := copy_pair hn hl (h.two k) (h.three k) hr
    (h.two (k+1)) (h.three (k+1)) (h.two (k+2))
  have hp : dot (x (k+2)) (x (k+3)) = 1 := hal ▸ h.two (k+1)
  obtain ⟨hn',hd⟩ := triangle hn hc (h.two k) (h.three k) hp
  exact ⟨hal,hbr,he,by rw [hbr,he]; exact hd,hn'⟩

/-- The nonunit change forces a repeating triple of values. -/
theorem propagate (h : Lags x y) (Q : Plane → Prop) (n : ℕ) :
    ∀ k, x (k+2) ≠ x (k+3) → dot (x k) (x k) ≠ 1 →
          Q (x k) → Q (x (k+2)) → Q (x (k+3)) → Q (x (k+n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hc hn hr ha hb
    obtain ⟨he,hf,hg,hc',hn'⟩ := step h k hc hn
    match n with
    | 0 => exact hr
    | 1 => rw [he]; exact ha
    | m+2 =>
      rw [show k+(m+2)=k+2+m by omega]
      exact ih m (by omega) (k+2) hc' hn' ha (by rw [hf]; exact hb) (by rw [hg]; exact hr)

variable {P : ℕ}

theorem change_unit (h : Lags x y) (hp : ∀ k, x (k+P) = -x k)
    (k : ℕ) (hc : x (k+2) ≠ x (k+3)) :
    dot (x k) (x k) = 1 ∧ dot (x (k+5)) (x (k+5)) = 1 := by
  rw [(common h k hc).1, and_self]
  by_contra hn
  have hv := propagate h (fun w => w = x k ∨ dot (x k) w = 1) P k hc hn
    (Or.inl rfl) (Or.inr (h.two k)) (Or.inr (h.three k))
  rw [hp] at hv
  exact opposite (h.two k) hv

theorem unit_after (h : Lags x y) (hp : ∀ k, x (k+P) = -x k)
    (k : ℕ) (hn : dot (x (k+3)) (x (k+3)) ≠ 1) :
    dot (x (k+5)) (x (k+5)) = 1 := by
  have h1 : x (k+5) = x (k+6) := by
    by_contra hc
    exact hn (change_unit h hp (k+3) hc).1
  by_contra h2
  have h3 : dot (x (k+6)) (x (k+6)) ≠ 1 := by rw [← h1]; exact h2
  have ha : x (k+2) = x (k+3) := by
    by_contra hc
    exact h2 (change_unit h hp k hc).2
  have hb : x (k+3) = x (k+4) := by
    by_contra hc
    exact h3 (change_unit h hp (k+1) hc).2
  have hz : dot (x (k+2)) (x (k+4)) = 1 := h.two (k+2)
  rw [ha, ← hb] at hz
  exact hn hz

theorem adjacent_units (h : Lags x y) (hp : ∀ k, x (k+P) = -x k)
    (k : ℕ) (a : dot (x (k+2)) (x (k+2)) = 1)
    (b : dot (x (k+3)) (x (k+3)) = 1) : x (k+2) = x (k+3) := by
  by_contra hc
  have hz := (change_unit h hp k hc).1
  exact hc ((units hz a (h.two k)).symm.trans (units hz b (h.three k)))

theorem same_unit (h : Lags x y) (hp : ∀ k, x (k+P) = -x k) (k : ℕ)
    (ha : dot (x (k+3)) (x (k+3)) = 1) (n : ℕ) :
    dot (x (k+3+n)) (x (k+3+n)) = 1 → x (k+3) = x (k+3+n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hb
    match n with
    | 0 => rfl
    | 1 => exact adjacent_units h hp (k+1) ha hb
    | 2 => exact units ha hb (h.two (k+3))
    | m+3 =>
      by_cases hu : dot (x (k+3+m)) (x (k+3+m)) = 1
      · exact (ih m (by omega) hu).trans (units hu hb (h.three (k+3+m)))
      · have h0 := unit_after h hp (k+m) (by
          rw [show k+m+3=k+3+m by omega]
          exact hu)
        rw [show k+m+5=k+3+m+2 by omega] at h0
        exact (ih (m+2) (by omega) h0).trans
          (adjacent_units h hp (k+3+m) h0 hb)

/-- No sequence in the plane satisfying the five lag identities admits
an antipodal shift. For the comparison in the paper one takes P = 3*g. -/
theorem no_plane_sequence (h : Lags x y) (hp : ∀ k, x (k+P) = -x k) : False := by
  have hex : ∃ k, dot (x (k+3)) (x (k+3)) = 1 := by
    by_cases hc : dot (x 3) (x 3) = 1
    · exact ⟨0,hc⟩
    · exact ⟨2,unit_after h hp 0 hc⟩
  obtain ⟨k,hk⟩ := hex
  have hb : dot (x (k+3+P)) (x (k+3+P)) = 1 := by
    rw [hp]
    change -_ * -_ + -_ * -_ = (1:ℝ)
    rw [neg_mul_neg, neg_mul_neg]
    exact hk
  have hf := same_unit h hp k hk P hb
  rw [hp] at hf
  exact opposite hk (Or.inl hf.symm)

/-- Two coordinates of a centered triple, whose third entry is -u.1-u.2. -/
noncomputable def meanDot (u v : Plane) :=
  (u.1*v.1+u.2*v.2+(u.1+u.2)*(v.1+v.2))/3

noncomputable def orth (u : Plane) : Plane :=
  (Real.sqrt 2*u.1/2,Real.sqrt 6*(u.1+2*u.2)/6)

noncomputable def twist (u : Plane) : Plane := (-u.2,u.1+u.2)

theorem orth_preserves (u v : Plane) : dot (orth u) (orth v) = meanDot u v := by
  unfold dot orth meanDot
  dsimp
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  linear_combination u.1*v.1/4*h2 + (u.1+2*u.2)*(v.1+2*v.2)/36*h6

theorem triple_shift (u : Plane) : orth (twist (twist (twist u))) = -orth u := by
  apply Prod.ext <;> simp only [orth,twist,Prod.fst_neg,Prod.snd_neg] <;> ring

/-- The planar conclusion with the cyclically shifted rows of (5)
and the mean inner products of (7). -/
theorem no_twisted_triples (g : ℕ) (u v : ℕ → Plane)
    (ht : ∀ k, u (k+g) = twist (u k))
    (hu : ∀ k, meanDot (u k) (u (k+2)) = 1)
    (hv : ∀ k, meanDot (u k) (u (k+3)) = 1)
    (h2 : ∀ k, meanDot (u k) (v (k+2)) = 1)
    (h3 : ∀ k, meanDot (u k) (v (k+3)) = 1)
    (h4 : ∀ k, meanDot (u k) (v (k+4)) = 1) : False := by
  have hg : Lags (orth ∘ u) (orth ∘ v) := by
    constructor <;> intro k <;> simp only [Function.comp_apply,orth_preserves]
    · exact hu k
    · exact hv k
    · exact h2 k
    · exact h3 k
    · exact h4 k
  apply no_plane_sequence (P:=3*g) hg
  intro k
  simp only [Function.comp_apply]
  rw [show k+3*g = k+g+g+g by omega, ht, ht, ht, triple_shift]

theorem borderline {a b : ℕ} (h : 1+3*(a-1) < a+b)
    (h' : b < 2*a) (ha : 2 ≤ a) : b = 2*a-1 := by omega

theorem successor {a m : ℕ} (h : 3 ≤ a) (hm : a ≤ 2*m) : 2 ≤ m := by omega

theorem cyclic_cost {g simple nonsimple extras : ℕ}
    (h : simple+nonsimple=g) (hs : simple ≤ nonsimple)
    (hc : 2*simple+(nonsimple-simple) ≤ extras) :
    g ≤ extras := by omega

#print axioms symm
#print axioms units
#print axioms opposite
#print axioms partner
#print axioms copy_pair
#print axioms triangle
#print axioms common
#print axioms step
#print axioms propagate
#print axioms change_unit
#print axioms unit_after
#print axioms adjacent_units
#print axioms same_unit
#print axioms no_plane_sequence
#print axioms orth_preserves
#print axioms triple_shift
#print axioms no_twisted_triples
#print axioms borderline
#print axioms successor
#print axioms cyclic_cost

end FiveTurns
