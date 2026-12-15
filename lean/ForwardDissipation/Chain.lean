module

public import ForwardDissipation.Eight

/-!
# From rates to the second clock

A rational alternative to the four-leaf star at each ring site. Four hidden
states form a path. Its continued fraction is a Schur elimination of four
nearest-neighbour equations, starting at the far end of the path.
-/

@[expose] public noncomputable section
namespace ForwardDissipation.Chain
open Eight Filter Topology

/-- Pairs are (outward rate, return rate), in order from the ring outwards. -/
abbrev Path := List (ℝ × ℝ)

def Positive : Path → Prop
  | [] => True
  | (p,q) :: tail => 0 < p ∧ 0 < q ∧ Positive tail

/-- A positive weight at the root extends to positive weights along the path. -/
def Balance (v : ℝ) : Path → Prop
  | [] => True
  | (p,q) :: tail => ∃ w : ℝ, 0 < w ∧ v*p = w*q ∧ Balance w tail

theorem balance {l : Path} (hp : Positive l) {v : ℝ} (hv : 0 < v) :
    Balance v l := by
  induction l generalizing v with
  | nil => trivial
  | cons e tail ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨v*p/q, by positivity, (div_mul_cancel₀ _ h₂.ne').symm, ih h₃ (by positivity)⟩

/-- Add the ring exit rate u+w to this quantity to get the reduced diagonal. -/
def load (t : ℝ) : Path → ℝ
  | [] => -t
  | (p,q) :: tail => -t + p * load t tail / (q + load t tail)

def Regular (t : ℝ) : Path → Prop
  | [] => True
  | (_,q) :: tail => 0 < q + load t tail ∧ Regular t tail

theorem regular_left {l : Path} {t s : ℝ} (hp : Positive l) (h : Regular s l)
    (ht : t ≤ s) : Regular t l ∧ load s l ≤ load t l := by
  induction l with
  | nil => exact ⟨trivial, neg_le_neg ht⟩
  | cons e tail ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨h₁,h₂,h₃⟩ := hp
    obtain ⟨h₄,h₅⟩ := h
    obtain ⟨hr,hm⟩ := ih h₃ h₅
    have hq : 0 < q + load t tail := h₄.trans_le (by gcongr)
    refine ⟨⟨hq,hr⟩, add_le_add (neg_le_neg ht) ?_⟩
    apply (div_le_div_iff₀ h₄ hq).mpr
    have hmul := mul_le_mul_of_nonneg_left hm (mul_pos h₁ h₂).le
    linarith only [hmul]

/-- Evaluate the same recursion without division. -/
def pair (t : ℝ) : Path → ℝ × ℝ
  | [] => (-t, 1)
  | (p,q) :: tail =>
    let z := pair t tail
    let d := q*z.2 + z.1
    (p*z.1 - t*d, d)

theorem clear_load {l : Path} {t : ℝ} (h : Regular t l) :
    0 < (pair t l).2 ∧ load t l * (pair t l).2 = (pair t l).1 := by
  induction l with
  | nil => simp [load, pair]
  | cons e tail ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨hq,hr⟩ := h
    obtain ⟨hd,he⟩ := ih hr
    simp only [pair, load]
    rw [← he, ← add_mul]
    refine ⟨mul_pos hq hd, ?_⟩
    field_simp
    ring

def four : Path :=
  [(1330071768 / 1501539895, 8503236596416 / 954418859635),
   (2111599159098009120 / 2454408622725115361,
     147001859911213459805600 / 18855013517114718281939),
   (11898255134151650912792256 / 35290095315678163984883575,
     218132291521926426220011776 / 38662219050715837743271175),
   (27975818061289687500000 / 933499182965667956773009,
     24875767399840 / 6004231623241)]

def u : ℝ := 4184865 / 465008
def w : ℝ := 51665 / 465008

theorem rates : 0 < u ∧ 0 < w ∧ u / w = 81 ∧ Positive four ∧ four.length = 4 := by
  norm_num [u, w, four, Positive]

theorem reversible : ∀ v : ℝ, 0 < v → Balance v four :=
  fun _ hv => balance rates.2.2.2.1 hv

theorem regular {t : ℝ} (ht : t ≤ 4) : Regular t four := by
  have h₄ : Regular 4 four := by norm_num [Regular, load, four]
  exact (regular_left rates.2.2.2.1 h₄ ht).1

set_option maxHeartbeats 1200000 in
theorem cleared (t : ℝ) :
    (pair t four).1 = (num t - den t) / 232504 ∧
    (pair t four).2 = den t / 2118265 := by
  simp only [four, pair, num, den]
  constructor <;> ring

theorem coefficient {t : ℝ} (ht : t ≤ 4) :
    (u + w + load t four) / w = b t := by
  have he := (clear_load (regular ht)).2
  rw [(cleared t).1, (cleared t).2] at he
  have hd := (den_pos ht).ne'
  unfold b u w
  field_simp
  linarith only [he]

/-- Section 6 for a three-site homogeneous ring, with the path above at each site. -/
def turn (f r : ℝ) (l : Path) (t : ℝ) : ℝ :=
  root (f/r) ((f+r+load t l)/r) ^ 3

theorem reference (t : ℝ) : turn 9 1 [] t = bare t := by
  unfold turn bare x a
  simp only [load, div_one]
  rw [show (9:ℝ) + 1 + -t = 10 - t by ring]

theorem realization {t : ℝ} (ht : t ≤ 4) : turn u w four t = delayed t := by
  unfold turn delayed y
  rw [rates.2.2.1, coefficient ht]

/-- Concrete positive rates, with four reversible hidden states per site.
The moments here are derivatives of the turn transforms defined above. -/
theorem witness :
    (∀ i : ℕ, i ≤ 8 → iteratedDeriv i (turn u w four) 0 =
      iteratedDeriv i (turn 9 1 []) 0) ∧
    iteratedDeriv 9 (turn u w four) 0 ≠ iteratedDeriv 9 (turn 9 1 []) 0 ∧
    turn 9 1 [] 4 = 27 ∧ turn u w four 4 = 729 ∧
    3 * Real.log (u/w) = 2 * (3 * Real.log (9/1)) := by
  have he : turn u w four =ᶠ[𝓝 0] delayed := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 4)] with t ht
    exact realization ht.le
  rw [funext reference, realization le_rfl, rates.2.2.1, div_one]
  refine ⟨fun i hi => ?_, ?_, edge.2.2.1, edge.2.2.2, cost.2.1⟩
  · rw [he.iteratedDeriv_eq, eight_moments.1 i hi]
  · rw [he.iteratedDeriv_eq]
    exact eight_moments.2

end ForwardDissipation.Chain
