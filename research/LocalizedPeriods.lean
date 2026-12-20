import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Extracts from Localized-Periods.tex. The continuation and arc estimates,
   application of the Fourier support restrictions and comparison of the
   stochastic models in the main theorem are treated on paper. -/
namespace LocalizedPeriods


theorem period_budget (D p r q : ℕ) (hd : 0 < D) (hq : 38*D ≤ q)
    (hr : q-D ≤ r) (he : r < p) (hp : p ≤ q) :
    37*D ≤ r ∧ q ≤ 2*(q-D-1)+1 ∧ 1 ≤ p-r ∧ p-r ≤ D ∧ p.gcd r ≤ p-r := by
  have ht := Nat.le_of_dvd (show 0 < p-r by omega)
    (Nat.dvd_sub (Nat.gcd_dvd_left p r) (Nat.gcd_dvd_right p r))
  omega

theorem shift_windows (p r e L D a b : ℕ) (hp : p ≤ L+D) (hr : L ≤ r)
    (he : p = r+e) (ha : D ≤ a) (hb : D ≤ b) :
    p-L ≤ a ∧ r-L ≤ a-e ∧ r-L ≤ b ∧ p-L ≤ b+e ∧ e ≤ a := by omega

theorem separation (D k l t j : ℤ) (hD : 1 ≤ D) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hj : k+l+3*D-2 < j) (hj' : j < t-(k+l+3*D-2)) :
    k+2*D-1 < j+(1-l-D) ∧ j+D < t+1-l-2*D ∧ k+D ≤ j ∧ j ≤ t-1-D := by omega

theorem root_counts (D k t : ℕ) (hD : 0 < D) (ht : 37*D ≤ t)
    (hk : k ≤ 5*D) :
    2*(k+D-1) ≤ 12*D ∧ 2*D < t-12*D ∧ 5*D < t-2*D ∧ 2*D+1 ≤ t-4*D := by omega

/-- Once the second equation has been translated by b, the two blocks
    are disjoint and both avoid h. -/
theorem opposite_sides (D k g h f : ℕ) (hg : g ≤ D) (hk : k ≤ D+1)
    (hk' : 1 ≤ k) (hh : k ≤ h) (hh' : h < k+g) (hf : 1 ≤ f) (hf' : f ≤ g) :
    h+1 ≤ D+g+1 ∧ f+k ≤ D+g+1 ∧ k-1 < h ∧ h < h+f ∧ h+f+k-1 ≤ 4*D := by omega

variable {K I J : Type*} [Field K]

/-- Simultaneous coefficient comparison for the two placements on page 6.
    The central column is indexed by none, the two side blocks by inl/inr. -/
theorem eliminate_both [Fintype I] (U : Option (I ⊕ I) → J → K)
    (hU : LinearIndependent K U) (β : J → K) (a b : K) (c d : I → K)
    (h₁ : ∀ j, (β j-a)*U none j = ∑ i, c i * U (some (.inl i)) j)
    (h₂ : ∀ j, (β j-b)*U none j = ∑ i, d i * U (some (.inr i)) j) :
    a = b ∧ c = 0 ∧ d = 0 ∧ ∀ j, U none j ≠ 0 → β j = a := by
  let f : Option (I ⊕ I) → K
    | none => a-b
    | some (.inl i) => c i
    | some (.inr i) => -d i
  have hf : ∑ i, f i • U i = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    ext j
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.zero_apply, neg_mul, Finset.sum_neg_distrib, ← h₁, ← h₂]
    ring
  have h := Fintype.linearIndependent_iff.mp hU f hf
  have hc : c = 0 := funext fun i => h (some (.inl i))
  have hd : d = 0 := funext fun i => neg_eq_zero.mp (h (some (.inr i)))
  refine ⟨sub_eq_zero.mp (h none), hc, hd, ?_⟩
  intro j hj
  have he := h₁ j
  simp only [hc, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hj)

theorem opposite_gaps (a b D e : ℕ) (ha : D < a) (hab : a ≤ b)
    (he : 0 < e) (he' : e ≤ D) :
    0 < a-e ∧ b+e > max a b ∧ a-e+(b+e) = a+b := by omega

theorem arc_bound (m H D N n : ℕ) (hD : 0 < D) (hH : H ≤ D)
    (hm : 37*D ≤ m*H) (hn : n ≤ m) (hN : m*H ≤ N*H + 2*D)
    (harc : 3*N ≤ 2*n+12) : False := by
  have hc := Nat.mul_le_mul_right H harc
  have he := Nat.mul_le_mul_right H hn
  rw [mul_assoc, add_mul, mul_assoc] at hc
  omega

theorem product_identity (U : K → K) (η ζ z : K) (hη : η ≠ 0) :
    (U (η/z) * U z) * (U ((ζ/η)/(z/η)) * U (z/η)) =
      (U (ζ/z) * U z) * (U (1/(z/η)) * U (z/η)) := by
  rw [div_div_div_cancel_right₀ hη, one_div, inv_div]
  ring


/-- A linear combination of rotated Laurent polynomials is the constant 1.
    The columns are powers 0,...,n-1 shifted down by mid. -/
theorem recover_constant {n : ℕ} (z c : Fin n → K) (mid : Fin n)
    (hinj : Function.Injective z) (hz : ∀ j, z j ≠ 0) (hc : c mid ≠ 0) :
    ∃ w : Fin n → K, ∀ x : K,
      ∑ j, w j * ∑ i, c i * (x*z j) ^ ((i.val:ℤ)-mid.val) = 1 := by
  let b : Fin n → K := fun i => if i=mid then (c mid)⁻¹ else 0
  have hv : IsUnit (Matrix.vandermonde z).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  obtain ⟨v,hv'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hv b
  have he (i : Fin n) : ∑ j, z j ^ i.val * v j = b i := by
    simpa only [Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.transpose_apply,
      Matrix.vandermonde_apply] using congrFun hv' i
  refine ⟨fun j => v j * z j ^ mid.val, ?_⟩
  intro x
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : Fin n) : (∑ j, v j * z j ^ mid.val *
      (c i * (x*z j) ^ ((i.val:ℤ)-mid.val))) =
      c i * x ^ ((i.val:ℤ)-mid.val) * b i := by
    rw [← he i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_zpow, zpow_sub₀ (hz j), zpow_natCast, zpow_natCast]
    field_simp [hz j]
  simp_rw [h]
  rw [Finset.sum_eq_single_of_mem mid (Finset.mem_univ _)]
  · simp [b,hc]
  · intro j _ hj
    simp [b,hj]

/-- Stability under linear combinations fills the missing roots in (14).
    In the application V consists of functions supported in a prescribed
    Laurent band, with all functions restricted to the same circle. -/
theorem fill_missing [Fintype I] (V : Submodule K (J → K)) (P : J → K)
    (C : I → J → K) (w : I → K) (hc : ∀ j, ∑ i, w i * C i j = 1)
    (hp : ∀ i, (fun j => P j * C i j) ∈ V) : P ∈ V := by
  have he : P = ∑ i, w i • (fun j => P j * C i j) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      P j = P j * ∑ i, w i * C i j := by rw [hc, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
  rw [he]
  exact V.sum_mem fun i _ => V.smul_mem _ (hp i)

theorem twisted_zero {n : ℕ} (z x y : Fin n → K)
    (hz : Function.Injective z)
    (h : ∀ j, ∑ i, x i * y i * z j ^ i.val = 0) :
    ∀ i, x i ≠ 0 → y i = 0 := by
  have he : (fun i => x i * y i) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hz h
  exact fun i hi => (mul_eq_zero.mp (congrFun he i)).resolve_left hi

theorem diameter (D t a b : ℤ) (ht : 37*D ≤ t)
    (ha : -(12*D) ≤ a) (hb : b ≤ 12*D)
    (hd : min (b-a) (t-(b-a)) ≤ 12*D) : b-a ≤ 12*D := by omega

theorem first_square (D g : ℕ) (hg : g ≤ D) (hd : 0 < D) :
    1+(D+g+1)+3*D-2 ≤ 5*D ∧ D+g+1 ≤ 5*D := by omega

theorem second_square (D k e : ℕ) (he : e ≤ D) (hd : 0 < D) (hk : k ≤ 4*D) :
    k+e ≤ 5*D ∧ k+k+3*D-2 < 11*D ∧ 1+(k+e)+3*D-2 < 8*D ∧
    11*D-k ≥ 5*D ∧ 13*D-e > 11*D ∧ 13*D-8*D ≥ k+D := by omega


/-- A support test in the window bounded by the neighboring copies.
    All sequences are lifted to integer indices. -/
def Window (t a b : ℤ) (x : ℤ → K) : Prop :=
  ∀ j, b-t < j → j < t+a → x j ≠ 0 → a ≤ j ∧ j ≤ b

def corr (l : ℤ) (u v : ℤ → K) (j : ℤ) :=
  ∑ i ∈ Finset.Icc 0 l, u i * v (i+j)

/-- The terms at a-l and b are single products, even when the
    autocorrelation has cancellations at intermediate lags. -/
theorem extreme_pair (t l a b : ℤ) (u v : ℤ → K)
    (hv : Window t a b v) (hl : 0 ≤ l) (hab : a ≤ b) (ht : b-a+l < t) :
    corr l u v (a-l) = u l * v a ∧ corr l u v b = u 0 * v b := by
  constructor
  · unfold corr
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_Icc.mpr ⟨hl, le_rfl⟩)]
    · rw [show l+(a-l)=a by omega]
    · intro i hi hi'
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
      have hz : v (i+(a-l)) = 0 := by
        by_contra hn
        have := hv (i+(a-l)) (by omega) (by omega) hn
        omega
      rw [hz,mul_zero]
  · unfold corr
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩)]
    · rw [zero_add]
    · intro i hi hi'
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
      have hz : v (i+b) = 0 := by
        by_contra hn
        have := hv (i+b) (by omega) (by omega) hn
        omega
      rw [hz,mul_zero]

theorem localize_labels (t D l : ℤ) (u : ℤ → K) (ht : 37*D ≤ t)
    (hD : 0 < D) (hl : 0 ≤ l) (hl' : l ≤ 12*D)
    (hu : Window t 0 l u) (h₀ : u 0 ≠ 0) (h₁ : u l ≠ 0)
    (hC : Window t (-D) D (corr l u u)) : l ≤ D := by
  have h := (extreme_pair t l 0 l u u hu hl hl (by omega)).2
  exact (hC l (by omega) (by omega) (h.symm ▸ mul_ne_zero h₀ h₁)).2

theorem localize_tests (t D l k a b : ℤ) (u v : ℤ → K)
    (ht : 37*D ≤ t) (hl : 0 ≤ l) (hl' : l ≤ D) (hk : 1 ≤ k) (hk' : k ≤ 4*D)
    (ha : -13*D ≤ a) (hb : b ≤ 13*D) (hab : a ≤ b)
    (hv : Window t a b v) (h₀ : u 0 ≠ 0) (h₁ : u l ≠ 0)
    (h₂ : v a ≠ 0) (h₃ : v b ≠ 0)
    (hC : Window t (1-k-D) D (corr l u v)) :
    1-k-D+l ≤ a ∧ b ≤ D := by
  obtain ⟨hlow, hhigh⟩ := extreme_pair t l a b u v hv hl hab (by omega)
  have hl' := hC (a-l) (by omega) (by omega) (hlow.symm ▸ mul_ne_zero h₁ h₂)
  have hh' := hC b (by omega) (by omega) (hhigh.symm ▸ mul_ne_zero h₀ h₃)
  omega

theorem regular_budget (D t a b : ℤ) (ht : 37*D ≤ t) (hD : 1 ≤ D)
    (ha : 2*D+1 ≤ a) (ha' : a ≤ 3*D+1) (hb : 3*D ≤ b) (hb' : b ≤ 4*D) :
    a+b ≤ 8*D ∧ 29*D ≤ t-a-b ∧ D+1 ≤ a-D ∧ t-b+D ≤ t-2*D := by omega

theorem extended_regular (i D t n e : ℤ) (hD : 1 ≤ D) (he : e ≤ D)
    (hi : D+1 ≤ i) (hi' : i+n ≤ t-2*D) (hn : 1 ≤ n) (hn' : n ≤ 2*D) :
    n+D ≤ 4*D ∧ D < i ∧ i < t+1-(n+D)-D ∧ i+e < t := by omega

theorem marker_budget (i D e d t n j r : ℤ)
    (hd : d ≤ 8*D) (ht : 37*D ≤ t) (he : e ≤ D)
    (hi : t-d-e < i) (hi' : i < t) (hn : 8*D ≤ n) (hn' : n < 8*D+e)
    (hr : 0 ≤ r) (hr' : r < e) (hj : j ≤ 2*D) :
    1 ≤ i+n+e+r-t ∧ i+n+e+r-t ≤ 8*D+3*e ∧
    8*D+3*e+j < t-d ∧ n+e+r+j ≤ 13*D := by omega


/-- The four types of endpoints account for all t starts. The second
    range can be read in reverse from M, making its offset fixed. -/
theorem count_endpoints (M d n e : ℕ) (hd : 0 < d) (hn : d ≤ n)
    (he : n+e ≤ M) :
    (M-n+1)+(n-d+1)+2*(d-1) = M+d ∧
    M-n+1 = e+(M-(n+e)+1) ∧ n+e-d+1 = e+(n-d+1) := by omega

theorem prepend_period (f : ℕ → K) (e n : ℕ) (hf : ∀ j, f (e+j) = f j) :
    ∑ i ∈ Finset.range (e+n), f i =
      ∑ i ∈ Finset.range e, f i + ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_range_add]
  simp_rw [hf]

/-- The partial-overlap sum P has already been matched by its interior
    endpoint. The first and second sums are the missing and covering starts. -/
theorem count_slope (f g : ℕ → K) (M d n e : ℕ) (P : K)
    (hn : d ≤ n) (he : n+e ≤ M)
    (hf : ∀ j, f (e+j) = f j) (hg : ∀ j, g (e+j) = g j) :
    ((∑ i ∈ Finset.range (M-(n+e)+1), f i) +
      (∑ i ∈ Finset.range (n+e-d+1), g i) + P) -
    ((∑ i ∈ Finset.range (M-n+1), f i) +
      (∑ i ∈ Finset.range (n-d+1), g i) + P) =
    ∑ i ∈ Finset.range e, (g i-f i) := by
  rw [show M-n+1 = e+(M-(n+e)+1) by omega,
      show n+e-d+1 = e+(n-d+1) by omega,
      prepend_period f e _ hf, prepend_period g e _ hg, Finset.sum_sub_distrib]
  ring

/-- The geometric scale itself is unique from the four observed values.
    The two affine functions may have different slopes. -/
theorem four_scales (x y a b c d : K) (ha : a ≠ 0) (hx : x ≠ 0)
    (h₀ : a = c) (h₁ : x*(a+b) = y*(c+d))
    (h₂ : x^2*(a+2*b) = y^2*(c+2*d))
    (h₃ : x^3*(a+3*b) = y^3*(c+3*d)) : x = y := by
  by_contra hn
  have h : (x-y)^2*a+2*x*(x-y)*b = 0 := by
    linear_combination h₂ - 2*y*h₁ + y^2*h₀
  have h' : x*((x-y)^2*(a+b)+2*x*(x-y)*b) = 0 := by
    linear_combination h₃ - 2*y*h₂ + y^2*h₁
  have he : (x-y)^2*b = 0 := by
    linear_combination ((mul_eq_zero.mp h').resolve_left hx) - h
  have hz := pow_ne_zero 2 (sub_ne_zero.mpr hn)
  rw [(mul_eq_zero.mp he).resolve_left hz, mul_zero, add_zero] at h
  exact ha ((mul_eq_zero.mp h).resolve_left hz)

theorem marker_mean [Fintype J] (A B C : J → K) (τ : Equiv.Perm J)
    (hC : ∀ j, C j = A j * B (τ j)) :
    ∑ j, (A j-1)*B (τ j) = (∑ j, C j) - ∑ j, B j := by
  simp_rw [sub_mul,one_mul,← hC]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp τ B]

/-- Unmarked starts impose no restrictions on the following probe. -/
theorem marker_probe [Fintype I] [Fintype J] (W : J → K)
    (F : J → I → K) (f : I → K)
    (hf : ∀ j, W j ≠ 0 → ∃ τ : Equiv.Perm I, ∀ i, F j i = f (τ i)) :
    ∑ j, ∑ i, W j * F j i = (∑ j, W j) * ∑ i, f i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  by_cases hj : W j = 0
  · simp [hj]
  · obtain ⟨τ,hτ⟩ := hf j hj
    simp_rw [hτ,Equiv.sum_comp τ f]

theorem probe_identified (p r w v a b : K) (hw : w ≠ 0) (hr : r ≠ 0)
    (h : r*w = p*v) (he : r*(w*a) = p*(v*b)) : a = b := by
  rw [← mul_assoc, ← mul_assoc, ← h] at he
  exact mul_left_cancel₀ (mul_ne_zero hr hw) he

theorem singleton_split (x a b u v : K)
    (hu : u = x*a) (hv : v = x*b) : u*b = v*a := by rw [hu,hv]; ring

theorem telescope (F γ : ℕ → K) (a z : K) (D : ℕ)
    (h₀ : F D = z^D * a * γ D)
    (h : ∀ n, D ≤ n → F (n+1)*γ n = F n*z*γ (n+1))
    (hg : ∀ n, γ n ≠ 0) :
    ∀ n, D ≤ n → F n = z^n * a * γ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₀
  | succ n hn ih =>
    apply mul_right_cancel₀ (hg n)
    rw [h n hn,ih,pow_succ]
    ring

theorem endpoint_normalization (a b c d : K) (ha : a ≠ 0) (hd : d ≠ 0)
    (he : a*d = (a*c)*(b*d)) : b*c = 1 := by
  have h : a*d*(b*c-1) = 0 := by linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ha hd))

theorem mean_endpoint_product [Fintype I] (a b : I → K)
    (τ : I → Equiv.Perm I) :
    ∑ j, ∑ i, a i * b (τ i j) = (∑ i, a i) * ∑ j, b j := by
  rw [Finset.sum_comm, Finset.sum_mul]
  simp_rw [← Finset.mul_sum, Equiv.sum_comp]

theorem covering (a b c d E Y : K)
    (hY : Y = c*b*E) : a*b*E*c*d = Y*a*d := by rw [hY]; ring

theorem triple_marks (D M l : ℕ) (hM : 29*D ≤ M)
    (hl : l ≤ 2*D) : 3*D < M-2*l+1 := by omega


/-- Equation (17), once the potential nonzero square has forced (8). -/
theorem square_from_shifts [Fintype I] [Fintype J] (d : I → J → K)
    (a : I → K) (v x : J → K)
    (hv : ∀ j, v j = ∑ i, a i * d i j)
    (hx : ∀ i, ∑ j, d i j * x j^2 = 0) :
    ∑ j, v j * x j^2 = 0 := by
  simp_rw [hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hx, mul_zero, Finset.sum_const_zero]

/-- Expansion in the difference at a remote position. -/
theorem triple_from_pairs [Fintype J] (u x y z : J → K)
    (hx : ∑ i, u i*x i*z i = 0) (hy : ∑ i, u i*y i*z i = 0) :
    ∑ i, u i*(x i-y i)*z i = 0 := by
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, hx, hy, sub_self]

/-- Fixed norm of the two affine combinations and a common norm force
    the quadratic over the constant field in the last paragraph. -/
theorem norm_quadratic (r a b x y : K) (hr : r ≠ 0) (hr' : r ≠ 1)
    (hp : x*y = a) (hq : (1-r+r*x)*(1-r+r*y) = b) :
    x^2 - ((b-(1-r)^2-r^2*a)/(r*(1-r))) * x + a = 0 := by
  have h : x+y = (b-(1-r)^2-r^2*a)/(r*(1-r)) := by
    apply (eq_div_iff (mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm hr')))).mpr
    linear_combination hq - r^2*hp
  rw [← h]
  linear_combination -hp

end LocalizedPeriods

#print axioms LocalizedPeriods.period_budget
#print axioms LocalizedPeriods.shift_windows
#print axioms LocalizedPeriods.separation
#print axioms LocalizedPeriods.root_counts
#print axioms LocalizedPeriods.opposite_sides
#print axioms LocalizedPeriods.eliminate_both
#print axioms LocalizedPeriods.opposite_gaps
#print axioms LocalizedPeriods.arc_bound
#print axioms LocalizedPeriods.product_identity
#print axioms LocalizedPeriods.recover_constant
#print axioms LocalizedPeriods.fill_missing
#print axioms LocalizedPeriods.twisted_zero
#print axioms LocalizedPeriods.diameter
#print axioms LocalizedPeriods.first_square
#print axioms LocalizedPeriods.second_square
#print axioms LocalizedPeriods.extreme_pair
#print axioms LocalizedPeriods.localize_labels
#print axioms LocalizedPeriods.localize_tests
#print axioms LocalizedPeriods.regular_budget
#print axioms LocalizedPeriods.extended_regular
#print axioms LocalizedPeriods.marker_budget
#print axioms LocalizedPeriods.count_endpoints
#print axioms LocalizedPeriods.prepend_period
#print axioms LocalizedPeriods.count_slope
#print axioms LocalizedPeriods.four_scales
#print axioms LocalizedPeriods.marker_mean
#print axioms LocalizedPeriods.marker_probe
#print axioms LocalizedPeriods.probe_identified
#print axioms LocalizedPeriods.singleton_split
#print axioms LocalizedPeriods.telescope
#print axioms LocalizedPeriods.endpoint_normalization
#print axioms LocalizedPeriods.mean_endpoint_product
#print axioms LocalizedPeriods.covering
#print axioms LocalizedPeriods.triple_marks
#print axioms LocalizedPeriods.square_from_shifts
#print axioms LocalizedPeriods.triple_from_pairs
#print axioms LocalizedPeriods.norm_quadratic
