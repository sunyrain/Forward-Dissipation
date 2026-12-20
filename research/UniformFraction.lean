import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Selected steps of Uniform-Fraction.tex. The spectral argument, the
   preceding papers and the complete identification result are on paper. -/

namespace UniformFraction

theorem window (q p D : ℕ) (hq : 512*D ≤ q)
    (hp : p ≤ q) (hl : q-D < p) (hd : 1 ≤ D) :
    511*D < p ∧ 511*(p-(q-D)) < p ∧ 501*(p-(q-D)) < p := by omega

/-- In (3) the possible extra exponents lie on opposite sides for the
    original and the reversed product. -/
theorem support_intersection (x y k l D e t : ℤ)
    (ht : 511*D ≤ t) (he : e ≤ D)
    (hk : k ≤ 8*D) (hl : l ≤ 8*D)
    (h1 : 1-l-D-e ≤ x) (h2 : x ≤ k+D-1)
    (h3 : 1-l-D ≤ y) (h4 : y ≤ k+D-1+e)
    (hs : x=y ∨ x=y+t ∨ x=y-t) :
    1-l-D ≤ x ∧ x ≤ k+D-1 := by omega

theorem directed_bands (k l D j t : ℤ)
    (hD : 1 ≤ D) (hk : k ≤ 8*D) (hl : l ≤ 8*D)
    (hj : 19*D < j) (hu : j < t-19*D) :
    k+2*D-1 < j+1-l-D ∧ j+D < t+1-l-2*D := by omega

theorem root_budget (D t : ℕ) (ht : 511*D ≤ t) (hd : 1 ≤ D) :
    8*D < t-8*D ∧ 8*D < t-36*D ∧ 8*D+1 ≤ t-16*D ∧ 2*(76*D) < t := by omega

theorem regular_interval (t a b D e : ℕ) (hd : 0 < D) (ht : 511*D ≤ t)
    (he : e ≤ D) (ha : 81*D ≤ a) (hb : 81*D ≤ b)
    (ha' : a ≤ 82*D) (hb' : b ≤ 82*D) :
    76*D+3*D+e < min a b ∧ a+b+D ≤ 168*D ∧
    347*D ≤ t-(a+b) ∧ 2*(168*D+e-1)+e+4*D < t-(a+b) := by omega

theorem atom_bound (s c k : ℕ) (h1 : s ≤ k+c) (h2 : 2*c ≤ k) :
    2*s ≤ 3*k := by omega

theorem growth (s : ℕ) (v : ℕ → ℕ) (t : ℕ)
    (h : v 1=s) (hstep : ∀ j, 1 ≤ j → j+1 < t → 3*v j+2*s ≤ 3*v (j+1))
    (j : ℕ) (hj : 1 ≤ j) (ht : j < t) :
    (2*j+1)*s ≤ 3*v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h0 : j=0
    · subst j
      rw [h]
    have hu := hstep j (by omega) ht
    have hl := ih (by omega) (by omega)
    simp only [add_mul,mul_add,one_mul,mul_one,mul_assoc] at hl ⊢
    omega

theorem diameter (a b t r s v w : ℕ)
    (h : a+b+1=t) (hv : (2*a+1)*s ≤ 3*v) (hw : (2*b+1)*s ≤ 3*w)
    (hs : v+w ≤ r) : 2*t*s ≤ 3*r := by
  subst t
  simp only [add_mul,mul_add,mul_one,one_mul,mul_assoc] at hv hw ⊢
  omega


theorem radii (n j : ℕ) (hn : 500 ≤ n) (ha : n/12 ≤ j) (hb : j < n/4-1) :
    let k := (n-2*j)/4-1
    j+2*k < n/2 ∧ 2*(n/4-1) < n/2 ∧ 1 ≤ k ∧
      n-2*j ≤ 2*(2*k+1)+6 ∧ 2*j ≤ n/2-4 ∧ 1 ≤ j := by
  dsimp
  omega

theorem density_endpoint (n : ℕ) (hn : 500 ≤ n) :
    3*100*n < 19*99*(2*(n/12)+1) ∧
    n ≤ 6*((n/4-1)-n/12)+12 ∧ 3*(n/12+(n/4-1)-1)+6 ≤ n := by omega

theorem auxiliary (n j : ℝ) (hn : 500 ≤ n)
    (hj : j ≤ n/4) (hl : 0 ≤ j) :
    0.08 < 0.33*(1/2-j/n-3/n) ∧
    126*0.33*(1/2-j/n-3/n) / (0.92*n) < 0.05 := by
  have he : 0 < n := by linarith
  constructor
  · field_simp
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have ht : 0 ≤ j/n := div_nonneg hl he.le
    have hu : 0 ≤ 3/n := by positivity
    linarith

theorem auxiliary_mean (n j : ℝ) (hn : 500 ≤ n) (hj : j ≤ n/6-1) :
    0.108 < 0.33*(1/2-j/n-3/n) := by
  have he : 0 < n := by linarith
  field_simp
  linarith

theorem positive_log :
    Real.log (19/2) < 2.28 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2.28 by norm_num) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_bound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 0.05) :
    x ≤ 1.05 * Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have hl := Real.log_nonneg (show 1 ≤ 1+x by linarith)
  have hi := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hi
  nlinarith [mul_le_mul_of_nonneg_right hu hl]

theorem auxiliary_sum (n m s : ℝ) (hn : 500 ≤ n)
    (hm : n/6-2 ≤ m) (hs : 0.108*m ≤ s) :
    2.28*1.05 < 126*s/(0.92*n) := by
  apply (lt_div_iff₀ (by linarith : 0 < 0.92*n)).mpr
  linarith

/-- Telescoping the increases without assuming they are constant. -/
theorem one_radius (m : ℕ) (ρ T : ℕ → ℝ)
    (hp : ∀ j, 0 < ρ j)
    (h0 : 1/19 ≤ ρ 0) (hm : ρ m ≤ 1/2)
    (ht : ∀ i < m, 0 ≤ T i ∧ T i ≤ 0.05)
    (hT : 2.28*1.05 < ∑ i ∈ Finset.range m, T i) :
    ∃ i < m, ρ (i+1) ≤ (1+T i)*ρ i := by
  by_contra! he
  have hs : ∑ i ∈ Finset.range m, T i ≤
      ∑ i ∈ Finset.range m, 1.05*(Real.log (ρ (i+1))-Real.log (ρ i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hl := Finset.mem_range.mp hi
    have hu := ht i hl
    have hlog := Real.log_le_log (show 0 < (1+T i)*ρ i by
      exact mul_pos (by linarith [hu.1]) (hp i)) (he i hl).le
    rw [Real.log_mul (by linarith [hu.1] : 1+T i ≠ 0) (hp i).ne'] at hlog
    linarith [log_bound (T i) hu.1 hu.2]
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => Real.log (ρ i))] at hs
  have htop : ρ m/ρ 0 ≤ 19/2 := (div_le_iff₀ (hp 0)).mpr (by linarith)
  have hz := Real.log_le_log (div_pos (hp m) (hp 0)) htop
  rw [Real.log_div (hp m).ne' (hp 0).ne'] at hz
  linarith [positive_log]


theorem character_mass (ρ σ c : ℝ) (hs : 0 < σ)
    (h : ρ*σ^2 ≤ c*(σ-σ^2)) :
    ρ*σ ≤ c*(1-σ) := by
  apply (mul_le_mul_iff_left₀ hs).mp
  linarith

theorem both_translates (n ρ σ c d a : ℝ)
    (hc : 0 < c) (hn : 0 < n) (hs : σ < 1)
    (hf : ρ*σ ≤ c*(1-σ)) (hg : n*d*(1-σ) ≤ 126*ρ*σ)
    (ht : a*c ≤ d) : n*a ≤ 126 := by
  apply (mul_le_mul_iff_left₀ (mul_pos hc (sub_pos.mpr hs))).mp
  have he := mul_le_mul_of_nonneg_right ht (mul_pos hn (sub_pos.mpr hs)).le
  linarith

theorem narrow_angle (n s c θ : ℝ) (hn : 500 ≤ n)
    (h0 : 0 ≤ s) (h1 : s^2+c^2=1) (h2 : n*s ≤ 126)
    (h3 : 2*(1-c) ≤ 0.504^2) (h4 : θ*c ≤ s) (h5 : 0 ≤ θ) :
    0.96 < c ∧ n*θ < 6*22 := by
  have hs : s ≤ 0.252 := by nlinarith
  have hc : 0.96 < c := by
    by_contra! h
    have hp : 0 ≤ c := by linarith
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hs), mul_nonneg hp (sub_nonneg.mpr h)]
  have hu : 0.96*θ ≤ s := by nlinarith
  exact ⟨hc, by linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ n by linarith)]⟩

theorem lift_diameter (u n N t : ℕ)
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hb : u*n ≤ 22*N)
    (ht : 198*t*N ≤ 900*u*n) :
    t ≤ 100 := by
  have hl : 0 < N := by nlinarith
  have he : 198*t*N ≤ 900*(22*N) := by linarith
  by_contra! h
  have hu' := Nat.mul_le_mul_right N (show 101 ≤ t by omega)
  rw [mul_assoc] at he
  omega

theorem window_projection (n u N b : ℕ) (hn : 500 ≤ n)
    (hu : u*n ≤ 22*N) (hb : 511*b ≤ N+511)
    (h : N < n+2*u+b) : 100*N < 111*n := by
  have hs := Nat.mul_le_mul_left u hn
  rw [mul_comm u 500] at hs
  omega

theorem width_one (n u N t : ℕ) (hn : 500 ≤ n)
    (hu : 1 ≤ u) (ht : t ≤ 100) (hN : 100*N < 111*n)
    (h : u*n ≤ N+2*t*u) : u=1 := by
  by_contra! hne
  have he := Nat.mul_le_mul_right u (show 2*t ≤ 200 by omega)
  have hl := Nat.mul_le_mul_left (n-200) (show 2 ≤ u by omega)
  rw [Nat.sub_mul n 200 u, mul_comm n u, mul_comm _ 2] at hl
  omega

theorem final_diameter (n N t : ℕ) (hn : 500 ≤ n) (ht : t ≤ 100)
    (h : n ≤ N+2*t) (hc : 198*t*N ≤ 900*n) :
    t ≤ 4 ∧ 492 ≤ N := by
  rw [mul_assoc] at hc
  have hs : t ≤ 7 := by
    by_contra! he
    have hp := Nat.mul_le_mul_right N (show 8 ≤ t by omega)
    omega
  have h4 : t ≤ 4 := by
    by_contra! he
    have hp := Nat.mul_le_mul_right N (show 5 ≤ t by omega)
    omega
  omega


section Paths

variable {I G F C : Type*} [AddCommGroup G] [AddCommGroup F] [CommGroup C]

def endpoint (step : I → G) (l : List I) := (l.map step).sum

def weight (ξ : I → C) (l : List I) := (l.map ξ).prod

theorem endpoint_append (step : I → G) (l m : List I) :
    endpoint step (l++m) = endpoint step l + endpoint step m := by simp [endpoint]

theorem weight_append (ξ : I → C) (l m : List I) :
    weight ξ (l++m) = weight ξ l * weight ξ m := by simp [weight]

theorem height_bound (b : I → ℤ) (u : ℤ)
    (h : ∀ i, -u ≤ b i ∧ b i ≤ u) (l : List I) :
    -(l.length:ℤ)*u ≤ endpoint b l ∧ endpoint b l ≤ (l.length:ℤ)*u := by
  induction l with
  | nil => simp [endpoint]
  | cons i l ih =>
    have hl := h i
    rw [List.length_cons]
    push_cast
    have hsum : endpoint b (i::l) = b i + endpoint b l := by simp [endpoint]
    rw [hsum]
    constructor <;> linarith [ih.1,ih.2,hl.1,hl.2]

/-- Add copies of a maximal-height letter when the two lifts differ by
    a nonnegative multiple of that letter. The cost at most doubles. -/
theorem rectify (a : I → G) (b : I → ℤ) (ξ : I → C) (e : I)
    (he : ξ e=1) (hu : 0 < b e) (hb : ∀ i, -(b e) ≤ b i ∧ b i ≤ b e)
    (short : ∀ l m : List I, l.length + m.length ≤ 402 →
      endpoint a l = endpoint a m → endpoint b l = endpoint b m →
        weight ξ l = weight ξ m)
    (l m : List I) (k : ℕ) (hl : l.length + m.length ≤ 201)
    (ha : endpoint a l = endpoint a m + k • a e)
    (hd : endpoint b l = endpoint b m + k • b e) :
    weight ξ l = weight ξ m := by
  have hcost : k ≤ l.length + m.length := by
    have h1 := (height_bound b _ hb l).2
    have h2 := (height_bound b _ hb m).1
    rw [nsmul_eq_mul] at hd
    have hk : (k:ℤ) ≤ (l.length:ℤ) + m.length := by
      apply (mul_le_mul_iff_left₀ hu).mp
      linarith
    omega
  have h := short l (m++List.replicate k e) (by
    simp only [List.length_append, List.length_replicate]
    omega) (by simpa [endpoint] using ha) (by simpa [endpoint] using hd)
  simpa [weight,he] using h

/-- A short comparison for every pair of paths to the same vertex implies
    the existence of a character with the prescribed single-step values. -/
theorem path_character (step : I → F) (ξ : I → C)
    (path : F → List I) (hp : ∀ v, endpoint step (path v)=v)
    (hlen : ∀ v, (path v).length ≤ 100)
    (h : ∀ l m : List I, l.length + m.length ≤ 201 →
       endpoint step l = endpoint step m → weight ξ l = weight ξ m) :
    ∃ f : F → C, f 0 = 1 ∧ (∀ v w, f (v+w)=f v*f w) ∧ ∀ i, f (step i)=ξ i := by
  let f := fun v => weight ξ (path v)
  have h0 : f 0=1 := by
    have hc := h (path 0) [] (by simpa using (hlen 0).trans (by decide : 100 ≤ 201))
      (by rw [hp]; simp [endpoint])
    exact hc
  have hs : ∀ v i, f (v+step i)=f v*ξ i := by
    intro v i
    have hc := h (path (v+step i)) (path v++[i]) (by
      have h1 := hlen v
      have h2 := hlen (v+step i)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega) (by rw [hp,endpoint_append,hp]; simp [endpoint])
    rw [weight_append] at hc
    simpa only [f,weight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using hc
  have he : ∀ l v, f (v+endpoint step l)=f v*weight ξ l := by
    intro l
    induction l with
    | nil => simp [endpoint, weight]
    | cons i l ih =>
      intro v
      have h1 : endpoint step (i::l) = step i+endpoint step l := by simp [endpoint]
      have h2 : weight ξ (i::l) = ξ i*weight ξ l := by simp [weight]
      rw [h1,h2,← add_assoc,ih,hs,mul_assoc]
  refine ⟨f,h0,?_,?_⟩
  · intro v w
    have hc := he (path w) v
    rw [hp] at hc
    exact hc
  · intro i
    simpa [h0] using hs 0 i


/-- On the lift modulo a maximal step, local agreement downstairs gives a
    character after normalization. The quotient relation is stated on lists. -/
theorem lift_character (a : I → G) (b : I → ℤ) (ξ : I → C) (e : I)
    (he : ξ e=1) (hu : 0 < b e) (hb : ∀ i, -(b e) ≤ b i ∧ b i ≤ b e)
    (short : ∀ l m : List I, l.length + m.length ≤ 402 →
      endpoint a l = endpoint a m → endpoint b l = endpoint b m →
        weight ξ l = weight ξ m)
    (step : I → F) (path : F → List I)
    (hp : ∀ v, endpoint step (path v)=v)
    (hlen : ∀ v, (path v).length ≤ 100)
    (h : ∀ l m : List I, endpoint step l = endpoint step m →
       ∃ k : ℤ, endpoint a l = endpoint a m+k • a e ∧
                endpoint b l = endpoint b m+k • b e) :
    ∃ f : F → C, f 0 = 1 ∧ (∀ v w, f (v+w)=f v*f w) ∧ ∀ i, f (step i)=ξ i := by
  apply path_character step ξ path hp hlen
  intro l m hl heq
  obtain ⟨k,ha,hd⟩ := h l m heq
  by_cases hk : 0 ≤ k
  · have hk' := Int.toNat_of_nonneg hk
    apply rectify a b ξ e he hu hb short l m k.toNat hl
    · rw [← natCast_zsmul,hk']
      exact ha
    · rw [← natCast_zsmul,hk']
      exact hd
  · have hk' := Int.toNat_of_nonneg (show 0 ≤ -k by omega)
    symm
    apply rectify a b ξ e he hu hb short m l (-k).toNat (by omega)
    · rw [← natCast_zsmul,hk',neg_zsmul,ha]
      simp
    · rw [← natCast_zsmul,hk',neg_zsmul,hd]
      simp

end Paths


section Reading

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Expand a product of readings, choosing a fresh representation each
    time. In the application A consists of pairs of label words, obs is
    the difference of averages, and I indexes slots inside the window. -/
theorem distinct_readings (n : ℕ) (x : I → A) (f : J → A)
    (obs : A →ₗ[K] K)
    (hq : ∀ s : Finset I, s.card ≤ n → obs (∏ i ∈ s, x i)=0)
    (hr : ∀ (s : Finset I) (j : J), s.card < n →
        f j ∈ Submodule.span K (x '' (s : Set I)ᶜ))
    (l : List J) (s : Finset I) (hl : s.card+l.length ≤ n) :
    obs ((∏ i ∈ s, x i)*(l.map f).prod)=0 := by
  classical
  induction l generalizing s with
  | nil => simpa using hq s (by simpa using hl)
  | cons j l ih =>
    rw [List.length_cons] at hl
    rw [List.map_cons,List.prod_cons]
    have hr' := hr s j (by omega)
    generalize f j = u at hr' ⊢
    induction hr' using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,hi,rfl⟩ := ha
      have h : i ∉ s := hi
      have ht := ih (insert i s) (by rw [Finset.card_insert_of_notMem h]; omega)
      rwa [Finset.prod_insert h,mul_comm (x i),mul_assoc] at ht
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul,mul_add,map_add,ha,hb,add_zero]
    | smul r a _ ha => rw [smul_mul_assoc,mul_smul_comm,map_smul,ha,smul_zero]

theorem window_test (n : ℕ) (x : I → A) (f : J → A) (obs : A →ₗ[K] K)
    (hq : ∀ s : Finset I, s.card ≤ n → obs (∏ i ∈ s, x i)=0)
    (l : List J) (hl : l.length ≤ n) (hd : obs (l.map f).prod ≠ 0) :
    ∃ (s : Finset I) (j : J), s.card < n ∧
      f j ∉ Submodule.span K (x '' (s : Set I)ᶜ) := by
  by_contra! h
  apply hd
  simpa using distinct_readings n x f obs hq h l ∅ (by simpa using hl)

theorem two_representations (x y a b : K) (ha : x=a*y)
    (hb : x=b*y) (hd : a ≠ b) : x=0 ∧ y=0 := by
  have he : (a-b)*y=0 := by linear_combination hb - ha
  have hy := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd)
  exact ⟨by rw [ha, hy, mul_zero],hy⟩

end Reading

theorem slot_budget (p h d N k U r m : ℕ) (hh : 1 ≤ h) (hp : p=N*h)
    (hd : d ≤ r*h) (hu : U=24+k+4+r) (hm : m+U ≤ N) :
    k*h+1+24*h+(m+2)*h+d ≤ p := by
  have ht := Nat.mul_le_mul_right h hm
  rw [hu, add_mul, add_mul, add_mul, add_mul] at ht
  rw [add_mul]
  omega

theorem interpolation (b U N : ℝ) (hn : 492 ≤ N) (hb : 511*b ≤ 2*N)
    (hu : U ≤ 30+2*b) :
    12*U+6*b < N ∧ 2*U < N-3*b := by constructor <;> linarith

theorem arc_test (N b m l U : ℝ) (hn : 12*U+6*b < N)
    (hm : N ≤ m+2*b) (hl : l ≤ N)
    (ha : 3*m ≤ 2*l+6*(2*U)) : False := by linarith

end UniformFraction

#print axioms UniformFraction.window
#print axioms UniformFraction.support_intersection
#print axioms UniformFraction.directed_bands
#print axioms UniformFraction.root_budget
#print axioms UniformFraction.regular_interval
#print axioms UniformFraction.atom_bound
#print axioms UniformFraction.growth
#print axioms UniformFraction.diameter
#print axioms UniformFraction.radii
#print axioms UniformFraction.density_endpoint
#print axioms UniformFraction.auxiliary
#print axioms UniformFraction.auxiliary_mean
#print axioms UniformFraction.positive_log
#print axioms UniformFraction.log_bound
#print axioms UniformFraction.auxiliary_sum
#print axioms UniformFraction.one_radius
#print axioms UniformFraction.character_mass
#print axioms UniformFraction.both_translates
#print axioms UniformFraction.narrow_angle
#print axioms UniformFraction.lift_diameter
#print axioms UniformFraction.window_projection
#print axioms UniformFraction.width_one
#print axioms UniformFraction.final_diameter
#print axioms UniformFraction.endpoint_append
#print axioms UniformFraction.weight_append
#print axioms UniformFraction.height_bound
#print axioms UniformFraction.rectify
#print axioms UniformFraction.path_character
#print axioms UniformFraction.lift_character
#print axioms UniformFraction.distinct_readings
#print axioms UniformFraction.window_test
#print axioms UniformFraction.two_representations
#print axioms UniformFraction.slot_budget
#print axioms UniformFraction.interpolation
#print axioms UniformFraction.arc_test
