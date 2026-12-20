import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Selected finite steps of Four-Laws.tex. The signed quadratic bounds,
   gap propagation and period filling below apply to arbitrary finite data.
   The complete tensor argument and the network application remain on paper. -/
namespace FourLaws

section Gram

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def bil (x y : I → ℝ) := ∑ i, x i * y i

theorem bil_zero (x : I → ℝ) : bil 0 x = 0 := by simp [bil]

theorem bil_pos (x : I → ℝ) : 0 ≤ bil x x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem bil_sum (x : K → I → ℝ) (c : K → ℝ) (y : I → ℝ) :
    bil (∑ k, c k • x k) y = ∑ k, c k * bil (x k) y := by
  simp only [bil, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem zero_square {x : I → ℝ} (he : bil x x = 0) : x = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i => x i*x i)
    (s := Finset.univ) (fun _ _ => mul_self_nonneg _)).mp he
  exact funext fun i => mul_self_eq_zero.mp (h i (Finset.mem_univ _))

theorem square_transfer {x : I → ℝ} {y : J → ℝ}
    (he : bil x x = bil y y) (hx : x = 0) : y = 0 := by
  rw [hx,bil_zero] at he
  exact zero_square he.symm

theorem gram_sum [DecidableEq K] (x : K → I → ℝ) (y : K → J → ℝ)
    (b c : K → ℝ)
    (he : ∀ k l, bil (x k) (x l) - bil (y k) (y l) = if k=l then b l else 0) :
    bil (∑ k, c k • x k) (∑ k, c k • x k) -
    bil (∑ k, c k • y k) (∑ k, c k • y k) = ∑ k, b k*(c k)^2 := by
  have h : ∀ p q : I → ℝ, bil p q = bil q p := by
    intro p q
    simp [bil,mul_comm]
  have h' : ∀ p q : J → ℝ, bil p q = bil q p := by
    intro p q
    simp [bil,mul_comm]
  rw [bil_sum,bil_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [h,h',bil_sum,bil_sum,← mul_sub,← Finset.sum_sub_distrib]
  simp only [← mul_sub,he]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro i _ hi
    simp [hi])]
  simp only [ite_true]
  ring

theorem signed_rank [DecidableEq K] (x : K → I → ℝ) (y : K → J → ℝ)
    (b : K → ℝ) (hb : ∀ k, 0 < b k)
    (he : ∀ k l, bil (x k) (x l) - bil (y k) (y l) = if k=l then b l else 0) :
    Fintype.card K ≤ Fintype.card I := by
  have hi : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hg := gram_sum x y b c he
    rw [hc,bil_zero] at hg
    have hn : 0 ≤ ∑ k, b k*(c k)^2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hb j).le (sq_nonneg _))
    have hz : ∑ k, b k*(c k)^2 = 0 := by
      linarith [bil_pos (∑ j, c j • y j)]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => b j*(c j)^2)
      (s := Finset.univ) (fun j _ => mul_nonneg (hb j).le (sq_nonneg _))).mp hz
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (h0 k (Finset.mem_univ _))).resolve_left
      (hb k).ne')
  simpa [Module.finrank_pi] using hi.fintype_card_le_finrank

theorem no_two [DecidableEq K] (x : K × Bool → I → ℝ) (y : K × Bool → J → ℝ)
    (hn : Fintype.card I < 2 * Fintype.card K)
    (b : K × Bool → ℝ) (hb : ∀ k, 0 < b k)
    (he : ∀ k l, bil (x k) (x l) - bil (y k) (y l) = if k=l then b l else 0) :
    False := by
  have h := signed_rank x y b hb he
  rw [Fintype.card_prod,Fintype.card_bool] at h
  omega

end Gram


section Gaps

variable {A : Type*}

theorem transfer {x y z a : ℝ} (h : (x-y)*(z-a)=0) (hne : x ≠ y) : z=a :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

theorem overlap {h M u : ℕ} (hh : 3*h ≤ 2*M+1) (hu : u<h) :
    h ≤ 2*M-h-u+1 := by omega

theorem short_gap {h M u j : ℕ} (hh : 3*h ≤ 2*M+1)
    (hu : u<h) (hj : j<h) :
    ∃ v, v≤M ∧ h+u≤v+M ∧ v%h=j := by
  by_cases hx : h+u≤j+M
  · exact ⟨j,by omega,hx,Nat.mod_eq_of_lt hj⟩
  · exact ⟨j+h,by omega,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩

theorem propagate (x a : ℕ → A) {h u : ℕ} (hh : 0<h)
    (first : ∀ i, 0 < i → i < h → x i = a i)
    (step : ∀ i, 0 < i → i < u → x (i+h)=x i) (v : ℕ)
    (hv : v < u+h) (hn : v%h ≠ 0) : x v = a (v%h) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hc : v<h
    · rw [Nat.mod_eq_of_lt hc] at hn ⊢
      exact first _ (by omega) hc
    have hmod : v%h = (v-h)%h := Nat.mod_eq_sub_mod (by omega)
    have he : h<v := by
      by_contra! hle
      have : v=h := by omega
      simp [this] at hn
    have hs := step (v-h) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : h≤v)] at hs
    rw [hs,hmod]
    exact ih _ (by omega) (by omega) (hmod ▸ hn)

theorem long_gap (x a : ℕ → A) {h u : ℕ} (hh : 0<h) (hu : h≤u)
    (first : ∀ i, 0 < i → i < h → x i = a i)
    (step : ∀ i, 0 < i → i < u → x (i+h)=x i)
    (second : ∀ i, 0 < i → i < h → x (u+i) = a i)
    {j : ℕ} (hj : 0<j) (hj' : j<h) (hn : (u+j)%h ≠ 0) :
    a j = a ((u+j)%h) := by
  have hs := step (u+j-h) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : h≤u+j)] at hs
  rw [← second j hj hj', hs]
  have he : (u+j)%h=(u+j-h)%h := Nat.mod_eq_sub_mod (by omega)
  rw [he]
  exact propagate x a hh first step _ (by omega) (he ▸ hn)

variable {I : Type*} [AddCommGroup I] [Fintype I]

def Compatible (a : I → ℝ) (d : I) :=
  ∀ i, i ≠ 0 → i+d ≠ 0 → a i = a (i+d)

theorem bridge (a : I → ℝ) {d : I} (hd : d ≠ 0)
    (hc : Compatible a d) : a d = a (-d) := by
  classical
  have hzero : ∑ i, (a (i+d)-a i) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight d) a)
  have hh : ∀ i, (a (i+d)-a i) =
      (if i=0 then a d-a 0 else 0) + (if i= -d then a 0-a (-d) else 0) := by
    intro i
    by_cases hi : i=0
    · simp [hi, hd]
    by_cases hj : i= -d
    · simp [hj, hd]
    have he := hc i hi (fun hz => hj (eq_neg_of_add_eq_zero_left hz))
    simp [hi,hj,he]
  simp_rw [hh] at hzero
  simp [Finset.sum_add_distrib] at hzero
  linarith

theorem common_fill (a : I → ℝ) {d u : I} (hd : d ≠ 0) (hu : u ≠ 0)
    (hc : Compatible a d) (hv : Compatible a u) : a d = a u := by
  by_cases hz : d+u=0
  · rw [eq_neg_of_add_eq_zero_left hz]
    exact (bridge a hu hv).symm
  have he := hc u hu (by rwa [add_comm])
  rw [add_comm] at he
  exact (hv d hd hz).trans he.symm

theorem fill [DecidableEq I] (a : I → ℝ) {d u : I} (hd : d ≠ 0)
    (hc : Compatible a d) (hv : Compatible a u) (i : I) :
    (if i=0 then a d else a i) = (if i+u=0 then a d else a (i+u)) := by
  by_cases hu : u=0
  · simp [hu]
  have he := common_fill a hd hu hc hv
  by_cases hi : i=0
  · simp [hi,hu,he]
  by_cases hz : i+u=0
  · rw [ite_eq_right hi, ite_eq_left hz, he, eq_neg_of_add_eq_zero_left hz]
    exact (bridge a hu hv).symm
  simp [hi,hz,hv i hi hz]

end Gaps


section Arithmetic

theorem period_short {N p r : ℕ} (hr : r ≤ N)
    (hm : N/2 < p) (hn : N/2 < r) (hne : p ≠ r) : ¬ p ∣ r := by
  intro hd
  obtain ⟨n,he⟩ := hd
  have h2 : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at he <;> omega
  have := Nat.mul_le_mul_left p h2
  omega

theorem strict_windows {N p k : ℕ} (hp : p ≤ N) (hk : 2*k ≤ p) : k < N/2+1 := by
  omega

theorem count_gain {l q : ℕ} (hl : 2 ≤ l) (hq : 0 < q) (hd : l ∣ q) :
    2 ≤ q := hl.trans (Nat.le_of_dvd hq hd)

theorem off_diagonal {K : Type*} [Field K] {b u v : K} (hb : b ≠ 0) :
    b*(-u/b)*(-v/b) = u*v/b := by field_simp

theorem merger_prime_power {ℓ G a b : ℤ} {v : ℕ}
    (hG : ¬ℓ^v ∣ G) (ha : IsCoprime ℓ a) (hb : IsCoprime ℓ b)
    (hd : ℓ^v ∣ G*(a*b)) : False := by
  exact hG ((ha.mul_right hb).pow_left.dvd_of_dvd_mul_right hd)

theorem merger {K : Type*} [Field K] {a b c d : K}
    (h : a+b+c+d=0) (h1 : b*c=0) (h2 : b*d=0) (h3 : c*d=0) :
    (b= -a ∧ c=0 ∧ d=0) ∨ (b=0 ∧ c= -a ∧ d=0) ∨
    (b=0 ∧ c=0 ∧ d= -a) := by
  by_cases hb : b=0
  · subst b
    rcases mul_eq_zero.mp h3 with hc | hd
    · right
      right
      rw [add_zero,hc,add_zero] at h
      exact ⟨rfl,hc,eq_neg_of_add_eq_zero_right h⟩
    · right
      left
      rw [add_zero,hd,add_zero] at h
      exact ⟨rfl,eq_neg_of_add_eq_zero_right h,hd⟩
  have hc := (mul_eq_zero.mp h1).resolve_left hb
  have hd := (mul_eq_zero.mp h2).resolve_left hb
  rw [hc,hd,add_zero,add_zero] at h
  exact Or.inl ⟨eq_neg_of_add_eq_zero_right h,hc,hd⟩

theorem thinning_bound {r n l : ℕ} (hr : r < 2*n) (h : n*l ≤ 2*r) :
    l ≤ 3 := by
  by_contra! he
  have := Nat.mul_le_mul_left n (by omega : 4≤l)
  omega

theorem thinning_counts {P R k l : ℕ} (hp : 2 ≤ P) (hr : 2 ≤ R)
    (hc : Nat.Coprime P R) (hk : 0<k ∧ k≤2) (hl : 0<l ∧ l≤3)
    (hd : P ∣ k) (he : R ∣ l) : P=k ∧ R=l := by
  have := Nat.le_of_dvd hk.1 hd
  have := Nat.le_of_dvd hl.1 he
  have h2 : P=2 := by omega
  have h3 : R≠2 := by
    intro h
    subst P R
    exact (by decide : ¬Nat.Coprime 2 2) hc
  omega

theorem no_growth {p h n k R B D : ℕ} (hn : p < 2*n)
    (hh : 1 ≤ h) (hk : k < n)
    (hr : h + k*D + (n-k) ≤ R) (hb : h+n-k-1 ≤ B) (hc : R+B ≤ p) :
    D ≤ 1 := by
  by_contra! hs
  have := Nat.mul_le_mul_left k (by omega : 2≤D)
  omega

theorem grouped_length (N h : ℕ) :
    (N/2)/h+1=(N/h)/2+1 := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]

theorem one_class {h p m : ℕ} (hp : p=h*m) (hm : 3≤m) : 3*h ≤ p := by
  rw [hp,Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ hm

theorem no_wrap {h r u v : ℤ} (hr : ¬h ∣ r)
    (hu : h ∣ u) (hv : h ∣ v) : v-u ≠ h-r := by
  intro he
  apply hr
  have hd := dvd_sub (dvd_refl h) (dvd_sub hv hu)
  rwa [he,sub_sub_cancel] at hd

theorem close {h r u v : ℤ} (hr : ¬h ∣ r)
    (hu : h ∣ u) (hv : h ∣ v) (hd : 2*(v-u) ≥ r → h ∣ r-(v-u)) :
    2*(v-u) < r := by
  by_contra! he
  apply hr
  have h := dvd_add (hd he) (dvd_sub hv hu)
  rwa [sub_add_cancel] at h

end Arithmetic


section Support

variable {I J : Type*} [Fintype I] [Fintype J]

theorem positive_slot (a : I → ℝ) (b : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 < b i j)
    (i : I) (hi : 0 < a i) : 0 < ∑ l, a l * ∏ j, b l j := by
  have hpos : ∀ l, 0 < ∏ j, b l j := fun l => Finset.prod_pos (fun j _ => hb l j)
  exact (mul_pos hi (hpos i)).trans_le (Finset.single_le_sum
    (f := fun l => a l * ∏ j, b l j)
    (fun l _ => mul_nonneg (ha l) (hpos l).le) (Finset.mem_univ i))

theorem nonzero_slot (a : I → ℝ) (b : I → J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 < b i j)
    (i : I) (hi : 0 < a i) {c d : ℝ}
    (he : ∑ l, a l * ∏ j, b l j = c*d) : c ≠ 0 := by
  intro hz
  rw [hz, zero_mul] at he
  exact (positive_slot a b ha hb i hi).ne' he

theorem positive_vertex {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (h : c = a/d) : 0 < c ∧ 0 < b/d :=
  ⟨h.symm ▸ div_pos ha hd, div_pos hb hd⟩

theorem primitive_rotation {x y : I → ℝ} {i : I}
    (h : (∑ j, x j) = ∑ j, y j)
    (he : ∀ j, j ≠ i → x j = y j) : x i = y i := by
  have h0 : ∑ j, (x j-y j) = 0 := by rw [Finset.sum_sub_distrib,h,sub_self]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
    sub_eq_zero.mpr (he j hj))] at h0
  exact sub_eq_zero.mp h0

end Support


section Cuts

theorem signed_count {k : ℤ} {a : ℝ} (ha : 0 < a)
    (hl : -a ≤ k*a) (hr : k*a ≤ a) :
    k= -1 ∨ k=0 ∨ k=1 := by
  have h1 : (-1:ℝ) ≤ k := (mul_le_mul_iff_left₀ ha).mp (by simpa using hl)
  have h2 : (k:ℝ) ≤ 1 := (mul_le_mul_iff_left₀ ha).mp (by simpa using hr)
  have : (-1:ℤ) ≤ k := by exact_mod_cast h1
  have : k ≤ 1 := by exact_mod_cast h2
  omega

theorem same_variance {g n a b c : ℝ} {k : ℤ}
    (hg : 0<g) (hn : g<n) (he : g*(a-b)=k)
    (ha : 0 ≤ n*a+c ∧ n*a+c ≤ 1) (hb : 0 ≤ n*b+c ∧ n*b+c ≤ 1) : a=b := by
  have h1 : (k:ℝ) < 1 := by
    by_contra! h
    have hpos : 0 < a-b := pos_of_mul_pos_right (by linarith : 0<g*(a-b)) hg.le
    linarith [mul_lt_mul_of_pos_right hn hpos]
  have h2 : (-1:ℝ) < k := by
    by_contra! h
    have hpos : 0 < b-a := pos_of_mul_pos_right (by linarith : 0<g*(b-a)) hg.le
    linarith [mul_lt_mul_of_pos_right hn hpos]
  have : k < 1 := by exact_mod_cast h1
  have : -1 < k := by exact_mod_cast h2
  have h0 : k=0 := by omega
  rw [h0, Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg.ne')

theorem level_weights {a b c : ℝ} (h0 : a+b+c=0) (h1 : -a+c=0)
    (h2 : a+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  constructor
  · linarith
  constructor <;> linarith

theorem support_three {a b c : ℝ} {x y z : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : ∀ t, (if x=t then a else 0)+(if y=t then b else 0)+
                    (if z=t then c else 0) = 0) : x=y ∧ y=z := by
  by_cases h : x=y
  · subst y
    exact ⟨rfl,by
      by_contra hn
      have := hx z
      simp [hn,hc] at this⟩
  by_cases h' : x=z
  · subst z
    have := hx y
    simp [h,hb] at this
  have := hx x
  simp [Ne.symm h,Ne.symm h',ha] at this

theorem leading_coefficient {K : Type*} [Field K] {a b x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h1 : a*x^2+b*x=0) (h2 : a*y^2+b*y=0) : a=0 := by
  have he : a*(x*y*(x-y)) = 0 := by linear_combination y*h1 - x*h2
  exact (mul_eq_zero.mp he).resolve_right
    (mul_ne_zero (mul_ne_zero hx hy) (sub_ne_zero.mpr hxy))

end Cuts

end FourLaws

#print axioms FourLaws.bil_zero
#print axioms FourLaws.bil_pos
#print axioms FourLaws.bil_sum
#print axioms FourLaws.zero_square
#print axioms FourLaws.square_transfer
#print axioms FourLaws.gram_sum
#print axioms FourLaws.signed_rank
#print axioms FourLaws.no_two
#print axioms FourLaws.transfer
#print axioms FourLaws.overlap
#print axioms FourLaws.short_gap
#print axioms FourLaws.propagate
#print axioms FourLaws.long_gap
#print axioms FourLaws.bridge
#print axioms FourLaws.common_fill
#print axioms FourLaws.fill
#print axioms FourLaws.period_short
#print axioms FourLaws.strict_windows
#print axioms FourLaws.count_gain
#print axioms FourLaws.off_diagonal
#print axioms FourLaws.merger_prime_power
#print axioms FourLaws.merger
#print axioms FourLaws.thinning_bound
#print axioms FourLaws.thinning_counts
#print axioms FourLaws.no_growth
#print axioms FourLaws.grouped_length
#print axioms FourLaws.one_class
#print axioms FourLaws.no_wrap
#print axioms FourLaws.close
#print axioms FourLaws.positive_slot
#print axioms FourLaws.nonzero_slot
#print axioms FourLaws.positive_vertex
#print axioms FourLaws.primitive_rotation
#print axioms FourLaws.signed_count
#print axioms FourLaws.same_variance
#print axioms FourLaws.level_weights
#print axioms FourLaws.support_three
#print axioms FourLaws.leading_coefficient
