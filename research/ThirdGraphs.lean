import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Independent lemmas for Third-Graphs.tex. The full argument, including
   the spectral restriction and the construction of the curve, is on paper. -/

namespace ThirdGraphs

section Overlaps

variable {I T : Type*} [Fintype I] [Fintype T]

noncomputable def pair (u v : T → ℝ) := ∑ t, u t * v t

noncomputable def mix (X : I → T → ℝ) (r : I → ℝ) (t : T) :=
  ∑ i, r i * X i t

theorem pair_mix (X : I → T → ℝ) (r : I → ℝ) (w : T → ℝ) :
    pair (mix X r) w = ∑ j, r j * pair (X j) w := by
  unfold pair mix
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem distinguish (X : I → T → ℝ) (u v : T → ℝ)
    (span : ∀ w, ∃ r, mix X r = w)
    (h : ∀ i, pair u (X i) = pair v (X i)) : u = v := by
  obtain ⟨r,hr⟩ := span (u-v)
  have hzero : pair (u-v) (u-v) = 0 := by
    rw [← hr, pair_mix, hr]
    apply Finset.sum_eq_zero
    intro i _
    have he : pair (X i) (u-v) = 0 := by
      unfold pair
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      simp only [pair, mul_comm] at h
      exact sub_eq_zero.mpr (by simpa only [mul_comm] using h i)
    rw [he, mul_zero]
  funext t
  by_contra ht
  have hp : 0 < pair (u-v) (u-v) := by
    apply Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    exact ⟨t, Finset.mem_univ t, mul_self_pos.mpr (sub_ne_zero.mpr ht)⟩
  exact (ne_of_lt hp) hzero.symm

/-- Equal Gram matrices and vanishing overlaps give the same coordinates. -/
theorem joint_coordinates (X Y : I → T → ℝ) (w v : T → ℝ)
    (spanX : ∀ u, ∃ r, mix X r = u) (spanY : ∀ u, ∃ r, mix Y r = u)
    (gram : ∀ i j, pair (X i) (X j) = pair (Y i) (Y j))
    (h : ∀ i, pair w (X i) = pair v (Y i)) :
    ∃ r, mix X r = w ∧ mix Y r = v := by
  obtain ⟨r,hr⟩ := spanX w
  refine ⟨r,hr,distinguish Y _ _ spanY ?_⟩
  intro i
  rw [← h i, ← hr, pair_mix, pair_mix]
  exact Finset.sum_congr rfl (fun j _ => by rw [gram])

variable [DecidableEq I]

/-- Pairing against a disjoint edge determines the coefficient difference. -/
theorem edge_pair (X Y : I → T → ℝ) (r : I → ℝ) (a b : I) (c : ℝ)
    (hn : c ≠ 0)
    (h : ∀ j, pair (X j) (X a * X b) - pair (Y j) (Y a * Y b)
      = (if j=a then c else 0) - (if j=b then c else 0))
    (hdis : pair (mix X r) (X a * X b) = pair (mix Y r) (Y a * Y b)) :
    r a = r b := by
  have he := sub_eq_zero.mpr hdis
  rw [pair_mix, pair_mix, ← Finset.sum_sub_distrib] at he
  simp only [← mul_sub, h] at he
  simp [mul_sub, Finset.sum_sub_distrib] at he
  exact mul_right_cancel₀ hn (sub_eq_zero.mp he)

omit [Fintype T] [DecidableEq I] in
theorem affine_restriction (X : I → T → ℝ) (r : I → ℝ) (U : Finset I) (c M : ℝ)
    (hs : ∀ t, (∑ i, X i t) = M) (hr : ∀ i, i ∉ U → r i=c) :
    ∀ t, mix X r t = c*M + ∑ i ∈ U, (r i-c)*X i t := by
  intro t
  have hm : ∑ i ∈ U, (r i-c)*X i t = ∑ i, (r i-c)*X i t := by
    apply Finset.sum_subset (Finset.subset_univ U)
    intro i _ hi
    rw [hr i hi, sub_self, zero_mul]
  rw [hm]
  simp only [mix, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  ring


/-- The zero-overlap assertion of Section 4, conditional on full rank and
    the specified third moments. Connectedness uses actual paths outside U. -/
theorem zero_overlap (X Y : I → T → ℝ) (w v : T → ℝ) (M : ℝ)
    (spanX : ∀ u, ∃ r, mix X r = u) (spanY : ∀ u, ∃ r, mix Y r = u)
    (sumX : ∀ t, (∑ i, X i t) = M) (sumY : ∀ t, (∑ i, Y i t) = M)
    (gram : ∀ i j, pair (X i) (X j) = pair (Y i) (Y j))
    (h : ∀ i, pair w (X i) = pair v (Y i))
    (U : Finset I) (E : I → I → Prop) (o : I)
    (path : ∀ i, i ∉ U →
      Relation.ReflTransGen (fun a b => a ∉ U ∧ b ∉ U ∧ E a b) o i)
    (triples : ∀ a b, E a b → ∃ c : ℝ, c ≠ 0 ∧
      ∀ j, pair (X j) (X a * X b) - pair (Y j) (Y a * Y b)
          = (if j=a then c else 0) - (if j=b then c else 0))
    (disjoint : ∀ a b, a ∉ U → b ∉ U → E a b →
        pair w (X a * X b) = pair v (Y a * Y b)) :
    ∃ A : ℝ, ∃ z : I → ℝ, ∀ t,
        w t = A + ∑ i ∈ U, z i * X i t ∧
        v t = A + ∑ i ∈ U, z i * Y i t := by
  obtain ⟨r,hr,hs⟩ := joint_coordinates X Y w v spanX spanY gram h
  have step : ∀ a b, a ∉ U ∧ b ∉ U ∧ E a b → r a = r b := by
    rintro a b ⟨ha,hb,he⟩
    obtain ⟨c,hc,ht⟩ := triples a b he
    apply edge_pair X Y r a b c hc ht
    rw [hr,hs]
    exact disjoint _ _ ha hb he
  have same : ∀ i, i ∉ U → r i = r o := by
    intro i hi
    have hp := path i hi
    clear hi
    induction hp with
    | refl => rfl
    | tail _ hlast ih => exact (step _ _ hlast).symm.trans ih
  refine ⟨r o*M, fun i => r i-r o, ?_⟩
  intro t
  rw [← hr, ← hs]
  exact ⟨affine_restriction X r U (r o) M sumX same t,
         affine_restriction Y r U (r o) M sumY same t⟩

end Overlaps


theorem cut_intersection (n κ c u i : ℕ)
    (h : 2*c+κ ≤ n) (hu : u+1 ≤ 2*c)
    (hi : κ ≤ i) (hf : i+(n-u) ≤ 2*κ) : False := by omega

theorem cut_size (κ c s : ℕ) (hc : c ≤ κ) (hs : s ≤ κ+c) :
    s ≤ 2*κ := by omega

variable {K : Type*} [Field K]

theorem singular_cycle (x : ℕ → K) (a b : K) (hab : a ≠ b) (hn : x 0 ≠ b)
    (h : ∀ t, (x t-b)*(x (t+1)-a)=0) (k : ℕ) :
    x (k+1) = a := by
  induction k with
  | zero =>
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h 0)).resolve_left (sub_ne_zero.mpr hn))
  | succ k ih =>
    have hi : x (k+1) ≠ b := by rw [ih]; exact hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h (k+1))).resolve_left (sub_ne_zero.mpr hi))

/-- The two Fourier relations of Section 7 when the multiplier is nonzero. -/
theorem quotient (u v z p c w y : K) (hu : u ≠ 0)
    (ha : u*w=c*(1-z)*(1-v)) (hb : u*y= -p*(1-v)) :
    p*w = -c*(1-z)*y := by
  apply mul_left_cancel₀ hu
  linear_combination p*ha + c*(1-z)*hb

/-- The reciprocal progression, with all denominators cleared. -/
theorem reciprocal (x : ℕ → K) (A : K) (hA : A ≠ 0)
    (h : ∀ t, x t*x (t+1) = A*(x t - x (t+1))) (k : ℕ) :
    x k * (A + k*x 0) = A*x 0 := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    apply mul_left_cancel₀ hA
    push_cast
    linear_combination (A+k*x 0)*(h k) - (x (k+1)-A)*ih

theorem reciprocal_cycle [CharZero K] (x : ℕ → K) (n : ℕ) (hn : 0 < n)
    (A : K) (hA : A ≠ 0) (hp : x n = x 0)
    (h : ∀ t, x t*x (t+1) = A*(x t - x (t+1))) :
    x 0 = 0 := by
  have he := reciprocal x A hA h n
  rw [hp] at he
  have hz : (n : K) * (x 0)^2 = 0 := by linear_combination he
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))


theorem eliminate_last (A B C D z : K)
    (h : A+B*z=0) (g : C+D*z=0) : A*D-B*C=0 := by
  linear_combination D*h - B*g

/-- The only term of total degree four comes from the first product.
    The remainders u,v,w are affine in x,y. -/
theorem top_term (x y α a u v w r : K) :
    (α*x*y+u)*(x*y+v) - w*(a*x*y+r) =
      α*x^2*y^2 + α*x*y*v + u*x*y + u*v - w*a*x*y - w*r := by ring

/-- No bilinear equation with a nonzero mixed coefficient is compatible
    with all four displayed rows of Section 9. -/
theorem four_rows (A B i u v w α a b c : K)
    (hi : i ≠ B) (hu : u ≠ B) (hv : v ≠ A) (hw : w ≠ A) (ha : α ≠ 0)
    (h1 : α*v*u+a*v+b*u+c=0) (h2 : α*w*B+a*w+b*B+c=0)
    (h3 : α*A*i+a*A+b*i+c=0) (h4 : α*A*B+a*A+b*B+c=0) :
    False := by
  have h5 : (w-A)*(α*B+a)=0 := by linear_combination h2-h4
  have h6 : (i-B)*(α*A+b)=0 := by linear_combination h3-h4
  have e := (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hw)
  have f := (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hi)
  have h7 : α*(v-A)*(u-B)=0 := by
    linear_combination h1-h4-(v-A)*e-(u-B)*f
  exact (mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hv)) (sub_ne_zero.mpr hu)) h7

theorem representative_counts (b r retained : ℕ)
    (hb : b=5*10^7) (hr : 5*10^11 ≤ r)
    (ht : r ≤ retained+(8+21+28)*b) :
    9000*b ≤ r ∧ 99*r ≤ 100*retained ∧ 24*350*b < r := by omega

/-- Cauchy count for the at most 560 groups, using the tangent line
    at the average of the 560 entries (zeros are permitted). -/
theorem grouped_pairs (g : Fin 560 → ℝ) (T : ℝ)
    (h : (∑ i, g i) = T) :
    T^2/560-T ≤ ∑ i, g i * (g i-1) := by
  have he : 0 ≤ ∑ i, (g i-T/560)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at he
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h, ← sq]
  norm_num at he
  linarith

theorem many_pairs (r T b P : ℝ) (hr : 9000*b ≤ r) (hb : 1 ≤ b)
    (hl : 4.95*r ≤ T) (hu : T ≤ 35*r) (hp : T^2/560-T ≤ P) :
    (35+7*15*3)*b*r < P := by
  have hr' : 9000 ≤ r := by linarith
  have hl' := mul_le_mul_of_nonneg_right hr (show 0 ≤ r by linarith)
  have ht : (4.95*r)^2 ≤ T^2 := by
    exact pow_le_pow_left₀ (by linarith) hl 2
  nlinarith [mul_le_mul_of_nonneg_right hr' (show 0 ≤ r by linarith)]

theorem sample_count (s q : ℕ) (hs : 2*10^7 ≤ 4*(s+1))
    (hu : s ≤ 2400*q) : 2000 ≤ q := by omega

theorem arrow_bound (d : ℝ) (h : d*(d-1) ≤ 2*(2000-1)) :
    d < 64 ∧ d/1999 < 1/30 := by
  have he : d < 64 := by
    by_contra! hp
    nlinarith [sq_nonneg (d-64)]
  exact ⟨he, by linarith⟩

theorem mode_union_bound (q : ℝ) (hq : q ≤ 1/30+8/(2000-2)) :
    q < 1/26 ∧ 8*(3*q)+4/1999 < 1 := by constructor <;> linarith


/-- The real-slope assertion is valid even for values in a function field. -/
theorem real_root [Algebra ℝ K] (r : ℝ) (n : ℕ) (hn : 0 < n)
    (h : (algebraMap ℝ K r)^n=1) : r=1 ∨ r= -1 := by
  have hr : r^n=1 := (algebraMap ℝ K).injective (by simpa only [map_pow, map_one] using h)
  have hs : (r^2)^n=(1:ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr]; simp
  exact sq_eq_one_iff.mp ((pow_left_inj₀ (sq_nonneg _) zero_le_one hn.ne').mp hs)

theorem affine_differences (x : ℕ → K) (a b : K) (h : ∀ t, x (t+1)=a*x t+b)
    (n : ℕ) : x (n+1)-x n = a^n*(x 1-x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih]
    linear_combination h (n+1) - h n

theorem translation (x : ℕ → K) (b : K) (h : ∀ t, x (t+1)=x t+b)
    (n : ℕ) : x n = x 0+n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h,ih]
    push_cast
    ring

theorem affine_period [CharZero K] [Algebra ℝ K]
    (x : ℕ → K) (r : ℝ) (b : K) (n : ℕ) (hn : 0 < n)
    (h : ∀ t, x (t+1)=algebraMap ℝ K r*x t+b)
    (hp : x n=x 0) (hq : x (n+1)=x 1) : x 2=x 0 := by
  by_cases he : x 1=x 0
  · calc
    x 2 = algebraMap ℝ K r*x 1+b := h 1
    _ = algebraMap ℝ K r*x 0+b := by rw [he]
    _ = x 1 := (h 0).symm
    _ = x 0 := he
  have hd := affine_differences x (algebraMap ℝ K r) b h n
  rw [hp,hq] at hd
  have hr : (algebraMap ℝ K r)^n=1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr he)
    rw [one_mul]
    exact hd.symm
  rcases real_root r n hn hr with hr | hr
  · subst r
    simp only [map_one, one_mul] at h
    have hs : (n : K)*b=0 := by linear_combination hp - translation x b h n
    have he' := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    rw [translation x b h 2, he', mul_zero, add_zero]
  · subst r
    simp only [map_neg, map_one] at h
    linear_combination h 1 - h 0

/-- Moving the fixed point to infinity turns a bilinear equation into an
    affine recurrence for the reciprocals. -/
theorem move_fixed (x y a b c d e : K)
    (hx : x ≠ e) (hy : y ≠ e)
    (h : a*x*y+b*x+c*y+d=0) (hf : a*e*e+b*e+c*e+d=0) :
    (a*e+b)*(y-e)⁻¹+(a*e+c)*(x-e)⁻¹+a=0 := by
  have hu := sub_ne_zero.mpr hx
  have hv := sub_ne_zero.mpr hy
  field_simp
  linear_combination h-hf


/-- Section 16. For a sequence in a function field, a fixed point whose
    two tangent coefficients are real forces period at most two. -/
theorem fixed_point [CharZero K] [Algebra ℝ K]
    (x : ℕ → K) (a b c d e : K) (A B : ℝ) (n : ℕ) (hn : 0 < n)
    (ha : a ≠ 0) (ht : algebraMap ℝ K A = a*e+b) (hu : algebraMap ℝ K B = a*e+c)
    (hx : ∀ t, x t ≠ e)
    (h : ∀ t, a*x t*x (t+1)+b*x t+c*x (t+1)+d=0)
    (hf : a*e*e+b*e+c*e+d=0)
    (hp : x n=x 0) (hq : x (n+1)=x 1) : x 2=x 0 := by
  let u := fun t => (x t-e)⁻¹
  have hm : ∀ t, algebraMap ℝ K A*u (t+1)+algebraMap ℝ K B*u t+a=0 := by
    intro t
    rw [ht,hu]
    exact move_fixed _ _ _ _ _ _ _ (hx t) (hx (t+1)) (h t) hf
  suffices he : u 2 = u 0 from sub_left_inj.mp (inv_injective he)
  by_cases hA : algebraMap ℝ K A=0
  · simp only [hA, zero_mul, zero_add] at hm
    have hB : algebraMap ℝ K B ≠ 0 := by
      intro he
      have hz := hm 0
      rw [he, zero_mul, zero_add] at hz
      exact ha hz
    apply mul_left_cancel₀ hB
    linear_combination hm 2-hm 0
  apply affine_period u (-B/A) (-a/algebraMap ℝ K A) n hn
  · intro t
    rw [map_div₀, map_neg]
    field_simp
    linear_combination hm t
  · simp only [u,hp]
  · simp only [u,hq]

theorem two_products (x y z A B : K) (ha : x*y=A) (hb : y*z=B) :
    A*z=B*x := by linear_combination x*hb-z*ha

/-- Double counting shifted samples as in (20). Translate the reference
    class to its group before applying the bound. -/
theorem shift_count {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S Z : Finset G) (u : ℕ)
    (h : ∀ l : G, (∑ v ∈ S, if v+l ∈ Z then 1 else 0) ≤ u) :
    S.card * Z.card ≤ Fintype.card G * u := by
  let f := fun i : G => if i ∈ Z then (1:ℕ) else 0
  have he : ∀ v, ∑ l, f (v+l) = Z.card := by
    intro v
    calc
      ∑ l, f (v+l) = ∑ l, f l := Fintype.sum_equiv (Equiv.addLeft v) _ _ (by simp)
      _ = Z.card := by simp [f]
  calc
    S.card * Z.card = ∑ v ∈ S, ∑ l, f (v+l) := by simp [he]
    _ = ∑ l, ∑ v ∈ S, f (v+l) := Finset.sum_comm
    _ ≤ ∑ _l : G, u := Finset.sum_le_sum (fun l _ => h l)
    _ = Fintype.card G * u := by simp

theorem degree_budget (a d : ℕ) (ha : a ≤ 6) (hd : d ≤ 2) :
    8*a+8*(a+d) ≤ 112 ∧ 8*a+40 ≤ 88 := by omega

theorem selected_arcs (N n m r : ℕ) (hn : n ≤ 2*N) (hN : 0 < N)
    (hr : 125*r ≤ n) (hm : 1200*N ≤ 1200*(m+2*r)+88*N) :
    89*N < 100*m ∧ 48*N < 1200*m := by omega

theorem spectral_contradiction (N m l u : ℕ)
    (hm : 89*N < 100*m) (hu : 1200*u ≤ 112*N)
    (hl : l ≤ N) (hp : 3*m ≤ 2*l+6*u) : False := by omega


/-- The explicit example of Sections 21-22. Equal rational values imply
    coincident or reciprocal parameters after denominators are cleared. -/
theorem parameter_pair (x y : K)
    (h : x*(1-y)^2 = y*(1-x)^2) : x=y ∨ x*y=1 := by
  have he : (x-y)*(x*y-1)=0 := by linear_combination -h
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

theorem curve_pair (r q z w : K) (hr : r*q=1) (hz : z*w=1) :
    let U := z+w
    let V := r*z+q*w
    (V-q*U)*(r*U-V) = (r-q)^2 ∧ V-q*U = (r-q)*z ∧ V = r*z+(r*z)⁻¹ := by
  dsimp
  have h1 : r*z+q*w-q*(z+w)=(r-q)*z := by ring
  have h2 : r*(z+w)-(r*z+q*w)=(r-q)*w := by ring
  have hinv : q*w=(r*z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc
      q*w*(r*z) = (r*q)*(z*w) := by ring
      _ = 1 := by rw [hr,hz,one_mul]
  refine ⟨?_,h1,by rw [hinv]⟩
  rw [h1,h2]
  linear_combination (r-q)^2*hz

theorem arc_window (n a b c : ℕ) (h : n ≤ a+b+c+4) :
    (n-4+2)/3 ≤ max a (max b c) := by omega

theorem curve_arc_test (n m b l : ℕ) (hn : 4*b+24 < n)
    (hm : n ≤ m+2*b) (hl : l+b = n) (h : 3*m ≤ 2*l+6*4) :
    False := by omega


section Reduction

variable {I T : Type*} [DecidableEq I] [Fintype T]

theorem smaller_union (S U V : Finset I) (hu : U ⊆ S) (hv : V ⊂ U) :
    (S \ U) ∪ V ⊂ S := by
  have hs : (S \ U) ∪ V ⊆ S :=
    Finset.union_subset Finset.sdiff_subset (hv.1.trans hu)
  obtain ⟨x,hx,hn⟩ := Finset.exists_of_ssubset hv
  exact (Finset.ssubset_iff_of_subset hs).mpr ⟨x, hu hx, by simp [hx,hn]⟩

noncomputable def moment (X : I → T → ℝ) (S : Finset I) : ℝ :=
  ∑ t, ∏ i ∈ S, X i t

/-- Multiply a local identity by all untouched coordinates and average. -/
theorem extend_identity (X : I → T → ℝ) (S U : Finset I)
    (A : Finset (Finset I)) (c : Finset I → ℝ)
    (h : U ⊆ S) (hs : ∀ V ∈ A, V ⊂ U)
    (he : ∀ t, (∏ i ∈ U, X i t) = ∑ V ∈ A, c V * ∏ i ∈ V, X i t) :
    moment X S = ∑ V ∈ A, c V * moment X ((S \ U) ∪ V) := by
  simp only [moment, Finset.mul_sum]
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl ?_
  intro t _
  calc
    (∏ i ∈ S, X i t) = (∏ i ∈ S \ U, X i t) * ∏ i ∈ U, X i t := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]
    _ = _ := by
      rw [he, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro V hV
      have hd : Disjoint (S \ U) V :=
        Finset.sdiff_disjoint.mono_right (hs V hV).1
      rw [Finset.prod_union hd]
      ring

/-- Last step of Theorem A. The common identities may involve any strict
    subproducts of the selected positions, so coefficients and subsets
    can depend on the current set of slots. -/
theorem all_orders (X Y : I → T → ℝ)
    (h5 : ∀ S : Finset I, S.card ≤ 5 → moment X S = moment Y S)
    (red : ∀ S : Finset I, 6 ≤ S.card →
      ∃ U : Finset I, ∃ A : Finset (Finset I), ∃ c : Finset I → ℝ,
        U ⊆ S ∧ (∀ V ∈ A, V ⊂ U) ∧
        (∀ t, (∏ i ∈ U, X i t) = ∑ V ∈ A, c V * ∏ i ∈ V, X i t) ∧
        (∀ t, (∏ i ∈ U, Y i t) = ∑ V ∈ A, c V * ∏ i ∈ V, Y i t))
    (S : Finset I) : moment X S = moment Y S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 5
    · exact h5 _ h
    obtain ⟨U,A,c,hs,hv,hx,hy⟩ := red S (by omega)
    rw [extend_identity X S U A c hs hv hx, extend_identity Y S U A c hs hv hy]
    exact Finset.sum_congr rfl (fun V hV => by rw [ih _ (smaller_union S U V hs (hv V hV))])

end Reduction

end ThirdGraphs

#print axioms ThirdGraphs.pair_mix
#print axioms ThirdGraphs.distinguish
#print axioms ThirdGraphs.joint_coordinates
#print axioms ThirdGraphs.edge_pair
#print axioms ThirdGraphs.affine_restriction
#print axioms ThirdGraphs.zero_overlap
#print axioms ThirdGraphs.cut_intersection
#print axioms ThirdGraphs.cut_size
#print axioms ThirdGraphs.singular_cycle
#print axioms ThirdGraphs.quotient
#print axioms ThirdGraphs.reciprocal
#print axioms ThirdGraphs.reciprocal_cycle
#print axioms ThirdGraphs.eliminate_last
#print axioms ThirdGraphs.top_term
#print axioms ThirdGraphs.four_rows
#print axioms ThirdGraphs.representative_counts
#print axioms ThirdGraphs.grouped_pairs
#print axioms ThirdGraphs.many_pairs
#print axioms ThirdGraphs.sample_count
#print axioms ThirdGraphs.arrow_bound
#print axioms ThirdGraphs.mode_union_bound
#print axioms ThirdGraphs.real_root
#print axioms ThirdGraphs.affine_differences
#print axioms ThirdGraphs.translation
#print axioms ThirdGraphs.affine_period
#print axioms ThirdGraphs.move_fixed
#print axioms ThirdGraphs.fixed_point
#print axioms ThirdGraphs.two_products
#print axioms ThirdGraphs.shift_count
#print axioms ThirdGraphs.degree_budget
#print axioms ThirdGraphs.selected_arcs
#print axioms ThirdGraphs.spectral_contradiction
#print axioms ThirdGraphs.parameter_pair
#print axioms ThirdGraphs.curve_pair
#print axioms ThirdGraphs.arc_window
#print axioms ThirdGraphs.curve_arc_test
#print axioms ThirdGraphs.smaller_union
#print axioms ThirdGraphs.extend_identity
#print axioms ThirdGraphs.all_orders
