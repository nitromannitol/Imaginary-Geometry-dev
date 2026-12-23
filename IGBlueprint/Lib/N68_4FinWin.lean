import IGBlueprint.Lib.N68_4FinHom

/-!
# Node 68.4: a cut near the identity gives no winding at its ends

`Win`: a path `q` in the closed disc on `[s₁, l₁]` which on `[s, l]` is `φ ∘ X`, where the conformal map `φ` of the disc is close to the identity, the pieces before `s` and
after `l` are small, and `q`, `X` start at `m e^{-iθ}` and end at `m e^{iθ}` (each with its own `m`, `θ`).
`Win.zero`: then for `b` close to `s` and `c` close to `l` the piece of `q` before `b` does not wind around the piece after `c`.
Proof: outer rays in the directions `∓ i m` are added; the lifts are moved to segments from the two ends to `∓ i m₂ / 2`; then the two paths are in two half-planes,
up to errors which do not matter for the edges.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

/-- The point which divides a segment. -/
def mix (r : ℝ) (x y : ℂ) : ℂ := ((1 - r : ℝ) : ℂ) * x + (r : ℂ) * y

theorem mix_zero (x y : ℂ) : mix 0 x y = x := by simp [mix]
theorem mix_one (x y : ℂ) : mix 1 x y = y := by simp [mix]
theorem mix_self (r : ℝ) (x : ℂ) : mix r x x = x := by unfold mix; push_cast; ring

theorem mix_norm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖mix r x y‖ ≤ M := by
  unfold mix
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hr.2), mul_le_mul_of_nonneg_left hy hr.1]

theorem mix_lt {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖mix r x y‖ < 1 :=
  (mix_norm hr (le_max_left ‖x‖ ‖y‖) (le_max_right _ _)).trans_lt (max_lt hx hy)

theorem jm_mix (m : ℂ) (r : ℝ) (x y : ℂ) : jm m (mix r x y) = (1 - r) * jm m x + r * jm m y := by
  unfold mix; rw [jm_add, jm_smul, jm_smul]

theorem mix_cont {X : Type*} [TopologicalSpace X] {S : Set X} {r : X → ℝ} {f g : X → ℂ} (hr : ContinuousOn r S) (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun p => mix (r p) (f p) (g p)) S :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hr)).mul hf).add ((Complex.continuous_ofReal.comp_continuousOn hr).mul hg)

/-- A ray which leaves the disc. -/
theorem ray_out {m : ℂ} (hm : ‖m‖ = 1) {x u : ℝ} (hu : 0 < u) (hx : 0 < Real.sin x) :
    1 < ‖m * ea x + (u : ℂ) * (Complex.I * m)‖ ∧ 1 < ‖m * ea (-x) - (u : ℂ) * (Complex.I * m)‖ := by
  have h0 := Real.sin_sq_add_cos_sq x
  have key : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 + 2 * u * Real.sin x + u ^ 2 → 1 < ‖m * z‖ := fun z hz => by
    rw [norm_mul, hm, one_mul]
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : 1 < ‖z‖ ^ 2 := by rw [h1, hz]; nlinarith [mul_pos hu hx]
    nlinarith [norm_nonneg z]
  have re : ∀ y : ℝ, (ea y).re = Real.cos y := fun y => by unfold ea; exact Complex.exp_ofReal_mul_I_re y
  have im : ∀ y : ℝ, (ea y).im = Real.sin y := fun y => by unfold ea; exact Complex.exp_ofReal_mul_I_im y
  constructor
  · rw [show m * ea x + (u : ℂ) * (Complex.I * m) = m * (ea x + u * Complex.I) by ring]
    refine key _ ?_
    simp [re, im]; nlinarith
  · rw [show m * ea (-x) - (u : ℂ) * (Complex.I * m) = m * (ea (-x) - u * Complex.I) by ring]
    refine key _ ?_
    simp [re, im]; nlinarith

/-- The data of the lemma. -/
structure Win (φ : ℂ → ℂ) (q X : ℝ → ℂ) (s₁ l₁ s l : ℝ) (m m₂ : ℂ) (θ θ₂ : ℝ) : Prop where
  hm : ‖m‖ = 1
  hm₂ : ‖m₂‖ = 1
  sθ : 0 < Real.sin θ
  sθ₂ : 0 < Real.sin θ₂
  hq : ContinuousOn q (Icc s₁ l₁)
  q1 : ∀ t ∈ Icc s₁ l₁, ‖q t‖ ≤ 1
  qs : q s₁ = m * ea (-θ)
  ql : q l₁ = m * ea θ
  rs : ∀ t ∈ Ioc s₁ l₁, q t ≠ q s₁
  rl : ∀ t ∈ Ico s₁ l₁, q t ≠ q l₁
  hs : s₁ ≤ s
  hsl : s < l
  hl : l ≤ l₁
  φc : ContinuousOn φ (closedBall 0 1)
  φi : InjOn φ (ball 0 1)
  φ1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖φ z‖ ≤ 1
  φs : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ φ '' ball 0 1 → z ∈ ball (0 : ℂ) 1
  Xc : ContinuousOn X (Icc s l)
  X1 : ∀ t ∈ Icc s l, ‖X t‖ ≤ 1
  lift : ∀ t ∈ Icc s l, q t = φ (X t)
  off : ∀ t ∈ Icc s₁ l₁, q t ∈ φ '' ball 0 1 → t ∈ Icc s l
  Xs : X s = m₂ * ea (-θ₂)
  Xl : X l = m₂ * ea θ₂
  n1 : ∀ t ∈ Icc s₁ s, ‖q t - q s₁‖ ≤ 1 / 16
  n2 : ∀ t ∈ Icc l l₁, ‖q t - q l₁‖ ≤ 1 / 16
  n3 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖φ z - z‖ ≤ 1 / 16
  n4 : ‖m - m₂‖ ≤ 1 / 16

namespace Win

variable {φ : ℂ → ℂ} {q X : ℝ → ℂ} {s₁ l₁ s l θ θ₂ : ℝ} {m m₂ : ℂ} (W : Win φ q X s₁ l₁ s l m m₂ θ θ₂)

/-- The path with an outer ray before its start. -/
def Pq (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) (t : ℝ) : ℂ := q (max t s₁) - ((s₁ - min t s₁ : ℝ) : ℂ) * (Complex.I * m)
/-- The path with an outer ray after its end. -/
def Qq (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) (t : ℝ) : ℂ := q (min t l₁) + ((max t l₁ - l₁ : ℝ) : ℂ) * (Complex.I * m)
/-- The end of the segment for the past; that for the future is its negative. -/
def pp (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) : ℂ := ((-1 / 2 : ℝ) : ℂ) * (Complex.I * m₂)
def qq (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) : ℂ := ((1 / 2 : ℝ) : ℂ) * (Complex.I * m₂)

include W

theorem s_lt : s₁ < l₁ := W.hs.trans_lt (W.hsl.trans_le W.hl)

theorem P_ge {t : ℝ} (h : s₁ ≤ t) : W.Pq t = q t := by unfold Pq; rw [max_eq_left h, min_eq_right h]; simp
theorem P_le {t : ℝ} (h : t ≤ s₁) : W.Pq t = m * ea (-θ) - ((s₁ - t : ℝ) : ℂ) * (Complex.I * m) := by
  unfold Pq; rw [max_eq_right h, min_eq_left h, W.qs]
theorem Q_le {t : ℝ} (h : t ≤ l₁) : W.Qq t = q t := by unfold Qq; rw [min_eq_left h, max_eq_right h]; simp
theorem Q_ge {t : ℝ} (h : l₁ ≤ t) : W.Qq t = m * ea θ + ((t - l₁ : ℝ) : ℂ) * (Complex.I * m) := by
  unfold Qq; rw [min_eq_right h, max_eq_left h, W.ql]

theorem P_cont : ContinuousOn W.Pq (Iic l₁) :=
  (W.hq.comp (by fun_prop) fun t ht => ⟨le_max_right _ _, max_le ht W.s_lt.le⟩).sub (by fun_prop)
theorem Q_cont : ContinuousOn W.Qq (Ici s₁) :=
  (W.hq.comp (by fun_prop) fun t ht => ⟨le_min ht W.s_lt.le, min_le_right _ _⟩).add (by fun_prop)

theorem jP {t : ℝ} (h : t ≤ s₁) : jm m (W.Pq t) = -Real.sin θ - (s₁ - t) := by
  rw [W.P_le h, jm_sub, jm_ea W.hm, jm_smul, jm_I W.hm, Real.sin_neg, mul_one]
theorem jQ {t : ℝ} (h : l₁ ≤ t) : jm m (W.Qq t) = Real.sin θ + (t - l₁) := by
  rw [W.Q_ge h, jm_add, jm_ea W.hm, jm_smul, jm_I W.hm, mul_one]

theorem nP {t : ℝ} (h : t < s₁) : 1 < ‖W.Pq t‖ := by rw [W.P_le h.le]; exact (ray_out W.hm (sub_pos.2 h) W.sθ).2
theorem nQ {t : ℝ} (h : l₁ < t) : 1 < ‖W.Qq t‖ := by rw [W.Q_ge h.le]; exact (ray_out W.hm (sub_pos.2 h) W.sθ).1

theorem pp_norm : ‖W.pp‖ = 1 / 2 ∧ ‖W.qq‖ = 1 / 2 := by
  unfold pp qq
  constructor <;> rw [norm_mul, norm_mul, Complex.norm_I, W.hm₂, Complex.norm_real] <;> norm_num
theorem jpp : jm m₂ W.pp = -1 / 2 ∧ jm m₂ W.qq = 1 / 2 := by
  unfold pp qq
  constructor <;> rw [jm_smul, jm_I W.hm₂, mul_one]
theorem jXs : jm m₂ (X s) = -Real.sin θ₂ := by rw [W.Xs, jm_ea W.hm₂, Real.sin_neg]
theorem jXl : jm m₂ (X l) = Real.sin θ₂ := by rw [W.Xl, jm_ea W.hm₂]

/-- The value of `φ` in the coordinate `m`, compared with the coordinate `m₂`. -/
theorem jφ {z : ℂ} (hz : ‖z‖ ≤ 1) : |jm m (φ z) - jm m₂ z| ≤ 1 / 8 := by
  have h1 := (jm_le W.hm (φ z - z)).trans (W.n3 z (mem_closedBall_zero_iff.2 hz))
  rw [jm_sub] at h1
  have h2 := (jm_diff m m₂ z).trans (mul_le_mul W.n4 hz (norm_nonneg _) (by norm_num))
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The lift moved to a segment: past. -/
def Yy (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) (b r t : ℝ) : ℂ := mix r (X t) (mix ((t - s) / (b - s)) (X s) (((-1 / 2 : ℝ) : ℂ) * (Complex.I * m₂)))
/-- The lift moved to a segment: future. -/
def Zz (_ : Win φ q X s₁ l₁ s l m m₂ θ θ₂) (c r t : ℝ) : ℂ := mix r (X t) (mix ((l - t) / (l - c)) (X l) (((1 / 2 : ℝ) : ℂ) * (Complex.I * m₂)))

variable {b c : ℝ}

theorem Yy_s (r : ℝ) : W.Yy b r s = X s := by unfold Yy; rw [sub_self, zero_div, mix_zero, mix_self]
theorem Yy_b (hb : s < b) (r : ℝ) : W.Yy b r b = mix r (X b) W.pp := by unfold Yy; rw [div_self (sub_pos.2 hb).ne', mix_one]; rfl
theorem Zz_l (r : ℝ) : W.Zz c r l = X l := by unfold Zz; rw [sub_self, zero_div, mix_zero, mix_self]
theorem Zz_c (hc : c < l) (r : ℝ) : W.Zz c r c = mix r (X c) W.qq := by unfold Zz; rw [div_self (sub_pos.2 hc).ne', mix_one]; rfl

omit W in
theorem frac {x y t : ℝ} (h : x < y) (ht : t ∈ Icc x y) : (t - x) / (y - x) ∈ Icc (0 : ℝ) 1 ∧ (y - t) / (y - x) ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < y - x := sub_pos.2 h
  exact ⟨⟨div_nonneg (by linarith [ht.1]) hp.le, (div_le_one hp).2 (by linarith [ht.2])⟩, div_nonneg (by linarith [ht.2]) hp.le, (div_le_one hp).2 (by linarith [ht.1])⟩

theorem Yy_facts (hb : s < b) (hbl : b ≤ l) (near : ∀ t ∈ Icc s b, jm m₂ (X t) < 0) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc s b) :
    ‖W.Yy b r t‖ ≤ 1 ∧ jm m₂ (W.Yy b r t) < 0 := by
  have f := (frac hb ht).1
  have h1 := W.X1 t ⟨ht.1, ht.2.trans hbl⟩
  have h2 := W.X1 s ⟨le_rfl, W.hsl.le⟩
  refine ⟨mix_norm hr h1 (mix_norm f h2 (W.pp_norm.1.le.trans (by norm_num))), ?_⟩
  have h3 := near t ht
  have h4 := W.jXs
  have h5 := W.sθ₂
  have h6 := W.jpp.1
  have h7 : jm m₂ (mix ((t - s) / (b - s)) (X s) W.pp) < 0 := by
    rw [jm_mix, h4, h6]
    rcases f.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [f.2]
  unfold Yy
  rw [jm_mix]
  change _ + r * jm m₂ (mix ((t - s) / (b - s)) (X s) W.pp) < 0
  rcases hr.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [hr.2, mul_nonneg (sub_nonneg.2 hr.2) (neg_nonneg.2 h3.le), mul_pos h (neg_pos.2 h7)]

theorem Zz_facts (hc : c < l) (hcs : s ≤ c) (near : ∀ t ∈ Icc c l, 0 < jm m₂ (X t)) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc c l) :
    ‖W.Zz c r t‖ ≤ 1 ∧ 0 < jm m₂ (W.Zz c r t) := by
  have f := (frac hc ht).2
  have h1 := W.X1 t ⟨hcs.trans ht.1, ht.2⟩
  have h2 := W.X1 l ⟨W.hsl.le, le_rfl⟩
  refine ⟨mix_norm hr h1 (mix_norm f h2 (W.pp_norm.2.le.trans (by norm_num))), ?_⟩
  have h3 := near t ht
  have h4 := W.jXl
  have h5 := W.sθ₂
  have h6 := W.jpp.2
  have h7 : 0 < jm m₂ (mix ((l - t) / (l - c)) (X l) W.qq) := by
    rw [jm_mix, h4, h6]
    rcases f.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [f.2, mul_nonneg (sub_nonneg.2 f.2) h5.le]
  unfold Zz
  rw [jm_mix]
  change 0 < _ + r * jm m₂ (mix ((l - t) / (l - c)) (X l) W.qq)
  rcases hr.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [hr.2, mul_nonneg (sub_nonneg.2 hr.2) h3.le, mul_pos h h7]

/-- The homotopy of the past. -/
def Fq (b r t : ℝ) : ℂ := W.Pq (min t s) - W.Pq s + φ (W.Yy b r (max t s))
/-- The homotopy of the future. -/
def Gq (c r t : ℝ) : ℂ := W.Qq (max t l) - W.Qq l + φ (W.Zz c r (min t l))

theorem F_le {r t : ℝ} (ht : t ≤ s) : W.Fq b r t = W.Pq t := by
  unfold Fq
  rw [min_eq_left ht, max_eq_right ht, W.Yy_s, ← W.lift s ⟨le_rfl, W.hsl.le⟩, W.P_ge W.hs]; ring
theorem F_ge {r t : ℝ} (ht : s ≤ t) : W.Fq b r t = φ (W.Yy b r t) := by
  unfold Fq; rw [min_eq_right ht, max_eq_left ht]; ring
theorem G_ge {r t : ℝ} (ht : l ≤ t) : W.Gq c r t = W.Qq t := by
  unfold Gq
  rw [max_eq_left ht, min_eq_right ht, W.Zz_l, ← W.lift l ⟨W.hsl.le, le_rfl⟩, W.Q_le W.hl]; ring
theorem G_le {r t : ℝ} (ht : t ≤ l) : W.Gq c r t = φ (W.Zz c r t) := by
  unfold Gq; rw [max_eq_right ht, min_eq_left ht]; ring

theorem F_cont (hb : s < b) (hbl : b ≤ l) (near : ∀ t ∈ Icc s b, jm m₂ (X t) < 0) :
    ContinuousOn (fun p : ℝ × ℝ => W.Fq b p.1 p.2) (Icc 0 1 ×ˢ Icc (s₁ - 1) b) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => W.Pq (min p.2 s)) (Icc 0 1 ×ˢ Icc (s₁ - 1) b) :=
    W.P_cont.comp (by fun_prop) fun p _ => (min_le_right p.2 s).trans (W.hsl.le.trans W.hl)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => X (max p.2 s)) (Icc 0 1 ×ˢ Icc (s₁ - 1) b) :=
    W.Xc.comp (by fun_prop) fun p hp => ⟨le_max_right _ _, max_le (hp.2.2.trans hbl) W.hsl.le⟩
  refine (h1.sub continuousOn_const).add (W.φc.comp ?_ fun p hp => mem_closedBall_zero_iff.2 (W.Yy_facts hb hbl near hp.1 ⟨le_max_right _ _, max_le hp.2.2 hb.le⟩).1)
  exact mix_cont continuousOn_fst h2 (mix_cont (by fun_prop) continuousOn_const continuousOn_const)

theorem G_cont (hc : c < l) (hcs : s ≤ c) (near : ∀ t ∈ Icc c l, 0 < jm m₂ (X t)) :
    ContinuousOn (fun p : ℝ × ℝ => W.Gq c p.1 p.2) (Icc 0 1 ×ˢ Icc c (l₁ + 1)) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => W.Qq (max p.2 l)) (Icc 0 1 ×ˢ Icc c (l₁ + 1)) :=
    W.Q_cont.comp (by fun_prop) fun p _ => (W.hs.trans W.hsl.le).trans (le_max_right p.2 l)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => X (min p.2 l)) (Icc 0 1 ×ˢ Icc c (l₁ + 1)) :=
    W.Xc.comp (by fun_prop) fun p hp => ⟨le_min (hcs.trans hp.2.1) W.hsl.le, min_le_right _ _⟩
  refine (h1.sub continuousOn_const).add (W.φc.comp ?_ fun p hp => mem_closedBall_zero_iff.2 (W.Zz_facts hc hcs near hp.1 ⟨le_min hp.2.1 hc.le, min_le_right _ _⟩).1)
  exact mix_cont continuousOn_fst h2 (mix_cont (by fun_prop) continuousOn_const continuousOn_const)

end Win

end IGBlueprint.Lib.N68_4Fin
