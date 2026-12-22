import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N28_2FinPerDef

/-!
# Node 29.13: a proper line through a simple arc, and simplicity from the rule of loops

`exists_line`: an arc which starts below the real axis, stays above it from the time `τ` on and ends on the circle of radius `R` at
its first visit is, from its lowest point on, a part of a line which is proper up to a rotation. The rest of the line is below the
axis or outside the disc. `simple_after`: a path which has left a connected unbounded set for good is simple from then on if none of its
simple loops has the history just before it outside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N29_1 (ProperLine)

theorem norm_out {q : ℂ} (hq : 0 ≤ q.im) {l : ℝ} (hl : 0 < l) :
    ‖q‖ < ‖((1 + l : ℝ) : ℂ) * q + (l : ℂ) * Complex.I‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  have e1 : (((1 + l : ℝ) : ℂ) * q + (l : ℂ) * Complex.I).re = (1 + l) * q.re := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; simp
  have e2 : (((1 + l : ℝ) : ℂ) * q + (l : ℂ) * Complex.I).im = (1 + l) * q.im + l := by
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; simp
  rw [e1, e2]
  have h1 := mul_nonneg hl.le (mul_self_nonneg q.re)
  have h2 := mul_nonneg hl.le (mul_self_nonneg q.im)
  have h3 := mul_nonneg hl.le (mul_nonneg hl.le (mul_self_nonneg q.re))
  have h4 := mul_nonneg hl.le (mul_nonneg hl.le (mul_self_nonneg q.im))
  have h5 := mul_nonneg hl.le hq
  have h6 := mul_nonneg hl.le h5
  nlinarith [mul_pos hl hl]

/-- **A line through an arc.** -/
theorem exists_line {q : ℝ → ℂ} (hq : Continuous q) {τ₀ τ T R : ℝ} (hlow : ∃ r ∈ Icc τ₀ τ, (q r).im < 0)
    (hhigh : ∀ r ≥ τ, 0 ≤ (q r).im) (hT : τ < T) (hinj : InjOn q (Icc τ₀ T)) (hR : ∀ r ∈ Ico τ₀ T, ‖q r‖ < R)
    (hRT : ‖q T‖ = R) : ∃ (m : ℝ) (f : ℝ → ℂ), τ₀ ≤ m ∧ m < τ ∧ Continuous f ∧
      ProperLine (fun s => -Complex.I * f s) ∧ (∀ s ∈ Icc m T, f s = q s) ∧ (∀ s ≤ m, (f s).im < 0) ∧
      ∀ s > T, R < ‖f s‖ := by
  obtain ⟨r₀, hr₀, hneg⟩ := hlow
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r₀, hr₀⟩ (Complex.continuous_im.comp hq).continuousOn
  have hmin' : ∀ r ∈ Icc τ₀ τ, (q m).im ≤ (q r).im := fun r hr => hmin hr
  have hm0 : (q m).im < 0 := (hmin' _ hr₀).trans_lt hneg
  have hmτ : m < τ := lt_of_not_ge fun h => absurd (hhigh m h) (not_le.2 hm0)
  have hmT : m < T := hmτ.trans hT
  let dn : ℝ → ℂ := fun s => q m + ((s - m : ℝ) : ℂ) * Complex.I
  let up : ℝ → ℂ := fun s => ((1 + (s - T) : ℝ) : ℂ) * q T + ((s - T : ℝ) : ℂ) * Complex.I
  let f : ℝ → ℂ := fun s => if s ≤ m then dn s else if s ≤ T then q s else up s
  have f1 : ∀ s ≤ m, f s = dn s := fun s hs => ite_eq_left hs
  have f2 : ∀ s ∈ Icc m T, f s = q s := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [f1 s h.ge, ← h]; show q m + ((m - m : ℝ) : ℂ) * Complex.I = q m; simp
    · show (if s ≤ m then dn s else if s ≤ T then q s else up s) = _
      rw [ite_eq_right (not_le.2 h), ite_eq_left hs.2]
  have f3 : ∀ s, T < s → f s = up s := fun s hs => by
    show (if s ≤ m then dn s else if s ≤ T then q s else up s) = _
    rw [ite_eq_right (not_le.2 (hmT.trans hs)), ite_eq_right (not_le.2 hs)]
  have dim : ∀ s, (dn s).im = (q m).im + (s - m) := fun s => by
    show (_ + _ : ℂ).im = _
    rw [Complex.add_im, Complex.im_ofReal_mul]; simp
  have uim : ∀ s, (up s).im = (1 + (s - T)) * (q T).im + (s - T) := fun s => by
    show (_ + _ : ℂ).im = _
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; simp
  have hT0 := hhigh T hT.le
  have hdc : Continuous dn := by fun_prop
  have huc : Continuous up := by fun_prop
  have hfc : Continuous f := by
    refine Continuous.if_le hdc (Continuous.if_le hq huc continuous_id continuous_const fun s hs => ?_) continuous_id
      continuous_const fun s hs => ?_
    · have : s = T := hs
      rw [this]; show q T = ((1 + (T - T) : ℝ) : ℂ) * q T + ((T - T : ℝ) : ℂ) * Complex.I
      simp
    · have : s = m := hs
      rw [this, ite_eq_left hmT.le]; show q m + ((m - m : ℝ) : ℂ) * Complex.I = q m
      simp
  have hbelow : ∀ s < m, (f s).im < (q m).im := fun s hs => by rw [f1 s hs.le, dim]; linarith
  have hout : ∀ s > T, R < ‖f s‖ := fun s hs => by
    rw [f3 s hs, ← hRT]; exact norm_out hT0 (by linarith [show T < s from hs])
  have hupim : ∀ s > T, s - T ≤ (f s).im := fun s hs => by
    have hs : T < s := hs
    rw [f3 s hs, uim]; nlinarith
  have hlt : ∀ a b, a < b → f a ≠ f b := fun a b hab he => by
    have hsubI : Icc m T ⊆ Icc τ₀ T := Icc_subset_Icc hm.1 le_rfl
    rcases lt_or_ge a m with h1 | h1
    · have h2 := hbelow a h1
      rcases le_or_gt b m with h3 | h3
      · rw [f1 a h1.le, f1 b h3] at he
        have := congrArg Complex.im he
        rw [dim, dim] at this; linarith
      · rcases le_or_gt b T with h4 | h4
        · rw [he, f2 b ⟨h3.le, h4⟩] at h2
          rcases le_or_gt b τ with h5 | h5
          · linarith [hmin' b ⟨hm.1.trans h3.le, h5⟩]
          · linarith [hhigh b h5.le]
        · rw [he] at h2
          linarith [hupim b h4]
    · rcases le_or_gt b T with h4 | h4
      · rw [f2 a ⟨h1, hab.le.trans h4⟩, f2 b ⟨h1.trans hab.le, h4⟩] at he
        exact hab.ne (hinj (hsubI ⟨h1, hab.le.trans h4⟩) (hsubI ⟨h1.trans hab.le, h4⟩) he)
      · rcases le_or_gt a T with h5 | h5
        · have h6 := hout b h4
          rw [← he, f2 a ⟨h1, h5⟩] at h6
          rcases h5.lt_or_eq with h7 | h7
          · linarith [hR a ⟨hm.1.trans h1, h7⟩]
          · rw [h7, hRT] at h6; exact lt_irrefl _ h6
        · rw [f3 a h5, f3 b h4] at he
          have := congrArg Complex.im he
          rw [uim, uim] at this; nlinarith
  have hre : ∀ s, (-Complex.I * f s).re = (f s).im := fun s => by simp
  refine ⟨m, f, hm.1, hmτ, hfc, ⟨continuous_const.mul hfc, fun a b he => ?_, ?_, ?_⟩, f2,
    fun s hs => (by rw [f1 s hs, dim]; linarith), hout⟩
  · have he' : f a = f b := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) he
    rcases lt_trichotomy a b with h | h | h
    · exact absurd he' (hlt a b h)
    · exact h
    · exact absurd he'.symm (hlt b a h)
  · refine tendsto_atBot_mono' atBot (f₁ := fun s => (q m).im + (s - m)) ?_
      (tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_right _ _ tendsto_id))
    filter_upwards [eventually_le_atBot m] with s hs
    show (-Complex.I * f s).re ≤ _
    rw [hre, f1 s hs, dim]
  · refine tendsto_atTop_mono' atTop (f₁ := fun s => s - T) ?_ (tendsto_atTop_add_const_right _ _ tendsto_id)
    filter_upwards [eventually_gt_atTop T] with s hs
    show _ ≤ (-Complex.I * f s).re
    rw [hre]; exact hupim s hs

/-- The first closing of a loop. -/
theorem first_loop {z : ℝ → ℂ} (hz : Continuous z) (hloc : ∀ t, ∃ d > 0, InjOn z (ball t d)) {τ : ℝ}
    (hn : ¬ InjOn z (Ici τ)) : ∃ a b, τ ≤ a ∧ a < b ∧ z a = z b ∧ InjOn z (Ico τ b) := by
  obtain ⟨a₀, b₀, h1, h2, h3⟩ : ∃ a₀ b₀, τ ≤ a₀ ∧ a₀ < b₀ ∧ z a₀ = z b₀ := by
    unfold InjOn at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, he, hne⟩ := hn
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x, y, hx, h, he⟩
    · exact ⟨y, x, hy, h, he.symm⟩
  let U : Set (ℝ × ℝ) := {x | ∃ c d, x ∈ ball c d ×ˢ ball c d ∧ InjOn z (ball c d)}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨c, d, hx, hi⟩
    exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hx) fun y hy => ⟨c, d, hy, hi⟩
  let K : Set (ℝ × ℝ) := (Icc τ b₀ ×ˢ Icc τ b₀) ∩ ({x | x.1 ≤ x.2 ∧ z x.1 = z x.2} \ U)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_eq (hz.comp continuous_fst) (hz.comp continuous_snd))).sdiff hU)
  have hin : ∀ x y, τ ≤ x → x < y → y ≤ b₀ → z x = z y → (x, y) ∈ K := fun x y e1 e2 e3 e4 =>
    ⟨⟨⟨e1, e2.le.trans e3⟩, ⟨e1.trans e2.le, e3⟩⟩, ⟨e2.le, e4⟩, fun ⟨c, d, hx, hi⟩ => e2.ne (hi hx.1 hx.2 e4)⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := hK.exists_isMinOn ⟨_, hin a₀ b₀ h1 h2 le_rfl h3⟩ continuous_snd.continuousOn
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩ := hab
  have hlt : a < b := lt_of_le_of_ne c3 fun h => c5 (by
    obtain ⟨d, hd, hi⟩ := hloc a
    have h : a = b := h
    exact ⟨a, d, ⟨mem_ball_self hd, by show b ∈ _; rw [← h]; exact mem_ball_self hd⟩, hi⟩)
  have hno : ∀ x y, τ ≤ x → x < y → y < b → z x ≠ z y := fun x y e1 e2 e3 e4 =>
    absurd (hmin (hin x y e1 e2 (e3.le.trans c2.2) e4)) (not_le.2 e3)
  refine ⟨a, b, c1.1, hlt, c4, fun x hx y hy he => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact absurd he (hno x y hx.1 h hy.2)
  · exact h
  · exact absurd he.symm (hno y x hy.1 h hx.2)

/-- **The path is simple after it has left the set for good.** -/
theorem simple_after {z : ℝ → ℂ} (hz : Continuous z) (hloc : ∀ t, ∃ d > 0, InjOn z (ball t d)) {S : Set ℂ}
    (hS : IsPreconnected S) (hSu : ¬ Bornology.IsBounded S) {τ : ℝ} (hoff : ∀ r ≥ τ, z r ∉ S)
    (hfr : ∃ᶠ r in 𝓝[<] τ, z r ∈ S)
    (hloop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b)) :
    InjOn z (Ici τ) := by
  by_contra hn
  obtain ⟨a, b, h1, h2, h3, h4⟩ := first_loop hz hloc hn
  refine hloop a b h2 h3 (h4.mono (Ico_subset_Ico h1 le_rfl)) ?_
  set C := z '' Icc a b
  have hSC : S ⊆ Cᶜ := by
    rintro _ hx ⟨r, hr, rfl⟩
    exact hoff r (h1.trans hr.1) hx
  have hoffC : ∀ r ∈ Ico τ a, z r ∉ C := by
    rintro r hr ⟨t, ht, he⟩
    have hrI : r ∈ Ico τ b := ⟨hr.1, hr.2.trans h2⟩
    rcases ht.2.lt_or_eq with h | h
    · exact absurd (h4 ⟨h1.trans ht.1, h⟩ hrI he) (hr.2.trans_le ht.1).ne'
    · rw [h, ← h3] at he
      exact absurd (h4 ⟨h1, h2⟩ hrI he) hr.2.ne'
  rcases h1.eq_or_lt with h5 | h5
  · rw [← h5]
    exact hfr.mono fun r hr => ⟨S, hSC, hS, hr, hSu⟩
  · have hCc : IsClosed C := (isCompact_Icc.image hz).isClosed
    have h6 : ∀ᶠ r in 𝓝 τ, z r ∉ C := hz.continuousAt (hCc.isOpen_compl.mem_nhds (hoffC τ ⟨le_rfl, h5⟩))
    obtain ⟨η, hη, h7⟩ := Metric.eventually_nhds_iff.1 h6
    obtain ⟨r₀, hr₀, hr₁, hr₂⟩ := (hfr.and_eventually
      ((eventually_mem_nhdsWithin (a := τ) (s := Iio τ)).and
        (nhdsWithin_le_nhds (Ioi_mem_nhds (show τ - η < τ by linarith))))).exists
    have hr₁ : r₀ < τ := hr₁
    have hr₂ : τ - η < r₀ := hr₂
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsLT h5] with s hs
    refine ⟨S ∪ z '' Icc r₀ s, union_subset hSC ?_, ?_, Or.inr ⟨s, ⟨by linarith [hs.1], le_rfl⟩, rfl⟩,
      fun h => hSu (h.subset subset_union_left)⟩
    · rintro _ ⟨r, hr, rfl⟩
      rcases lt_or_ge r τ with h | h
      · exact h7 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1])
      · exact hoffC r ⟨h, hr.2.trans_lt hs.2⟩
    · exact hS.union (z r₀) hr₀ ⟨r₀, ⟨le_rfl, by linarith [hs.1]⟩, rfl⟩
        (isPreconnected_Icc.image z hz.continuousOn)

end IGBlueprint.Lib.N29_13Fin
