import IGBlueprint.Lib.PrintedP8dArcInt

/-!
One integer for a whole simple arc of a ray: side charts exist about every inner point, the force
point of the canonical ray of the arc has no image inside them, and the difference of the two means
is locally, hence globally, the same multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

theorem continuousOn_of_comp_arc {A : ℝ → ℂ} {a b : ℝ} (hA : ContinuousOn A (Icc a b))
    (hAi : InjOn A (Icc a b)) {g : ℝ → ℝ} {S : Set ℝ} (hg : MapsTo g S (Icc a b))
    (hc : ContinuousOn (fun x => A (g x)) S) : ContinuousOn g S := by
  rw [continuousOn_iff_continuous_restrict]
  have hemb : IsClosedEmbedding ((Icc a b).restrict A) :=
    hA.restrict.isClosedEmbedding (injOn_iff_injective.1 hAi)
  have h1 : Continuous (hg.restrict g S (Icc a b)) :=
    hemb.isInducing.continuous_iff.2 hc.restrict
  exact continuous_subtype_val.comp h1

theorem exists_sideChart_at {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ}
    (hinj : InjOn e.η (Icc s r)) {t0 : ℝ} (ht0 : t0 ∈ Ioo s r) :
    ∃ (F G : ℂ → ℂ) (τ : ℝ → ℝ), SideChart e s r F G τ true ∧ τ 0 = t0 := by
  have hsr : s < r := ht0.1.trans ht0.2
  have hrs : 0 < r - s := sub_pos.2 hsr
  have hηc := continuous_eta h
  set ε : ℝ := min (t0 - s) (r - t0) / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min (sub_pos.2 ht0.1) (sub_pos.2 ht0.2))
  have hε1 : ε < t0 - s :=
    lt_of_lt_of_le (half_lt_self (lt_min (sub_pos.2 ht0.1) (sub_pos.2 ht0.2))) (min_le_left _ _)
  have hε2 : ε < r - t0 :=
    lt_of_lt_of_le (half_lt_self (lt_min (sub_pos.2 ht0.1) (sub_pos.2 ht0.2))) (min_le_right _ _)
  set C := e.η '' (Icc s (t0 - ε) ∪ Icc (t0 + ε) r) with hC
  have hCc : IsClosed C := ((isCompact_Icc.union isCompact_Icc).image hηc).isClosed
  have htC : e.η t0 ∉ C := by
    rintro ⟨u, hu, hut⟩
    have huI : u ∈ Icc s r := by
      rcases hu with hu | hu
      · exact ⟨hu.1, by linarith [hu.2, ht0.2]⟩
      · exact ⟨by linarith [hu.1, ht0.1], hu.2⟩
    have := hinj huI (Ioo_subset_Icc_self ht0) hut
    rcases hu with hu | hu
    · linarith [hu.2]
    · linarith [hu.1]
  obtain ⟨δ1, hδ1, hδ1C⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl _ htC
  have hη0 : e.η t0 ≠ 0 := eta_ne h t0
  have hn0 : 0 < ‖e.η t0‖ := norm_pos_iff.2 hη0
  set δ : ℝ := min (δ1 / 2) (‖e.η t0‖ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hδ1) (half_pos hn0)
  have hδa : δ ≤ δ1 / 2 := min_le_left _ _
  have hδb : δ ≤ ‖e.η t0‖ / 2 := min_le_right _ _
  set A : ℝ → ℂ := fun x => e.η (s + (r - s) * x) with hA
  have haff : MapsTo (fun x : ℝ => s + (r - s) * x) (Icc 0 1) (Icc s r) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hAc : ContinuousOn A (Icc 0 1) := (hηc.comp (by fun_prop)).continuousOn
  have hAi : InjOn A (Icc 0 1) := fun x hx y hy hxy => by
    have := hinj (haff hx) (haff hy) hxy
    exact mul_left_cancel₀ hrs.ne' (add_left_cancel this)
  set x0 : ℝ := (t0 - s) / (r - s) with hx0
  have hx0I : x0 ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.2 ht0.1) hrs, (div_lt_one hrs).2 (by linarith [ht0.2])⟩
  have hsx0 : s + (r - s) * x0 = t0 := by
    rw [hx0, mul_div_cancel₀ _ hrs.ne', add_sub_cancel]
  have hAx0 : A x0 = e.η t0 := by rw [hA]; dsimp only; rw [hsx0]
  have hAim : A '' Icc 0 1 = e.η '' Icc s r := by
    have h3 : (fun x : ℝ => s + (r - s) * x) '' Icc 0 1 = Icc s r := by
      have hf : (fun x : ℝ => s + (r - s) * x) = (fun y => s + y) ∘ fun x => (r - s) * x := rfl
      rw [hf, image_comp, image_mul_left_Icc hrs.le zero_le_one, image_const_add_Icc]
      congr 1 <;> ring
    rw [← h3, image_image]
  obtain ⟨f, -, R, sf, -, hR, hf0, -, ⟨hfc, hfi, hfd, hfm, hfb, hsm⟩, -⟩ :=
    exists_side_charts (arc := A) ⟨hAc, hAi⟩ hx0I hδ0
  rw [hAx0] at hf0 hfm
  rw [hAim] at hfm
  set Z : ℂ → ℂ := fun w => (R:ℂ) * w with hZ
  have hR' : (R:ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hZm : MapsTo Z (halfDisk 1) (halfDisk R) := by
    intro w hw
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.2
    refine ⟨?_, ?_⟩
    · show 0 < ((R:ℂ) * w).im
      rw [im_ofReal_mul]; exact mul_pos hR hw.1
    · rw [mem_ball_zero_iff]
      show ‖(R:ℂ) * w‖ < R
      rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR hwn
  have hRI : ∀ x ∈ Ioo (-1 : ℝ) 1, R * x ∈ Ioo (-R) R := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hZc : ∀ y ∈ Ioo (-R) R, (y:ℂ) ∈ closure (halfDisk R) := by
    intro y hy
    set x : ℝ := y / R with hx
    have hxI : x ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨?_, (div_lt_one hR).2 hy.2⟩
      rw [hx, lt_div_iff₀ hR, neg_one_mul]; exact hy.1
    have h1 : (x:ℂ) ∈ closure (halfDisk 1) := N27_5.flat_subset_closure ⟨x, hxI, rfl⟩
    have h2 : Z x = (y:ℂ) := by
      rw [hZ]; dsimp only; rw [hx]; push_cast; field_simp
    rw [← h2]
    have hcZ : Continuous Z := by rw [hZ]; fun_prop
    exact map_mem_closure hcZ h1 hZm
  set τ : ℝ → ℝ := fun x => s + (r - s) * sf (R * x) with hτ
  set F : ℂ → ℂ := fun w => f (Z w) with hF
  have hsfc : ContinuousOn sf (Ioo (-R) R) := by
    refine continuousOn_of_comp_arc hAc hAi (fun y hy => (hfb y hy).1) ?_
    refine ContinuousOn.congr ?_ fun y hy => (hfb y hy).2.symm
    exact hfc.comp continuous_ofReal.continuousOn hZc
  have hbv : ∀ x ∈ Ioo (-1 : ℝ) 1, f ((R * x : ℝ) : ℂ) = e.η (τ x) := fun x hx =>
    (hfb _ (hRI x hx)).2
  have hFlim : ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))) := by
    intro x hx
    have h1 := hfc _ (hZc _ (hRI x hx))
    have h2 : Tendsto Z (𝓝[halfDisk 1] (x : ℂ))
        (𝓝[closure (halfDisk R)] ((R * x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous Z := by rw [hZ]; fun_prop
        have h4 := h3.tendsto (x:ℂ)
        have h5 : Z x = ((R * x : ℝ) : ℂ) := by rw [hZ]; push_cast; ring
        rw [h5] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (hZm hw)
    rw [← hbv x hx]
    exact h1.tendsto.comp h2
  have hFball : ∀ w ∈ halfDisk 1, F w ∈ ball (e.η t0) δ := fun w hw => (hfm (hZm hw)).1
  have hble : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖e.η (τ x) - e.η t0‖ ≤ δ := by
    intro x hx
    haveI := halfDisk_one_neBot hx
    refine le_of_tendsto ((hFlim x hx).sub_const (e.η t0)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (mem_ball_iff_norm.1 (hFball w hw)).le
  have hτI : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x ∈ Icc s r := fun x hx =>
    haff (hfb _ (hRI x hx)).1
  have hτin : MapsTo τ (Ioo (-1) 1) (Ioo (t0 - ε) (t0 + ε)) := by
    intro x hx
    have hnC : e.η (τ x) ∉ C := by
      refine hδ1C (mem_ball_iff_norm.2 ((hble x hx).trans_lt ?_))
      linarith
    have h1 := hτI x hx
    refine ⟨?_, ?_⟩
    · by_contra hcon
      exact hnC ⟨_, Or.inl ⟨h1.1, not_lt.1 hcon⟩, rfl⟩
    · by_contra hcon
      exact hnC ⟨_, Or.inr ⟨not_lt.1 hcon, h1.2⟩, rfl⟩
  have hτc : ContinuousOn τ (Ioo (-1) 1) :=
    continuousOn_const.add (continuousOn_const.mul
      (hsfc.comp (by fun_prop : Continuous fun x : ℝ => R * x).continuousOn hRI))
  have hτm : StrictMonoOn τ (Ioo (-1) 1) := by
    intro a ha b hb hab
    have h1 := hsm (hRI a ha) (hRI b hb) (mul_lt_mul_of_pos_left hab hR)
    have h2 := mul_lt_mul_of_pos_left h1 hrs
    show s + (r - s) * sf (R * a) < s + (r - s) * sf (R * b)
    linarith
  have h0I : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hτ0 : τ 0 = t0 := by
    have h1 := hbv 0 h0I
    rw [mul_zero, ofReal_zero, hf0] at h1
    exact (hinj (hτI 0 h0I) (Ioo_subset_Icc_self ht0) h1.symm)
  set G : ℂ → ℂ := fun w => e.tipLog t0 + Complex.log (F w / e.η t0) with hG
  have hslit : ∀ z : ℂ, ‖z - e.η t0‖ ≤ δ → z / e.η t0 ∈ slitPlane := by
    intro z hz
    left
    have h3 : ‖z / e.η t0 - 1‖ < 1 := by
      rw [div_sub_one hη0, norm_div, div_lt_one hn0]
      exact hz.trans_lt (hδb.trans_lt (half_lt_self hn0))
    have h4 := (abs_re_le_norm (z / e.η t0 - 1)).trans_lt h3
    rw [sub_re, one_re, abs_lt] at h4
    linarith [h4.1]
  have hFd : DifferentiableOn ℂ F (halfDisk 1) :=
    hfd.comp (by rw [hZ]; fun_prop : Differentiable ℂ Z).differentiableOn hZm
  have hFs : ∀ w ∈ halfDisk 1, F w / e.η t0 ∈ slitPlane := fun w hw =>
    hslit _ (mem_ball_iff_norm.1 (hFball w hw)).le
  have hGexp : ∀ z : ℂ, z / e.η t0 ∈ slitPlane →
      exp (e.tipLog t0 + Complex.log (z / e.η t0)) = z := by
    intro z hz
    rw [exp_add, h.exp_tip, exp_log (slitPlane_ne_zero hz), mul_div_cancel₀ _ hη0]
  set g : ℝ → ℂ := fun x => e.tipLog t0 + Complex.log (e.η (τ x) / e.η t0) with hg
  have hGlim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto G (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (g x)) := by
    intro x hx
    exact (((hFlim x hx).div_const _).clog (hslit _ (hble x hx))).const_add _
  have hgc : ContinuousOn g (Ioo (-1) 1) :=
    continuousOn_const.add ((((hηc.comp_continuousOn hτc).div_const _)).clog
      fun x hx => hslit _ (hble x hx))
  have hgt : ∀ x ∈ Ioo (-1 : ℝ) 1, g x = e.tipLog (τ x) := by
    have hex : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ m : ℤ, g x - e.tipLog (τ x) = m * (2 * π * I) := by
      intro x hx
      have h1 : exp (g x) = exp (e.tipLog (τ x)) := by
        rw [hg]; dsimp only
        rw [hGexp _ (hslit _ (hble x hx)), h.exp_tip]
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have himv : ∀ (z : ℂ) (m : ℤ), z = m * (2 * π * I) → z.im / (2 * π) = m := by
      intro z m hz
      rw [hz, div_eq_iff Real.two_pi_pos.ne']
      simp
    set n : ℝ → ℝ := fun x => (g x - e.tipLog (τ x)).im / (2 * π) with hn
    have hnc : ContinuousOn n (Ioo (-1) 1) :=
      (continuous_im.comp_continuousOn (hgc.sub (h.cont_tip.comp_continuousOn hτc))).div_const _
    have hni : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ m : ℤ, n x = m := fun x hx => by
      obtain ⟨m, hm⟩ := hex x hx
      exact ⟨m, himv _ m hm⟩
    intro x hx
    have h1 := int_valued_const isPreconnected_Ioo hnc hni hx h0I
    have h2 : n 0 = 0 := by
      have h3 : g 0 = e.tipLog (τ 0) := by
        rw [hg]; dsimp only
        rw [hτ0, div_self hη0, log_one, add_zero]
      rw [hn]; dsimp only
      rw [h3, sub_self, zero_im, zero_div]
    obtain ⟨m, hm⟩ := hex x hx
    have h4 : (m:ℝ) = 0 := by rw [← himv _ m hm]; exact h1.trans h2
    have h5 : m = 0 := by exact_mod_cast h4
    rw [h5, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hm
  refine ⟨F, G, τ, ⟨hFd, ?_, ?_, hτc, hτm, ?_, hFlim, ?_, ?_, ?_⟩, hτ0⟩
  · intro a ha b hb hab
    exact mul_left_cancel₀ hR'
      (hfi (subset_closure (hZm ha)) (subset_closure (hZm hb)) hab)
  · exact fun w hw => (hfm (hZm hw)).2
  · exact ⟨t0 - ε, t0 + ε, by linarith, by linarith, by linarith, hτin⟩
  · exact ((hFd.div_const _).clog hFs).const_add _
  · exact fun w hw => hGexp _ (hFs w hw)
  · intro x hx
    rw [← hgt x hx]; exact hGlim x hx

/-- What the two means do near a point of the arc: their difference is `n` periods. -/
def NearValue (k : ℝ) (e : PlaneRay) (s r : ℝ) (E : PlaneRay) (T t : ℝ) (n : ℤ) : Prop :=
  ∃ a b : ℝ, s < a ∧ a < t ∧ t < b ∧ b < r ∧ b ∈ range ((↑) : ℚ → ℝ) ∧
    (∀ u ∈ Icc a b, Single e r u) ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ z ∈ closedBall (e.η t) δ, z ∈ e.trace b → z ∈ e.η '' Icc a b) ∧
      (∀ z ∈ ball (e.η t) δ, z ∉ e.η '' Icc a b →
        z ∈ e.exterior b ∧ z - e.η s ∈ E.exterior T ∧ z ∉ e.η '' Icc s r) ∧
      ∀ y ∈ e.η '' Icc a b ∩ ball (e.η t) δ,
        Tendsto (fun z => e.mean (Seed.flow k 0 0) b z -
            E.mean (Seed.flow k 0 0) T (z - e.η s))
          (𝓝[ball (e.η t) δ \ e.η '' Icc a b] y) (𝓝 (n * period k))

theorem exists_nearValue (hS : CommonArc) {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) {t : ℝ} (ht : t ∈ Ioo s r) (hsingle : Single e r t) :
    ∃ n : ℤ, NearValue k e s r E T t n := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6, n, δ, h7, h8, h9, h10⟩ :=
    common_near hS hk hk4 h hcan hE ht hsingle
  exact ⟨n, a, b, h1, h2, h3, h4, h5, h6, δ, h7, h8, h9, h10⟩

theorem exists_chartCoord {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ} {E : PlaneRay}
    {T : ℝ} (hE : ArcCopy e s r E T) {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool}
    (hF : SideChart e s r F G τ dir) :
    ∃ (P : ℂ → ℂ) (θ : ℝ → ℝ), ChartCoord E T F (e.η s) P θ := by
  obtain ⟨htrE, hextE⟩ := hE.trace_exterior h
  have hu := ((hE.can.1.2.2.2 T le_rfl).2.1).1
  refine chart_coord hu hF.diff hF.inj (fun w hw =>
    hextE _ (by rw [sub_add_cancel]; exact hF.off hw)) fun x hx => ?_
  refine ⟨e.η (τ x) - e.η s, fun hc => ?_, (hF.lim x hx).sub_const _⟩
  refine N21_3.exterior_subset_outside hu hc ((htrE _).2 ?_)
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have h1 := hτmaps hx
  rw [sub_add_cancel]
  exact mem_image_of_mem _ ⟨(hs0.trans h1.1).le, (h1.2.trans hs1).le⟩

theorem exists_good_point {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ}
    (hinj : InjOn e.η (Icc s r)) {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool}
    (hF : SideChart e s r F G τ dir) {α β : ℝ} (hα : -1 < α) (hαβ : α < β) (hβ : β < 1) :
    ∃ x ∈ Ioo α β, GoodTime e r (τ x) := by
  have hsub : Icc α β ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
  have hαm := hsub (left_mem_Icc.2 hαβ.le)
  have hβm := hsub (right_mem_Icc.2 hαβ.le)
  have hne : τ α ≠ τ β := by
    have h1 := hF.mono
    cases dir
    · simp only [Bool.false_eq_true, if_false] at h1
      exact (h1 hαm hβm hαβ).ne'
    · simp only [if_true] at h1
      exact (h1 hαm hβm hαβ).ne
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have hmin : s ≤ min (τ α) (τ β) :=
    le_min (hs0.trans (hτmaps hαm).1).le (hs0.trans (hτmaps hβm).1).le
  have hmax : max (τ α) (τ β) ≤ r :=
    max_le ((hτmaps hαm).2.trans hs1).le ((hτmaps hβm).2.trans hs1).le
  obtain ⟨t, ht, hgood⟩ := exists_goodTime h hinj hmin (min_lt_max.2 hne) hmax
  have h2 : t ∈ τ '' uIcc α β :=
    intermediate_value_uIcc (by rw [uIcc_of_le hαβ.le]; exact hF.cont.mono hsub)
      (Ioo_subset_Icc_self ht)
  rw [uIcc_of_le hαβ.le] at h2
  obtain ⟨x, hx, hxt⟩ := h2
  have hxa : x ≠ α := by
    rintro rfl
    rcases le_total (τ x) (τ β) with h3 | h3
    · rw [min_eq_left h3, hxt] at ht; exact lt_irrefl _ ht.1
    · rw [max_eq_left h3, hxt] at ht; exact lt_irrefl _ ht.2
  have hxb : x ≠ β := by
    rintro rfl
    rcases le_total (τ α) (τ x) with h3 | h3
    · rw [max_eq_right h3, hxt] at ht; exact lt_irrefl _ ht.2
    · rw [min_eq_right h3, hxt] at ht; exact lt_irrefl _ ht.1
  replace hx : x ∈ Ioo α β := ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
  exact ⟨x, hx, hxt ▸ hgood⟩

/-- At a good point of a side chart the value near the point is read off the chart. -/
theorem chart_match {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : PlaneRay} (h : N27_5.GoodRay e)
    {s r : ℝ} {E : PlaneRay} {T : ℝ} (hE : ArcCopy e s r E T) {F G : ℂ → ℂ} {τ : ℝ → ℝ}
    {dir : Bool} (hF : SideChart e s r F G τ dir) {P : ℂ → ℂ} {θ : ℝ → ℝ}
    (hP : ChartCoord E T F (e.η s) P θ) :
    ∃ c : ℝ, ∀ x0 ∈ Ioo (-1 : ℝ) 1, GoodTime e r (τ x0) → cis (θ x0 + E.V T) ≠ 1 →
      ∀ n : ℤ, NearValue k e s r E T (τ x0) n →
        (n : ℝ) * period k = c - stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ x0) := by
  obtain ⟨c, hc⟩ := chart_values hk hk4 h hE hF hP
  refine ⟨c, fun x0 hx0 hgood hV n hn => ?_⟩
  obtain ⟨a, b, hsa, hat, htb, hbr, hbq, -, δ, hδ, -, hext, hlim⟩ := hn
  haveI := halfDisk_one_neBot hx0
  have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ),
      F w ∈ ball (e.η (τ x0)) δ \ e.η '' Icc a b ∧ F w ∈ e.exterior b := by
    filter_upwards [(hF.lim x0 hx0).eventually (ball_mem_nhds _ hδ), self_mem_nhdsWithin]
      with w h1 h2
    have h3 : F w ∉ e.η '' Icc s r := hF.off h2
    have h4 : F w ∉ e.η '' Icc a b := fun hc => h3 (image_mono (Icc_subset_Icc hsa.le hbr.le) hc)
    exact ⟨⟨h1, h4⟩, (hext _ h1 h4).1⟩
  have h1 := hc x0 hx0 b htb hbr (fun v hv hvt => hgood.1 v (hv.trans hbr.le) hvt)
    (hev.mono fun _ h => h.2) (fun ρ hρ => by
      obtain ⟨q, rfl⟩ : ρ ∈ range ((↑) : ℚ → ℝ) := by
        rcases mem_insert_iff.1 hρ with rfl | hρ
        · exact hbq
        · exact hρ
      exact hgood.2 q) (chart_tip_off h hE hF hP x0 hx0) hV
  have hyt : e.η (τ x0) ∈ e.η '' Icc a b ∩ ball (e.η (τ x0)) δ :=
    ⟨mem_image_of_mem _ ⟨hat.le, htb.le⟩, mem_ball_self hδ⟩
  have h2 : Tendsto F (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[ball (e.η (τ x0)) δ \ e.η '' Icc a b] (e.η (τ x0))) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.lim x0 hx0, hev.mono fun _ h => h.1⟩
  exact tendsto_nhds_unique ((hlim _ hyt).comp h2) h1

theorem cis_eq_one_iff_int (t : ℝ) : cis t = 1 ↔ ∃ m : ℤ, t / (2 * π) = m := by
  unfold cis
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  rw [div_eq_iff Real.two_pi_pos.ne']
  constructor
  · intro h
    have := congrArg Complex.im h
    simpa using this
  · intro h
    rw [h]; push_cast; ring

/-- **The force point of the canonical ray of a simple arc has no image inside a side chart.** -/
theorem chart_force_off (hS : CommonArc) {e : PlaneRay} (h : N27_5.GoodRay e)
    (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ} (hE : ArcCopy e s r E T)
    {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool} (hF : SideChart e s r F G τ dir) {P : ℂ → ℂ}
    {θ : ℝ → ℝ} (hP : ChartCoord E T F (e.η s) P θ) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, cis (θ x + E.V T) ≠ 1 := by
  intro x1 hx1 hc
  have h1k : (0:ℝ) < 1 := one_pos
  have h1k4 : (1:ℝ) < 4 := by norm_num
  obtain ⟨c, hmatch⟩ := chart_match h1k h1k4 h hE hF hP
  obtain ⟨m, hm⟩ := (cis_eq_one_iff_int _).1 hc
  set g : ℝ → ℝ := fun x => (θ x + E.V T) / (2 * π) with hg
  have hgc : ContinuousOn g (Ioo (-1) 1) := (hP.cont.add continuousOn_const).div_const _
  have hgm : StrictMonoOn g (Ioo (-1) 1) := fun a ha b hb hab => by
    have := hP.mono ha hb hab
    exact div_lt_div_of_pos_right (by linarith) Real.two_pi_pos
  have hgx1 : g x1 = m := hm
  have hnear : ∀ᶠ x in 𝓝 x1, x ∈ Ioo (-1 : ℝ) 1 ∧ g x ∈ Ioo ((m:ℝ) - 1) (m + 1) := by
    have h2 := hgc.continuousAt (isOpen_Ioo.mem_nhds hx1)
    refine (isOpen_Ioo.eventually_mem hx1).and (h2 (Ioo_mem_nhds ?_ ?_))
    · rw [hgx1]; linarith
    · rw [hgx1]; linarith
  obtain ⟨ρ, hρ, hρn⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ' := ρ / 2 with hρ'
  have hρ'0 : 0 < ρ' := half_pos hρ
  have hin : ∀ x ∈ Icc (x1 - ρ') (x1 + ρ'), x ∈ Ioo (-1 : ℝ) 1 ∧
      g x ∈ Ioo ((m:ℝ) - 1) (m + 1) := by
    intro x hx
    refine hρn ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hL := (hin (x1 - ρ') (left_mem_Icc.2 (by linarith))).1
  have hR := (hin (x1 + ρ') (right_mem_Icc.2 (by linarith))).1
  obtain ⟨xl, hxl, hgl⟩ := exists_good_point h hE.inj hF hL.1 (by linarith : x1 - ρ' < x1) hx1.2
  obtain ⟨xr, hxr, hgr⟩ := exists_good_point h hE.inj hF hx1.1 (by linarith : x1 < x1 + ρ') hR.2
  have hl := hin xl ⟨hxl.1.le, by linarith [hxl.2]⟩
  have hr := hin xr ⟨by linarith [hxr.1], hxr.2.le⟩
  have hgl1 : g xl < m := hgx1 ▸ hgm hl.1 hx1 hxl.2
  have hgr1 : (m:ℝ) < g xr := hgx1 ▸ hgm hx1 hr.1 hxr.1
  have hfl : ⌊g xl⌋ = m - 1 := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨hl.2.1.le, by linarith⟩
  have hfr : ⌊g xr⌋ = m := by
    rw [Int.floor_eq_iff]
    exact ⟨hgr1.le, hr.2.2⟩
  have hVl : cis (θ xl + E.V T) ≠ 1 := fun hcc => by
    obtain ⟨j, hj⟩ := (cis_eq_one_iff_int _).1 hcc
    have h2 : g xl = j := hj
    have h3 := hl.2.1
    rw [h2] at h3 hgl1
    have h4 : m - 1 < j := by exact_mod_cast h3
    have h5 : j < m := by exact_mod_cast hgl1
    omega
  have hVr : cis (θ xr + E.V T) ≠ 1 := fun hcc => by
    obtain ⟨j, hj⟩ := (cis_eq_one_iff_int _).1 hcc
    have h2 : g xr = j := hj
    have h3 := hr.2.2
    rw [h2] at h3 hgr1
    have h4 : j < m + 1 := by exact_mod_cast h3
    have h5 : m < j := by exact_mod_cast hgr1
    omega
  have hUf : ⌊(θ xl + E.U T) / (2 * π)⌋ = ⌊(θ xr + E.U T) / (2 * π)⌋ := by
    refine floor_const_of_ne isPreconnected_Ioo (f := fun x => (θ x + E.U T) / (2 * π))
      ((hP.cont.add continuousOn_const).div_const _) (fun x hx j hj => ?_) hl.1 hr.1
    exact chart_tip_off h hE hF hP x hx ((cis_eq_one_iff_int _).2 ⟨j, hj⟩)
  obtain ⟨sl0, sl1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have htI : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x ∈ Ioo s r := fun x hx =>
    ⟨hs0.trans (hτmaps hx).1, (hτmaps hx).2.trans hs1⟩
  obtain ⟨nl, hnl⟩ := exists_nearValue hS h1k h1k4 h hcan hE (htI _ hl.1) hgl.1
  obtain ⟨nr, hnr⟩ := exists_nearValue hS h1k h1k4 h hcan hE (htI _ hr.1) hgr.1
  have el := hmatch xl hl.1 hgl hVl nl hnl
  have er := hmatch xr hr.1 hgr hVr nr hnr
  have hper : period 1 = 3 * π := by
    unfold period chi QuantumZipper.chiC
    rw [Real.sqrt_one]; ring
  have hst : ∀ x : ℝ, stair (Seed.flow 1 0 0) (E.U T) (E.V T) (θ x)
      = 2 * π * ⌊(θ x + E.U T) / (2 * π)⌋ + π * ⌊g x⌋ := by
    intro x
    have hq : (Seed.flow 1 0 0).q = 1 := rfl
    have hρ1 : (Seed.flow 1 0 0).ρ = 1 := by
      show 2 - 1 + fullTurn * 0 / lam 1 = (1:ℝ)
      rw [mul_zero, zero_div]; norm_num
    unfold stair
    rw [hq, hρ1, Real.sqrt_one, div_one, mul_one, div_one]
  rw [hper, hst, hfl] at el
  rw [hper, hst, hfr, ← hUf] at er
  have h6 : ((3 * (nl - nr) : ℤ) : ℝ) * π = ((1 : ℤ) : ℝ) * π := by
    push_cast at el er ⊢
    linear_combination el - er
  have h7 := mul_right_cancel₀ Real.pi_pos.ne' h6
  have h8 : 3 * (nl - nr) = 1 := by exact_mod_cast h7
  omega

theorem period_ne {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : period k ≠ 0 := by
  have hs : √k * √k = k := Real.mul_self_sqrt hk.le
  have hs0 : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : chi k = (4 - k) / (2 * √k) := by
    unfold chi QuantumZipper.chiC
    field_simp
    nlinarith
  unfold period
  rw [h1]
  have : 0 < (4 - k) / (2 * √k) := div_pos (by linarith) (by positivity)
  positivity

/-- **One integer for the whole arc.** -/
theorem arc_integer (hS : CommonArc) {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) :
    ∃ n : ℤ, ∀ t ∈ Ioo s r, GoodTime e r t → NearValue k e s r E T t n := by
  have hloc : ∀ t0 ∈ Ioo s r, ∃ n : ℤ, ∀ᶠ t in 𝓝 t0, GoodTime e r t →
      ∀ j : ℤ, NearValue k e s r E T t j → j = n := by
    intro t0 ht0
    obtain ⟨F, G, τ, hF, hτ0⟩ := exists_sideChart_at h hE.inj ht0
    obtain ⟨P, θ, hP⟩ := exists_chartCoord h hE hF
    obtain ⟨c, hmatch⟩ := chart_match hk hk4 h hE hF hP
    have hV := chart_force_off hS h hcan hE hF hP
    have hU := chart_tip_off h hE hF hP
    have hfl : ∀ a : ℝ, (∀ x ∈ Ioo (-1 : ℝ) 1, cis (θ x + a) ≠ 1) →
        ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
          ⌊(θ x + a) / (2 * π)⌋ = ⌊(θ y + a) / (2 * π)⌋ := by
      intro a ha x hx y hy
      refine floor_const_of_ne isPreconnected_Ioo (f := fun x => (θ x + a) / (2 * π))
        ((hP.cont.add continuousOn_const).div_const _) (fun x hx j hj => ?_) hx hy
      exact ha x hx ((cis_eq_one_iff_int _).2 ⟨j, hj⟩)
    have hsame : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1, GoodTime e r (τ x) →
        GoodTime e r (τ y) → ∀ i j : ℤ, NearValue k e s r E T (τ x) i →
          NearValue k e s r E T (τ y) j → i = j := by
      intro x hx y hy gx gy i j hi hj
      have h1 := hmatch x hx gx (hV x hx) i hi
      have h2 := hmatch y hy gy (hV y hy) j hj
      have h3 : stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ x)
          = stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ y) := by
        unfold stair
        rw [hfl _ hU x hx y hy, hfl _ hV x hx y hy]
      rw [h3, ← h2] at h1
      exact_mod_cast mul_right_cancel₀ (period_ne hk hk4) h1
    have h0I : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨y, hy, gy⟩ := exists_good_point h hE.inj hF (α := -(1/2)) (β := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    have hyI : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
    have htI : ∀ x ∈ Ioo (-1 : ℝ) 1, τ x ∈ Ioo s r := fun x hx =>
      ⟨hs0.trans (hτmaps hx).1, (hτmaps hx).2.trans hs1⟩
    obtain ⟨n, hn⟩ := exists_nearValue hS hk hk4 h hcan hE (htI y hyI) gy.1
    refine ⟨n, ?_⟩
    -- the chart covers a neighbourhood of `t0`
    have hcov : τ '' Ioo (-(1/2) : ℝ) (1/2) ∈ 𝓝 t0 := by
      have ha : (-(1/2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hb : ((1/2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hm := hF.mono
      simp only [if_true] at hm
      have h1 : τ (-(1/2)) < t0 := hτ0 ▸ hm ha h0I (by norm_num)
      have h2 : t0 < τ (1/2) := hτ0 ▸ hm h0I hb (by norm_num)
      refine mem_of_superset (Ioo_mem_nhds h1 h2) ?_
      refine intermediate_value_Ioo (by norm_num) (hF.cont.mono fun x hx => ?_)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    filter_upwards [hcov] with t ht gt j hj
    obtain ⟨x, hx, rfl⟩ := ht
    have hxI : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hsame x hxI y hyI gt gy j n hj hn
  choose! m hm using hloc
  have hmc : ContinuousOn (fun t => (m t : ℝ)) (Ioo s r) := by
    intro t ht
    refine (tendsto_const_nhds (x := (m t : ℝ))).congr' ?_
    have h1 : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo s r ∧ ∀ᶠ u in 𝓝 t', GoodTime e r u →
        ∀ j : ℤ, NearValue k e s r E T u j → j = m t :=
      (isOpen_Ioo.eventually_mem ht).and (hm t ht).eventually_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with t' h2
    have h3 := (h2.2.and (hm t' h2.1)).and (isOpen_Ioo.eventually_mem h2.1)
    obtain ⟨α, β, hαβ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h3
    have h4 : max s α < min r β :=
      max_lt (lt_min (h2.1.1.trans h2.1.2) (h2.1.1.trans hαβ.2))
        (lt_min (hαβ.1.trans h2.1.2) (hαβ.1.trans hαβ.2))
    obtain ⟨u, hu, gu⟩ := exists_goodTime h hE.inj (le_max_left s α) h4 (min_le_left r β)
    have h5 := hsub ⟨(le_max_right s α).trans_lt hu.1, hu.2.trans_le (min_le_right r β)⟩
    obtain ⟨j, hj⟩ := exists_nearValue hS hk hk4 h hcan hE h5.2 gu.1
    rw [← h5.1.1 gu j hj, ← h5.1.2 gu j hj]
  rcases (Ioo s r).eq_empty_or_nonempty with he | ⟨t1, ht1⟩
  · exact ⟨0, fun t ht => by rw [he] at ht; exact ht.elim⟩
  refine ⟨m t1, fun t ht gt => ?_⟩
  obtain ⟨j, hj⟩ := exists_nearValue hS hk hk4 h hcan hE ht gt.1
  have h1 := (hm t ht).self_of_nhds gt j hj
  have h2 := int_valued_const isPreconnected_Ioo hmc (fun v _ => ⟨m v, rfl⟩) ht ht1
  have h3 : m t = m t1 := by exact_mod_cast h2
  rwa [h1, h3] at hj

end IGBlueprint.PrintedIV.P8d
