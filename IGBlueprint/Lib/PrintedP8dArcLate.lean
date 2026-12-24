import IGBlueprint.Lib.PrintedP8dArcPersist

/-!
The boundary values of the mean of the ray at a late time, in any chart along one side of a simple
arc of it which stays off the trace of that time: those of the mean of the canonical ray of the
arc, plus the multiple of the period found for the arc. The chart may lie in a pocket which the ray
has cut off.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

/-- The restriction of a side chart to a smaller half disk about a real point, rescaled. -/
theorem SideChart.restrict {e : PlaneRay} {s r : ℝ} {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool}
    (hF : SideChart e s r F G τ dir) {x0 ρ : ℝ} (hρ : 0 < ρ) (hxρ : |x0| + ρ ≤ 1) :
    SideChart e s r (fun w => F ((x0 : ℂ) + (ρ : ℂ) * w))
      (fun w => G ((x0 : ℂ) + (ρ : ℂ) * w)) (fun y => τ (x0 + ρ * y)) dir := by
  set A : ℂ → ℂ := fun w => (x0 : ℂ) + (ρ : ℂ) * w with hA
  have hAc : Continuous A := continuous_const.add (continuous_const.mul continuous_id)
  have hAd : DifferentiableOn ℂ A (halfDisk 1) := fun w _ =>
    ((differentiableAt_id.const_mul _).const_add _).differentiableWithinAt
  have hmaps : MapsTo A (halfDisk 1) (halfDisk 1) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw.2
    have hn : ‖(ρ : ℂ) * w‖ < ρ := by
      rw [norm_mul, Complex.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hw1
    refine ⟨?_, ?_⟩
    · have h1 : 0 < w.im := hw.1
      show 0 < (A w).im
      simpa [hA] using mul_pos hρ h1
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
  have hAinj : Function.Injective A := by
    intro a b hab
    simp only [hA, add_right_inj] at hab
    exact mul_left_cancel₀ (by exact_mod_cast hρ.ne') hab
  have hreal : MapsTo (fun y => x0 + ρ * y) (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) := by
    intro y hy
    have h1 : |ρ * y| < ρ := by
      rw [abs_mul, abs_of_pos hρ]; exact mul_lt_of_lt_one_right hρ (abs_lt.2 hy)
    have h2 := abs_lt.1 h1
    have h3 := le_abs_self x0
    have h4 := neg_abs_le x0
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hAw : ∀ y : ℝ, Tendsto A (𝓝[halfDisk 1] (y : ℂ)) (𝓝[halfDisk 1] ((x0 + ρ * y : ℝ) : ℂ)) := by
    intro y
    have hAt : A (y : ℂ) = ((x0 + ρ * y : ℝ) : ℂ) := by
      simp only [hA]; push_cast; ring
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hAt]; exact hAc.continuousAt.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun w hw => hmaps hw
  have haff : ContinuousOn (fun y => x0 + ρ * y) (Ioo (-1 : ℝ) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hlt : ∀ a b : ℝ, a < b → x0 + ρ * a < x0 + ρ * b := fun a b h => by
    linarith [mul_lt_mul_of_pos_left h hρ]
  exact {
    diff := hF.diff.comp hAd hmaps
    inj := fun a ha b hb h => hAinj (hF.inj (hmaps ha) (hmaps hb) h)
    off := fun w hw => hF.off (hmaps hw)
    cont := hF.cont.comp haff hreal
    mono := by
      have hm := hF.mono
      cases dir with
      | true =>
        simp only [if_true] at hm ⊢
        exact fun a ha b hb h => hm (hreal ha) (hreal hb) (hlt a b h)
      | false =>
        simp only [Bool.false_eq_true, if_false] at hm ⊢
        exact fun a ha b hb h => hm (hreal ha) (hreal hb) (hlt a b h)
    inner := by
      obtain ⟨s0, s1, a, b, c, d⟩ := hF.inner
      exact ⟨s0, s1, a, b, c, fun y hy => d (hreal hy)⟩
    lim := fun y hy => (hF.lim _ (hreal hy)).comp (hAw y)
    logd := hF.logd.comp hAd hmaps
    log := fun w hw => hF.log _ (hmaps hw)
    loglim := fun y hy => (hF.loglim _ (hreal hy)).comp (hAw y) }

/-- A connected image off the trace which meets the exterior domain lies in it. -/
theorem image_subset_exterior {e : PlaneRay} {F : ℂ → ℂ} (hF : ContinuousOn F (halfDisk 1))
    {b : ℝ} (hoff : ∀ w ∈ halfDisk 1, F w ∉ e.trace b) {w1 : ℂ} (hw1 : w1 ∈ halfDisk 1)
    (h1 : F w1 ∈ e.exterior b) : ∀ w ∈ halfDisk 1, F w ∈ e.exterior b := by
  have hpre : IsPreconnected (halfDisk 1) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball 0 1)).isPreconnected
  have hS : IsPreconnected ((fun w => pt (F w)) '' halfDisk 1) :=
    hpre.image _ (OnePoint.continuous_coe.comp_continuousOn hF)
  have hsub : (fun w => pt (F w)) '' halfDisk 1 ⊆ (pt '' e.trace b)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hzw⟩
    have : z = F w := OnePoint.coe_injective hzw
    exact hoff w hw (this ▸ hz)
  have h2 := hS.subset_connectedComponentIn (mem_image_of_mem _ hw1) hsub
  have h3 : pt (F w1) ∈ connectedComponentIn (pt '' e.trace b)ᶜ pole := h1
  rw [← connectedComponentIn_eq h3] at h2
  exact fun w hw => h2 (mem_image_of_mem _ hw)

/-- **The mean of the ray at a late time, along one side of a simple arc.** -/
theorem chart_late (hS : CommonArc) {p : Seed} (hp : p.good) (hk4 : p.q < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) :
    ∃ n : ℤ, ∀ (F G : ℂ → ℂ) (τ : ℝ → ℝ) (dir : Bool), SideChart e s r F G τ dir →
      ∀ t : ℝ, r ≤ t → e.hasBanks p t → (∀ w ∈ halfDisk 1, F w ∈ e.outside t) →
      ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => e.mean p t (F w) - (E.mean (Seed.flow p.q 0 0) T (F w - e.η s)
            + p.A * (G w).im + p.b * (G w).re + n * period p.q))
          (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  have hk : 0 < p.q := hp.1
  obtain ⟨n, hn⟩ := chart_zero hS hp hk4 h hcan hE
  obtain ⟨n', hn'⟩ := arc_integer hS hk hk4 h hcan hE
  refine ⟨n, fun F G τ dir hF t hrt hbank hout x0 hx0 => ?_⟩
  have hx01 : |x0| < 1 := abs_lt.2 ⟨hx0.1, hx0.2⟩
  set ρ : ℝ := (1 - |x0|) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hxρ : |x0| + ρ ≤ 1 := by rw [hρ]; linarith
  have h3 := le_abs_self x0
  have h4 := neg_abs_le x0
  -- a good point of the chart beyond the small chart
  obtain ⟨x1, hx1, hgx1, hbeyond⟩ : ∃ x1 ∈ Ioo (-1 : ℝ) 1, GoodTime e r (τ x1) ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, τ (x0 + ρ * y) < τ x1 := by
    have hy : ∀ y ∈ Ioo (-1 : ℝ) 1, x0 - ρ < x0 + ρ * y ∧ x0 + ρ * y < x0 + ρ ∧
        x0 + ρ * y ∈ Ioo (-1 : ℝ) 1 := by
      intro y hy
      have h1 : |ρ * y| < ρ := by
        rw [abs_mul, abs_of_pos hρ0]; exact mul_lt_of_lt_one_right hρ0 (abs_lt.2 hy)
      have h2 := abs_lt.1 h1
      exact ⟨by linarith [h2.1], by linarith [h2.2],
        ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hm := hF.mono
    have hp1 : x0 + ρ < 1 := by linarith
    have hm1 : -1 < x0 - ρ := by linarith
    cases dir with
    | true =>
      simp only [if_true] at hm
      obtain ⟨x1, hx1, gx1⟩ := exists_good_point h hE.inj hF (α := x0 + ρ)
        (β := (x0 + ρ + 1) / 2) (by linarith) (by linarith) (by linarith)
      have hx1I : x1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      exact ⟨x1, hx1I, gx1, fun y hy' =>
        hm (hy y hy').2.2 hx1I ((hy y hy').2.1.trans hx1.1)⟩
    | false =>
      simp only [Bool.false_eq_true, if_false] at hm
      obtain ⟨x1, hx1, gx1⟩ := exists_good_point h hE.inj hF (α := (-1 + (x0 - ρ)) / 2)
        (β := x0 - ρ) (by linarith) (by linarith) (by linarith)
      have hx1I : x1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      exact ⟨x1, hx1I, gx1, fun y hy' =>
        hm hx1I (hy y hy').2.2 (hx1.2.trans (hy y hy').1)⟩
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have ht1 : τ x1 ∈ Ioo s r := ⟨hs0.trans (hτmaps hx1).1, (hτmaps hx1).2.trans hs1⟩
  obtain ⟨a, b, hsa, hat, htb, hbr, hbq, -, δ, hδ, -, hext, -⟩ := hn' _ ht1 hgx1
  have hbt : b < t := hbr.trans_le hrt
  haveI := halfDisk_one_neBot hx1
  have hmeet : ∀ᶠ w in 𝓝[halfDisk 1] (x1 : ℂ), w ∈ halfDisk 1 ∧ F w ∈ e.exterior b := by
    filter_upwards [(hF.lim x1 hx1).eventually (Metric.ball_mem_nhds _ hδ),
      self_mem_nhdsWithin] with w hw hwH
    refine ⟨hwH, (hext _ hw fun ⟨u, hu, he⟩ => hF.off hwH ⟨u, ?_, he⟩).1⟩
    exact ⟨hsa.le.trans hu.1, hu.2.trans hbr.le⟩
  obtain ⟨w1, hw1, hw1e⟩ := hmeet.exists
  have hoff : ∀ w ∈ halfDisk 1, F w ∉ e.trace b := by
    intro w hw hc
    exact hout w hw (insert_subset_insert (image_mono (Iic_subset_Iic.2 hbt.le)) hc)
  have hFb : ∀ w ∈ halfDisk 1, F w ∈ e.exterior b :=
    image_subset_exterior hF.diff.continuousOn hoff hw1 hw1e
  -- the small chart about `x0`
  have hsm := hF.restrict (x0 := x0) hρ0 hxρ
  set A : ℂ → ℂ := fun w => (x0 : ℂ) + (ρ : ℂ) * w with hA
  have hmaps : MapsTo A (halfDisk 1) (halfDisk 1) := by
    intro w hw
    have hw1' : ‖w‖ < 1 := by simpa using hw.2
    have hnm : ‖(ρ : ℂ) * w‖ < ρ := by
      rw [norm_mul, Complex.norm_of_nonneg hρ0.le]
      exact mul_lt_of_lt_one_right hρ0 hw1'
    refine ⟨?_, ?_⟩
    · have h1 : 0 < w.im := hw.1
      show 0 < (A w).im
      simpa [hA] using mul_pos hρ0 h1
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
  have hτb : ∀ y ∈ Ioo (-1 : ℝ) 1, τ (x0 + ρ * y) < b := fun y hy =>
    (hbeyond y hy).trans htb
  have hFAb : ∀ w ∈ halfDisk 1, F (A w) ∈ e.exterior b := fun w hw => hFb _ (hmaps hw)
  have h0 : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have Z := (hn _ _ _ _ hsm b hbq hτb hbr hFAb).2 0 h0
  have P := pocket_persist p hp hk4 h hcan hbt hbank (f := fun w => F (A w)) (z0 := 0)
    hsm.diff hsm.inj (fun w hw => by rw [sub_zero]; exact hFAb w hw)
    (fun w hw => by rw [sub_zero]; exact hout _ (hmaps hw))
    (fun y hy => by
      refine ⟨e.η (τ (x0 + ρ * y)),
        mem_insert_of_mem _ ⟨_, (hτb y hy).le, rfl⟩, ?_⟩
      simp only [sub_zero]; exact hsm.lim y hy)
    (fun u hu hu' y hy => by
      simp only [sub_zero] at hu' ⊢
      exact persist_exterior hp h hcan hE.inj hsm hbq hτb hu.1 hu' y hy) 0 h0
  simp only [sub_zero] at P
  have S := P.add Z
  rw [add_zero] at S
  have hB : Tendsto (fun w : ℂ => (w - x0) / ρ) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[halfDisk 1] ((0:ℝ) : ℂ)) := by
    have hBc : Continuous (fun w : ℂ => (w - x0) / ρ) :=
      (continuous_id.sub continuous_const).div_const _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hBc.tendsto (x0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
      simpa using h1
    · have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), dist w (x0 : ℂ) < ρ :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ0)
      filter_upwards [hev, self_mem_nhdsWithin] with w hw hwH
      refine ⟨?_, ?_⟩
      · show 0 < ((w - x0) / ρ).im
        rw [Complex.div_ofReal_im]
        have h1 : 0 < w.im := hwH.1
        simp only [sub_im, ofReal_im, sub_zero]
        exact div_pos h1 hρ0
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hρ0.le, div_lt_one hρ0,
          ← dist_eq_norm]
        exact hw
  refine (S.comp hB).congr fun w => ?_
  have h1 : (x0 : ℂ) + (ρ : ℂ) * ((w - x0) / ρ) = w := by
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    field_simp; ring
  simp only [Function.comp_apply, hA, h1]
  ring

end IGBlueprint.PrintedIV.P8d
