import IGBlueprint.Lib.N72_3FinNulGap

/-!
# Node 72.3, `NullStep`: a gap which opens on one side has a partner on the other side

If the end values of the gaps which follow the flow on `(s, τ]` form a closed set, and one of them is inside the circle at the time `s`, then for each gap
which opens from zero there is a gap which opens from zero on the other side at the same time: `pair_of`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε s τ : ℝ} {w g g' : ℝ → ℝ}

/-- **The tamed paths do not merge.** -/
theorem Ys_strict (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) {x y : ℝ} (hxy : x < y) {t : ℝ} (ht : 0 ≤ t) : Ys ε x w t < Ys ε y w t := by
  have hb := adm1 hε hεπ
  obtain ⟨⟨K, hK⟩, -⟩ := hb
  have hgc : Continuous (gDrift 1 0 ε) := continuous_gDrift zero_le_one hε hεπ
  have hc : ∀ z, ContinuousOn (fun r => gDrift 1 0 ε (Ys ε z w r)) (Icc 0 t) := fun z =>
    hgc.comp_continuousOn ((Ys_cont hε hεπ z hw).mono fun r hr => hr.1)
  have hcd := (hc y).sub (hc x)
  have hd : ∀ r ∈ Icc 0 t, Ys ε y w r - Ys ε x w r = (y - x) + ∫ v in (0 : ℝ)..r, (gDrift 1 0 ε (Ys ε y w v) - gDrift 1 0 ε (Ys ε x w v)) := fun r hr => by
    have hs : ∀ z, IntervalIntegrable (fun v => gDrift 1 0 ε (Ys ε z w v)) volume 0 r := fun z =>
      ((hc z).mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
    have e : ∀ z, Ys ε z w r = z + w r + ∫ v in (0 : ℝ)..r, gDrift 1 0 ε (Ys ε z w v) := fun z => pathSol_eq (adm1 hε hεπ) hw hr.1
    rw [e x, e y, intervalIntegral.integral_sub (hs y) (hs x)]; ring
  have hder : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun r => Real.exp (K * r) * (Ys ε y w r - Ys ε x w r))
      (Real.exp (K * r) * K * (Ys ε y w r - Ys ε x w r) + Real.exp (K * r) * (gDrift 1 0 ε (Ys ε y w r) - gDrift 1 0 ε (Ys ε x w r))) (Icc 0 t) r := fun r hr => by
    have h1 : HasDerivWithinAt (fun r => Ys ε y w r - Ys ε x w r) (gDrift 1 0 ε (Ys ε y w r) - gDrift 1 0 ε (Ys ε x w r)) (Icc 0 t) r :=
      ((SW.hasDerivWithinAt_integral_Icc hcd hr).const_add (y - x)).congr_of_mem hd hr
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (K * r)) (Real.exp (K * r) * K) r := by
      simpa using ((hasDerivAt_id r).const_mul (K : ℝ)).exp
    exact h2.hasDerivWithinAt.mul h1
  have hmono : MonotoneOn (fun r => Real.exp (K * r) * (Ys ε y w r - Ys ε x w r)) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (fun r hr => (hder r hr).continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).mono interior_subset) fun r hr => ?_
    have hr' : 0 ≤ r := (interior_subset hr).1
    have h1 := hK.dist_le_mul (Ys ε y w r) (Ys ε x w r)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Ys_mono hε hεπ hw hxy.le hr'))] at h1
    have h2 := (abs_le.1 h1).1
    rw [mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have h1 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only at h1
  rw [hd 0 ⟨le_rfl, ht⟩, intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, one_mul] at h1
  have h2 : 0 < Real.exp (K * t) * (Ys ε y w t - Ys ε x w t) := (sub_pos.2 hxy).trans_le h1
  exact sub_pos.1 ((mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h2)

/-- A margin to the ends. -/
theorem margin {a : ℝ} (hc : ContinuousOn g (Icc a τ)) (hin : ∀ r ∈ Icc a τ, g r ∈ Ioo 0 (2 * π)) :
    ∃ e, 0 < e ∧ ∀ u ∈ Icc a τ, g u ∈ Icc e (2 * π - e) := by
  obtain ⟨k, hk⟩ := low_nat (isCompact_Icc (a := a) (b := τ)) (f := fun u => min (g u) (2 * π - g u)) (ContinuousOn.inf hc (continuousOn_const.sub hc))
    fun u hu => lt_min (hin u hu).1 (by linarith [(hin u hu).2])
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun u hu => ?_⟩
  have := le_min_iff.1 (hk k le_rfl u hu)
  exact ⟨this.1, by linarith [this.2]⟩

/-- The equation from the start, if the gap is inside at the start. -/
theorem Gu.left (hw : Continuous w) (hg : Gu w s τ g) (h0 : g s ∈ Ioo 0 (2 * π)) :
    ∀ t ∈ Icc s τ, g t = g s + (w t - w s) + ∫ r in s..t, Real.cot (g r / 2) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h; simp
  have hin : ∀ r ∈ Icc s τ, g r ∈ Ioo 0 (2 * π) := fun r hr => by
    rcases hr.1.eq_or_lt with h' | h'
    · rw [← h']; exact h0
    · exact hg.2.1 r ⟨h', hr.2⟩
  have hsub : Icc s t ⊆ Icc s τ := Icc_subset_Icc_right ht.2
  have hcc := (cot_cont' hg.1 hin).mono hsub
  have hI : ∀ a ∈ Icc s t, ∫ r in a..t, Real.cot (g r / 2) = (∫ r in s..t, Real.cot (g r / 2)) - ∫ r in s..a, Real.cot (g r / 2) := fun a ha => by
    rw [eq_sub_iff_add_eq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcc.mono (by rw [uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)).intervalIntegrable)
      ((hcc.mono (by rw [uIcc_of_le ha.2]; exact Icc_subset_Icc_left ha.1)).intervalIntegrable)
  have hF : ContinuousOn (fun a => g a + (w t - w a) + ∫ r in a..t, Real.cot (g r / 2)) (Icc s t) := by
    refine ((hg.1.mono hsub).add (continuous_const.sub hw).continuousOn).add ?_
    refine ContinuousOn.congr (f := fun a => (∫ r in s..t, Real.cot (g r / 2)) - ∫ r in s..a, Real.cot (g r / 2)) ?_ hI
    refine continuousOn_const.sub ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s) (b := t) (f := fun r => Real.cot (g r / 2))
      (by rw [uIcc_of_le ht.1]; exact hcc.integrableOn_Icc)
    rwa [uIcc_of_le ht.1] at this
  have h1 : Tendsto (fun a => g a + (w t - w a) + ∫ r in a..t, Real.cot (g r / 2)) (𝓝[Ioo s t] s) (𝓝 (g s + (w t - w s) + ∫ r in s..t, Real.cot (g r / 2))) :=
    ((hF s ⟨le_rfl, ht.1⟩).mono Ioo_subset_Icc_self).tendsto
  have : (𝓝[Ioo s t] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT h]; infer_instance
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  exact eventually_mem_nhdsWithin.mono fun a ha => hg.2.2 a ⟨ha.1, ha.2.trans_le ht.2⟩ t ⟨ha.2.le, ht.2⟩

/-- **A tamed path which keeps away from the ends is a gap which follows the flow.** -/
theorem gu_of_ys (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (x : ℝ) (hE : ∀ t ∈ Icc 0 (τ - s), Ys ε x (fun u => w (s + u) - w s) t ∈ Icc ε (2 * π - ε)) :
    Gu w s τ fun u => Ys ε x (fun u => w (s + u) - w s) (u - s) := by
  have hwc : Continuous fun u => w (s + u) - w s := by fun_prop
  have hY := Ys_cont hε hεπ x hwc
  set Y := Ys ε x fun u => w (s + u) - w s with hYd
  have hin : ∀ u ∈ Icc s τ, u - s ∈ Icc 0 (τ - s) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨hY.comp (continuous_id.sub continuous_const).continuousOn fun u hu => (hin u hu).1, fun u hu => ?_, fun a ha t ht => ?_⟩
  · have := hE _ (hin u ⟨hu.1.le, hu.2⟩)
    exact ⟨hε.trans_le this.1, by linarith [this.2]⟩
  · have e : ∀ v, 0 ≤ v → Y v = x + (w (s + v) - w s) + ∫ r in (0 : ℝ)..v, gDrift 1 0 ε (Y r) := fun v hv => pathSol_eq (adm1 hε hεπ) hwc hv
    have hc : ContinuousOn (fun r => gDrift 1 0 ε (Y r)) (Ici 0) := (continuous_gDrift zero_le_one hε hεπ).comp_continuousOn hY
    have ha0 : 0 ≤ a - s := by linarith [ha.1]
    have ht0 : a - s ≤ t - s := by linarith [ht.1]
    have hi : ∀ v, 0 ≤ v → IntervalIntegrable (fun r => gDrift 1 0 ε (Y r)) volume 0 v := fun v hv =>
      (hc.mono (by rw [uIcc_of_le hv]; exact fun r hr => hr.1)).intervalIntegrable
    have h1 : ∫ r in a..t, Real.cot (Y (r - s) / 2) = ∫ r in (a - s)..(t - s), gDrift 1 0 ε (Y r) := by
      rw [← intervalIntegral.integral_comp_sub_right (fun r => gDrift 1 0 ε (Y r)) s]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le ht.1] at hr
      rw [gDrift_of_mem (hE _ (hin r ⟨ha.1.le.trans hr.1, hr.2.trans ht.2⟩)), one_mul, sub_zero]
    simp only
    rw [h1, ← intervalIntegral.integral_interval_sub_left (hi _ (ha0.trans ht0)) (hi _ ha0), e _ ha0, e _ (ha0.trans ht0),
      add_sub_cancel, add_sub_cancel]
    ring

theorem Ys_zero (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (x : ℝ) (h0 : w 0 = 0) : Ys ε x w 0 = x := by
  have := pathSol_eq (x := x) (adm1 hε hεπ) hw le_rfl
  simpa [Ys, h0] using this

/-- **A gap from the opposite point**, for a short time. -/
theorem open1 (hw : Continuous w) (s : ℝ) : ∃ δ > 0, ∀ τ ∈ Ioo s (s + δ), ∃ g, Gu w s τ g ∧ g s = π := by
  have hpi := Real.pi_gt_three
  have hwc : Continuous fun u => w (s + u) - w s := by fun_prop
  have h0 := Ys_zero (ε := 1) one_pos (by linarith) hwc π (by simp)
  have h1 := (Ys_cont (ε := 1) one_pos (by linarith) π hwc) 0 (mem_Ici.2 le_rfl)
  have h2 : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), Ys 1 π (fun u => w (s + u) - w s) t ∈ Icc 1 (2 * π - 1) :=
    h1.tendsto.eventually_mem (by rw [h0]; exact Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨δ, hδ, fun τ hτ => ⟨_, gu_of_ys one_pos (by linarith) hw π fun t ht => h3 ⟨?_, ht.1⟩, by simp only [sub_self]; exact h0⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; linarith [ht.2, hτ.2]

/-- **A gap from a larger start.** -/
theorem open2 (hw : Continuous w) (hsτ : s < τ) (hg : Gu w s τ g) (h0 : g s ∈ Ioo 0 (2 * π)) : ∃ g', Gu w s τ g' ∧ g τ < g' τ := by
  have hwc : Continuous fun u => w (s + u) - w s := by fun_prop
  have hin : ∀ r ∈ Icc s τ, g r ∈ Ioo 0 (2 * π) := fun r hr => by
    rcases hr.1.eq_or_lt with h' | h'
    · rw [← h']; exact h0
    · exact hg.2.1 r ⟨h', hr.2⟩
  obtain ⟨e, he, hE⟩ := margin hg.1 hin
  have heπ : e ≤ π := by have := hE s ⟨le_rfl, hsτ.le⟩; linarith [this.1, this.2]
  have hε : 0 < e / 2 := by positivity
  have hεπ : e / 2 < π := by linarith [Real.pi_pos]
  have h1 := eq_ys hε hεπ hsτ.le hg.1 (fun u hu => ⟨by linarith [(hE u hu).1], by linarith [(hE u hu).2]⟩) (hg.left hw h0) hwc fun u _ => rfl
  refine ⟨_, gu_of_ys hε hεπ hw (g s + e / 2) fun t ht => ?_, ?_⟩
  · have h2 := Ys_contr hε hεπ hwc (g s + e / 2) (g s) ht.1
    have h3 := Ys_mono hε hεπ hwc (show g s ≤ g s + e / 2 by linarith) ht.1
    rw [← h1 t ht] at h2 h3
    rw [abs_of_nonneg (sub_nonneg.2 h3), add_sub_cancel_left, abs_of_pos hε] at h2
    have h4 := hE (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · have h2 := Ys_strict hε hεπ hwc (show g s < g s + e / 2 by linarith) (t := τ - s) (by linarith)
    rwa [← h1 _ ⟨by linarith, le_rfl⟩, add_sub_cancel] at h2

/-- **Order of the gaps.** -/
theorem gu_lt (hw : Continuous w) (hg : Gu w s τ g) (hg' : Gu w s τ g') (h0 : g s < g' s) : ∀ u ∈ Icc s τ, g u < g' u := by
  intro u hu
  by_contra hle
  rw [not_lt] at hle
  have hsub : Icc s u ⊆ Icc s τ := Icc_subset_Icc_right hu.2
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hu.1 ((hg.1.sub hg'.1).mono hsub)
    (show (0 : ℝ) ∈ _ from ⟨by show g s - g' s ≤ 0; linarith, by show 0 ≤ g u - g' u; linarith⟩)
  have hv0 : g v = g' v := sub_eq_zero.1 hv0
  have hsv : s < v := lt_of_le_of_ne hv.1 fun h => by rw [← h] at hv0; linarith
  have hvτ : v ≤ τ := hv.2.trans hu.2
  have key : ∀ a ∈ Ioo s v, g a = g' a := fun a ha => by
    have hsa : Icc a v ⊆ Icc s τ := Icc_subset_Icc ha.1.le hvτ
    have hr : ∀ r ∈ Icc a v, r ∈ Ioc s τ := fun r hr => ⟨ha.1.trans_le hr.1, hr.2.trans hvτ⟩
    obtain ⟨e, he, hE⟩ := margin (hg.1.mono hsa) fun r h => hg.2.1 r (hr r h)
    obtain ⟨e', he', hE'⟩ := margin (hg'.1.mono hsa) fun r h => hg'.2.1 r (hr r h)
    set ε := min e e' / 2
    have hε : 0 < ε := half_pos (lt_min he he')
    have h1 : ε < e := (half_lt_self (lt_min he he')).trans_le (min_le_left _ _)
    have h2 : ε < e' := (half_lt_self (lt_min he he')).trans_le (min_le_right _ _)
    have hεπ : ε < π := by have := hE a ⟨le_rfl, ha.2.le⟩; linarith [this.1, this.2]
    have hwc : Continuous fun u => w (a + u) - w a := by fun_prop
    have haτ : a ∈ Ioo s τ := ⟨ha.1, ha.2.trans_le hvτ⟩
    have t0 : v - a ∈ Icc 0 (v - a) := ⟨by linarith [ha.2], le_rfl⟩
    have h3 := eq_ys hε hεπ ha.2.le (hg.1.mono hsa) (fun u hu => ⟨by linarith [(hE u hu).1], by linarith [(hE u hu).2]⟩)
      (fun t ht => hg.2.2 a haτ t ⟨ht.1, ht.2.trans hvτ⟩) hwc (fun u _ => rfl) _ t0
    have h4 := eq_ys hε hεπ ha.2.le (hg'.1.mono hsa) (fun u hu => ⟨by linarith [(hE' u hu).1], by linarith [(hE' u hu).2]⟩)
      (fun t ht => hg'.2.2 a haτ t ⟨ht.1, ht.2.trans hvτ⟩) hwc (fun u _ => rfl) _ t0
    rw [add_sub_cancel, hv0] at h3
    rw [add_sub_cancel, h3] at h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Ys_strict hε hεπ hwc h t0.1).ne h4
    · exact (Ys_strict hε hεπ hwc h t0.1).ne' h4
  have hsi : s ∈ Icc s τ := ⟨le_rfl, hsv.le.trans hvτ⟩
  have hsb : Ioo s v ⊆ Icc s τ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hvτ)
  have : (𝓝[Ioo s v] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hsv]; infer_instance
  have h5 := tendsto_nhds_unique (((hg.1 s hsi).mono hsb).tendsto.congr' (eventually_mem_nhdsWithin.mono key)) ((hg'.1 s hsi).mono hsb).tendsto
  exact h0.ne h5

/-- The end values of the gaps which follow the flow on `(s, τ]`. -/
def En (w : ℝ → ℝ) (s τ : ℝ) : Set ℝ := {y | ∃ g, Gu w s τ g ∧ g τ = y}

/-- **The partner on the other side.** -/
theorem pair_of (hw : Continuous w) (hsτ : s < τ) (hS : IsClosed (En w s τ)) (h0 : ∃ g, Gu w s τ g ∧ g s = π) (hg : Gz w s τ g) :
    ∃ h, Gz (fun r => -w r) s τ h ∧ ∀ u ∈ Ioc s τ, g u + h u < 2 * π := by
  have hpi := Real.pi_pos
  obtain ⟨g0, hg0, hg0s⟩ := h0
  have hτ : τ ∈ Icc s τ := ⟨hsτ.le, le_rfl⟩
  have hbd : BddAbove (En w s τ) := ⟨2 * π, by rintro _ ⟨g, hg, rfl⟩; exact (hg.2.1 τ ⟨hsτ, le_rfl⟩).2.le⟩
  obtain ⟨k, hk, hkτ⟩ := hS.csSup_mem ⟨g0 τ, g0, hg0, rfl⟩ hbd
  have hmax : ∀ g, Gu w s τ g → g τ ≤ k τ := fun g hg => hkτ ▸ le_csSup hbd ⟨g, hg, rfl⟩
  have hks : k s ∈ Icc 0 (2 * π) := by
    have : (𝓝[Ioo s τ] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hsτ]; infer_instance
    refine isClosed_Icc.mem_of_tendsto (((hk.1 s ⟨le_rfl, hsτ.le⟩).mono Ioo_subset_Icc_self).tendsto) (eventually_mem_nhdsWithin.mono fun u hu => ?_)
    exact Ioo_subset_Icc_self (hk.2.1 u ⟨hu.1, hu.2.le⟩)
  have hk2 : k s = 2 * π := by
    by_contra hne
    rcases hks.1.eq_or_lt with h | h
    · exact absurd (hmax g0 hg0) (not_le.2 (gu_lt hw hk hg0 (by rw [← h, hg0s]; exact hpi) τ hτ))
    · obtain ⟨g', h1, h2⟩ := open2 hw hsτ hk ⟨h, lt_of_le_of_ne hks.2 hne⟩
      exact absurd (hmax g' h1) (not_le.2 h2)
  refine ⟨_, ⟨hk.co, by simp only [hk2, sub_self]⟩, fun u hu => ?_⟩
  have := gu_lt hw hg.1 hk (by rw [hg.2, hk2]; positivity) u ⟨hu.1.le, hu.2⟩
  linarith

theorem en_co (w : ℝ → ℝ) (s τ : ℝ) : En (fun r => -w r) s τ = (fun y => 2 * π - y) ⁻¹' En w s τ := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, by simpa only [neg_neg] using hg.co, rfl⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨_, hg.co, by simp only [he]; ring⟩

end IGBlueprint.Lib.N72_3Fin
