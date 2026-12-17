import IGBlueprint.Lib.N1_1Phys
import IGBlueprint.Lib.N1_1Escape

/-! If infinite clock time elapses by finite physical time, the gap vanishes
at the limiting inverse time. A nonnegative log drift excludes this event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1

variable {E E' : Set Curve} {x : ℝ} {c : Curve}

theorem gap_lim_of_explosion (hC : ClockOK E x c) {T : ℝ} (ht : sT E x c T = ⊤) :
    Tendsto (fun s : ℝ≥0 => gapR E x c (sInvT E x c s)) atTop (𝓝[>] 0) := by
  let u : ℝ≥0 → ℝ := fun s => sInvT E x c s
  have mono : Monotone u := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    by_contra! he
    have hle := sT_mono E x c he.le
    change sT E x c (sInvT E x c j) ≤ sT E x c (sInvT E x c i) at hle
    rw [sT_sInvT hC, sT_sInvT hC] at hle
    exact h.not_ge (ENNReal.coe_le_coe.mp hle)
  have hb : BddAbove (range u) := by
    refine ⟨T,?_⟩
    rintro _ ⟨s,rfl⟩
    by_contra! h
    have hle : sT E x c T ≤ sT E x c (sInvT E x c s) := sT_mono E x c h.le
    rw [ht,sT_sInvT hC] at hle
    exact ENNReal.coe_ne_top (top_unique hle)
  let L := ⨆ s, u s
  have hlim : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup mono hb
  have hg : Tendsto (fun s => gapR E x c (u s)) atTop (𝓝 (gapR E x c L)) :=
    ((continuous_gapR E x c).tendsto L).comp hlim
  have hpos (s : ℝ≥0) : 0 < gapR E x c (u s) := (hC.2 s ENNReal.coe_ne_top).2
  have hzero : gapR E x c L = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto hg (Eventually.of_forall fun s => (hpos s).le))
    by_contra! h
    obtain ⟨δ,hδ,hnh⟩ := exists_pos_nhd h
    obtain ⟨s,hs⟩ := (hlim.eventually (lt_mem_nhds (sub_lt_self L hδ))).exists
    have hle (r) : u r ≤ L := le_ciSup hb r
    have hfin : sT E x c L ≠ ⊤ := by
      rw [sT_eq_add_integral (sInvT_nonneg E x c s) (hle s)
        (fun t ht' => hnh t ⟨le_trans hs.le ht'.1,ht'.2.trans (le_add_of_nonneg_right hδ.le)⟩),
        sT_sInvT hC]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.ofReal_ne_top⟩
    let r := (sT E x c L).toNNReal + 1
    have hr : sT E x c (sInvT E x c r) ≤ sT E x c L := sT_mono E x c (hle r)
    rw [sT_sInvT hC] at hr
    have hr' : r ≤ (sT E x c L).toNNReal := ENNReal.coe_le_coe.mp (by
      rw [ENNReal.coe_toNNReal hfin]; exact hr)
    exact (lt_add_one _).not_ge hr'
  rw [hzero] at hg
  exact tendsto_nhdsWithin_iff.mpr ⟨hg,Eventually.of_forall hpos⟩

theorem log_lim_of_explosion (hx : 0 < x) (hc : c ∈ E') (hC : ClockOK E x c)
    {T : ℝ} (ht : sT E x c T = ⊤) :
    Tendsto (fun s => procY E E' x s c) atTop atBot := by
  simp only [procY, indicator_of_mem hc, logGap]
  apply Real.tendsto_log_nhdsGT_zero.comp
  obtain ⟨h,hp⟩ := tendsto_nhdsWithin_iff.mp (gap_lim_of_explosion hC ht)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [abs_zero,zero_div] using h.abs.div_const x
  · filter_upwards [hp] with s hs
    exact div_pos (abs_pos.mpr (ne_of_gt (show 0 < _ from hs))) hx

theorem nonexplosion {μ : Measure Curve} [IsProbabilityMeasure μ]
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)} {m : ℝ}
    (hx : 0 < x) (hE : ∀ᵐ c ∂μ, c ∈ E') (hC : ∀ c ∈ E', ClockOK E x c)
    (hc : ∀ c, Continuous fun s => procY E E' x s c) (h0 : ∀ c, procY E E' x 0 c = 0)
    (hm : 0 ≤ m) (hM : Martingale (fun s c => procY E E' x s c - m * s) 𝓕 μ) :
    ∀ᵐ c ∂μ, ∀ T, sT E x c T ≠ ⊤ := by
  have hne := no_escape hM (fun c => (hc c).sub (continuous_const.mul NNReal.continuous_coe))
    (fun c => by simp [h0])
  filter_upwards [hne,hE] with c h he T ht
  apply h
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [(log_lim_of_explosion hx he (hC c he) ht).eventually (eventually_le_atBot b)]
    with s hs
  exact le_trans (sub_le_self _ (mul_nonneg hm s.2)) hs

/-- The mean and variance of the law at time one determine both coefficients. -/
theorem unit_moments {μ : Measure Curve} [IsProbabilityMeasure μ]
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)} {m σ : ℝ}
    {Y : ℝ≥0 → Curve → ℝ} (hy : Measurable (Y 1)) (h0 : ∀ c, Y 0 c = 0)
    (hM : Martingale (fun s c => Y s c - m * s) 𝓕 μ)
    (hQ : Martingale (fun s c => (Y s c - m * s)^2 - σ^2 * s) 𝓕 μ) :
    m = (∫ y, y ∂μ.map (Y 1)) ∧ σ^2 = ∫ y, (y - m)^2 ∂μ.map (Y 1) := by
  have aux {Z : ℝ≥0 → Curve → ℝ} (hZ : Martingale Z 𝓕 μ) (hz : ∀ c, Z 0 c = 0)
      {f : ℝ → ℝ} (hf : Measurable f) {b : ℝ}
      (he : ∀ c, f (Y 1 c) = Z 1 c + b) : b = ∫ y, f y ∂μ.map (Y 1) := by
    rw [integral_map hy.aemeasurable hf.aestronglyMeasurable,
      show (fun c => f (Y 1 c)) = fun c => Z 1 c + b from funext he,
      integral_add (hZ.integrable 1) (integrable_const _),integral_martingale_zero hZ hz]
    simp
  exact ⟨aux hM (fun c => by simp [h0]) measurable_id (fun c => by simp),
    aux hQ (fun c => by simp [h0]) (f := fun y => (y - m)^2) (by fun_prop)
      (fun c => by simp)⟩

end IGBlueprint.Lib.N1_1
