import IGBlueprint.Lib.N1_1Proc

/-!
# Node 1.1, item 4a: the good s-clock from the reach of every level (IG.tex 302-311)

`ClockOK` asks for a continuous s-clock that reaches every finite level at a positive gap. This
file reduces it to one statement, `Reach`: every finite level of the s-clock is reached before the
first zero of the gap. This is the printed "finite clock death is impossible".

* `gapR_zero`: the gap starts at `x`.
* `sT_eq_ofReal`: before the first zero of the gap the s-clock is a finite integral.
* `continuous_sT`: with `Reach`, the s-clock is continuous in capacity time (it is `⊤` from the
  first zero on, and tends to `⊤` there).
* **`clockOK_of_reach`**: `Reach` gives `ClockOK` for a good curve.
* **`exists_clockSet`**: `Reach` almost surely gives the conull measurable good set of
  `levy_logGap`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-- **Every finite level of the s-clock is reached before the first zero of the gap.** -/
def Reach (E : Set Curve) (x : ℝ) (c : Curve) : Prop :=
  ∀ σ : ℝ≥0∞, σ ≠ ⊤ → ∃ T : ℝ, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, gapR E x c t ≠ 0) ∧ σ ≤ sT E x c T

section Reach

variable {E : Set Curve} {x : ℝ} {c : Curve}

theorem gapR_zero (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) : gapR E x c 0 = x := by
  have hW0 : WE E c 0 = 0 := WE_zero hc hg.2.1 hg.2.2
  have hV0 : VE E x c 0 = x := by
    unfold VE
    have h := MartChar.RealFlow.rightImg_zero (continuous_WE_real E c)
      (show WE E c (0 : ℝ).toNNReal = 0 by rw [Real.toNNReal_zero]; exact hW0) hx.le
    simpa using h
  unfold gapR
  rw [Real.toNNReal_zero, hW0, hV0, sub_zero]

theorem sT_nonpos {T : ℝ} (hT : T ≤ 0) : sT E x c T = 0 := by
  unfold sT
  rw [Ico_eq_empty (not_lt.2 hT), Measure.restrict_empty, lintegral_zero_measure]

/-- Before a zero of the gap, the s-clock is the integral of `1 / X²`. -/
theorem sT_eq_ofReal {b : ℝ} (hnz : ∀ t ∈ Icc 0 b, gapR E x c t ≠ 0) {T : ℝ} (hT0 : 0 ≤ T)
    (hTb : T ≤ b) :
    sT E x c T = ENNReal.ofReal (∫ t in (0 : ℝ)..T, (gapR E x c t ^ 2)⁻¹) := by
  have hg : ContinuousOn (fun t => (gapR E x c t ^ 2)⁻¹) (Icc 0 T) :=
    ((continuous_gapR E x c).pow 2).continuousOn.inv₀ fun t ht =>
      pow_ne_zero 2 (hnz t ⟨ht.1, ht.2.trans hTb⟩)
  have hint : IntegrableOn (fun t => (gapR E x c t ^ 2)⁻¹) (Ico 0 T) :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  unfold sT
  rw [intervalIntegral.integral_of_le hT0, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t => inv_nonneg.2 (sq_nonneg _))]
  refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  have hpos : 0 < gapR E x c t ^ 2 :=
    pow_pos_of_ne_zero (hnz t ⟨ht.1, ht.2.le.trans hTb⟩) |>.trans_le' le_rfl
  unfold sDen
  rw [ENNReal.ofReal_inv_of_pos hpos]
where
  pow_pos_of_ne_zero {a : ℝ} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- **With `Reach`, the s-clock is continuous in capacity time.** -/
theorem continuous_sT (h0 : gapR E x c 0 ≠ 0) (hR : Reach E x c) : Continuous (sT E x c) := by
  refine continuous_iff_continuousAt.2 fun T₀ => ?_
  by_cases hA : ∀ t ∈ Icc 0 T₀, gapR E x c t ≠ 0
  · -- a neighbourhood free of zeros
    set Zs : Set ℝ := Ici 0 ∩ {t | gapR E x c t = 0} with hZs
    have hZc : IsClosed Zs := isClosed_Ici.inter (isClosed_eq (continuous_gapR E x c)
      continuous_const)
    obtain ⟨b, hTb, hb⟩ : ∃ b, T₀ < b ∧ ∀ t ∈ Icc 0 b, gapR E x c t ≠ 0 := by
      by_cases hne : Zs.Nonempty
      · have hbdd : BddBelow Zs := ⟨0, fun t ht => ht.1⟩
        have hm := hZc.csInf_mem hne hbdd
        have hmT : T₀ < sInf Zs := by
          by_contra hle
          push Not at hle
          exact hA _ ⟨hm.1, hle⟩ hm.2
        refine ⟨(T₀ + sInf Zs) / 2, by linarith, fun t ht h => ?_⟩
        have : sInf Zs ≤ t := csInf_le hbdd ⟨ht.1, h⟩
        linarith [ht.2]
      · refine ⟨T₀ + 1, by linarith, fun t ht h => hne ⟨t, ht.1, h⟩⟩
    set g : ℝ → ℝ := fun t => (gapR E x c t ^ 2)⁻¹ with hgdef
    set B : ℝ := max b 0 with hB
    have hgc : ContinuousOn g (Icc 0 B) := by
      refine ((continuous_gapR E x c).pow 2).continuousOn.inv₀ fun t ht => pow_ne_zero 2 ?_
      rcases le_total b 0 with hb0 | hb0
      · have : t = 0 := le_antisymm (by rw [hB, max_eq_right hb0] at ht; exact ht.2) ht.1
        rw [this]; exact h0
      · rw [hB, max_eq_left hb0] at ht; exact hb t ht
    have hgi : IntervalIntegrable g volume 0 B :=
      (hgc.mono (by rw [uIcc_of_le (le_max_right b 0)])).intervalIntegrable
    have hF : ContinuousOn (fun S => ∫ t in (0 : ℝ)..S, g t) (uIcc 0 B) :=
      intervalIntegral.continuousOn_primitive_interval' hgi left_mem_uIcc
    have heq : EqOn (sT E x c) (fun T => ENNReal.ofReal (∫ t in (0 : ℝ)..(max T 0), g t)) (Iic b) := by
      intro T hT
      rcases le_total T 0 with hT0 | hT0
      · simp only [max_eq_right hT0, intervalIntegral.integral_same, ENNReal.ofReal_zero]
        exact sT_nonpos hT0
      · simp only [max_eq_left hT0]
        exact sT_eq_ofReal hb hT0 hT
    have hcont : ContinuousOn (fun T => ENNReal.ofReal (∫ t in (0 : ℝ)..(max T 0), g t)) (Iic b) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn (hF.comp
        (continuous_id.max continuous_const).continuousOn fun T hT => ?_)
      rw [uIcc_of_le (le_max_right b 0)]
      exact ⟨le_max_right _ _, max_le_max hT le_rfl⟩
    exact ((hcont.congr heq).continuousAt (Iic_mem_nhds hTb))
  · -- past a zero the clock is `⊤`, reached from below
    push Not at hA
    obtain ⟨t₀, ht₀, hz⟩ := hA
    have hbefore : ∀ σ : ℝ≥0∞, σ ≠ ⊤ → ∃ T₁, T₁ < T₀ ∧ σ ≤ sT E x c T₁ := fun σ hσ => by
      obtain ⟨T₁, hT₁0, hT₁, hσT⟩ := hR σ hσ
      refine ⟨T₁, ?_, hσT⟩
      by_contra hle
      push Not at hle
      exact hT₁ t₀ ⟨ht₀.1, ht₀.2.trans hle⟩ hz
    have htop : sT E x c T₀ = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨T₁, hT₁, hr⟩ := hbefore r ENNReal.coe_ne_top
      exact hr.trans (sT_mono E x c hT₁.le)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hane : a ≠ ⊤ := ha.ne_top
      obtain ⟨T₁, hT₁, hr⟩ := hbefore (a + 1) (ENNReal.add_ne_top.2 ⟨hane, ENNReal.one_ne_top⟩)
      filter_upwards [Ioi_mem_nhds hT₁] with T hT
      exact lt_of_lt_of_le (ENNReal.lt_add_right hane one_ne_zero)
        (hr.trans (sT_mono E x c (le_of_lt hT)))
    · rw [htop] at ha
      exact absurd ha (not_lt.2 le_top)

/-- **`Reach` gives a good s-clock.** -/
theorem clockOK_of_reach (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) (hR : Reach E x c) :
    ClockOK E x c := by
  have h0 := gapR_zero hx hc hg
  have hsT := continuous_sT (h0.symm ▸ hx.ne') hR
  refine ⟨?_, fun σ hσ => ?_⟩
  · -- continuity
    have hq : ContinuousOn (fun u : ℝ => u / (1 - u)) (Ico 0 1) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun u hu => by
        linarith [hu.2]
    have hcap : ContinuousOn (fun u : ℝ => capClock (cf c) (u / (1 - u))) (Ico 0 1) :=
      (hg.2.1.continuousOn_capClock).comp hq fun u hu =>
        mem_Ici.2 (div_nonneg hu.1 (by linarith [hu.2]))
    exact (hsT.comp_continuousOn hcap).congr fun u hu => sclk_eq_sT E x c hu.2
  · obtain ⟨T, hT0, hnz, hσT⟩ := hR σ hσ
    refine ⟨?_, ?_⟩
    · -- the level is reached at a curve time
      have hlife : capLife (cf c) = ⊤ := hg.2.2
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show ENNReal.ofReal T < capLife (cf c) by
        rw [hlife]; exact ENNReal.ofReal_lt_top)
      have hTn : T ≤ capClock (cf c) n :=
        ((ENNReal.ofReal_lt_ofReal_iff'.1 hn).1).le
      refine ⟨(n : ℝ) / (n + 1), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · have hu : (n : ℝ) / (n + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        rw [sclk_eq_sT E x c hu]
        have e : (n : ℝ) / (n + 1) / (1 - (n : ℝ) / (n + 1)) = n := by
          field_simp
          ring
        rw [e]
        exact hσT.trans (sT_mono E x c hTn)
    · -- the gap is positive at the inverse time
      have hbdd : BddBelow {T : ℝ | 0 ≤ T ∧ σ ≤ sT E x c T} := ⟨0, fun T hT => hT.1⟩
      have hle : sInvT E x c σ ≤ T := csInf_le hbdd ⟨hT0, hσT⟩
      have hge : 0 ≤ sInvT E x c σ := le_csInf ⟨T, hT0, hσT⟩ fun T hT => hT.1
      set s := sInvT E x c σ with hs
      by_contra hneg
      push Not at hneg
      have hsub := intermediate_value_Icc' hge (continuous_gapR E x c).continuousOn
      obtain ⟨r, hr, hr0⟩ := hsub ⟨hneg, by rw [h0]; exact hx.le⟩
      exact hnz r ⟨hr.1, hr.2.trans hle⟩ hr0

end Reach

/-- **`Reach` almost surely gives the good set of `levy_logGap`.** -/
theorem exists_clockSet {μ : Measure Curve} {E : Set Curve} {x : ℝ} (hx : 0 < x)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂μ, c ∈ E)
    (hR : ∀ᵐ c ∂μ, Reach E x c) :
    ∃ E' : Set Curve, MeasurableSet E' ∧ (∀ᵐ c ∂μ, c ∈ E') ∧ E' ⊆ E ∧
      ∀ c ∈ E', ClockOK E x c := by
  set N := toMeasurable μ {c | ¬ Reach E x c} with hN
  refine ⟨E ∩ Nᶜ, hEm.inter (measurableSet_toMeasurable _ _).compl, ?_, inter_subset_left,
    fun c hc => ?_⟩
  · have hN0 : μ N = 0 := by
      rw [hN, measure_toMeasurable]
      exact ae_iff.1 hR
    filter_upwards [hEx, measure_eq_zero_iff_ae_notMem.1 hN0] with c h1 h2
    exact ⟨h1, h2⟩
  · refine clockOK_of_reach hx hc.1 (hEg c hc.1) ?_
    by_contra hn
    exact hc.2 (subset_toMeasurable _ _ hn)

end IGBlueprint.Lib.N1_1
