import IGBlueprint.Lib.N35_2FinMarkov

/-!
# Node 35.2: recurrence of the last gap

The last gap stays close to the one-force gap with the same noise once the distances are small
(`near_oneGap`). The one-force gap visits every interior level in a uniform time, so the last gap
does too (`visit_prob`); restarting at such a visit gives `visit_restart`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N20_1Z InteractingSLE.Sec2.Assembly

variable {a b : CircleWord} {ε q μ : ℝ}

theorem cut_gap {r : Radial} {t : ℝ≥0} (h : Sib a (r.atCut a t)) (i : a.Idx) :
    (r.atCut a t).gap (h.lab i) = r.gap a i t := N21_1Pair.cutLabel_gap r a t i

/-- The one-force path driven by the code noise. -/
def onePath (q ρ μ w x : ℝ) (c : PCode) : Radial :=
  OneLaw.radProc q ρ μ w x N21_1Pair.codeNoise c

theorem measurable_onePath {q ρ μ w x : ℝ} (hρ : -2 < ρ) : Measurable (onePath q ρ μ w x) :=
  OneLaw.measurable_radProc N21_1Pair.measurable_codeNoise N21_1Pair.continuous_codeNoise hρ

theorem map_onePath {q ρ μ w x : ℝ} (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {P : Measure PCode}
    [IsProbabilityMeasure P] (hB : IsBrownianReal N21_1Pair.codeNoise P) :
    P.map (onePath q ρ μ w x) = OneRadial q ρ μ w x :=
  (OneUnique.radial_eq_map hρ hx hB N21_1Pair.measurable_codeNoise N21_1Pair.continuous_codeNoise
    N21_1Pair.codeNoise_zero).symm

theorem ae_onePath {q ρ μ w x : ℝ} (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {P : Measure PCode}
    [IsProbabilityMeasure P] (hB : IsBrownianReal N21_1Pair.codeNoise P) :
    ∀ᵐ c ∂P, OneRad.GoodGap q ρ μ x (fun t => N21_1Pair.codeNoise t c)
      (onePath q ρ μ w x c).oneGap ∧
      onePath q ρ μ w x c = OneRad.build w x (onePath q ρ μ w x c).oneGap := by
  filter_upwards [OneLaw.ae_fin_eq (q := q) (μ := μ) hB N21_1Pair.measurable_codeNoise
    N21_1Pair.continuous_codeNoise hρ hx] with c ⟨hfin, heq⟩
  have e : onePath q ρ μ w x c =
      OneRad.build w x (OneLaw.gapPath q ρ μ x N21_1Pair.codeNoise c) := by
    unfold onePath OneLaw.radProc; rw [if_pos hfin]
  have e2 : (onePath q ρ μ w x c).oneGap = OneLaw.gapPath q ρ μ x N21_1Pair.codeNoise c := by
    rw [e]; exact funext fun t => N20_1G.oneGap_build _ t
  rw [e2]
  exact ⟨OneLaw.goodGap_gapPath N21_1Pair.continuous_codeNoise hρ hfin heq, e⟩

theorem obs_oneGap : Obs Radial.oneGap := fun u t hu => by
  refine ⟨fun h => h.2.1 0 u - h.1 u, ((measurable_pi_apply u).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).sub ((measurable_pi_apply u).comp measurable_fst),
      fun r => ?_⟩
  simp [Radial.oneGap, Radial.past, min_eq_right hu]

theorem one_visit {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2 * π)) :
    ∃ T : ℝ≥0, ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ {P : Measure PCode} [IsProbabilityMeasure P],
      IsBrownianReal N21_1Pair.codeNoise P →
      P {c | ¬ ∃ t ≤ T, (onePath q ρ μ w x c).oneGap t = ℓ} ≤ ENNReal.ofReal (1 / 4) := by
  obtain ⟨T, hT⟩ := N20_1.exists_time_level_visit (μ := μ) hq hρ hℓ (δ := 1 / 4) (by norm_num)
  refine ⟨T, fun w x hx P _ hB => ?_⟩
  have h1 := hT w x hx
  set V := visitEv Radial.oneGap ℓ 0 T
  have hV : MeasurableSet V := measurableSet_visitEv obs_oneGap ℓ 0 T
  have := N20_1G.prob (μ := μ) (w := w) (q := q) hρ hx
  have hcont : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap :=
    (N20_1.ae_force_regularity (μ := μ) (w := w) hq hρ hx).mono fun _ hr => hr.2.1
  have h2 : 1 - 1 / 4 ≤ (OneRadial q ρ μ w x).real V := by
    refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hcont] with r hr
    rintro ⟨t, ht, he⟩
    exact (mem_visitEv hr zero_le).2 ⟨t, ⟨zero_le, ht.le⟩, he⟩
  have h3 : (OneRadial q ρ μ w x).real Vᶜ ≤ 1 / 4 := by
    rw [measureReal_compl hV, probReal_univ]; linarith
  have h4 : OneRadial q ρ μ w x Vᶜ ≤ ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ Vᶜ)]; exact ENNReal.ofReal_le_ofReal h3
  rw [← map_onePath (w := w) (q := q) (μ := μ) hρ hx hB,
    Measure.map_apply (measurable_onePath hρ) hV.compl] at h4
  refine (measure_mono_ae ?_).trans h4
  filter_upwards [ae_onePath (q := q) (μ := μ) (w := w) hρ hx hB] with c hc hcn hcV
  obtain ⟨t, ht, he⟩ := (mem_visitEv hc.1.1 zero_le).1 hcV
  exact hcn ⟨t, ht.2, he⟩

/-- **The last gap visits every interior level in a uniform time**, once the distances are small. -/
theorem visit_prob (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) {m i₀ : a.Idx}
    (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2 * π)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ≥0, ∀ b (hb : Cls a ε b),
      b.gap (hb.sib.lab m) - b.gap (hb.sib.lab i₀) ≤ δ →
      ENNReal.ofReal (1 / 2) ≤ radial q μ b (visitEv (fun r => r.gap a m) ℓ 0 T) := by
  set η := min ℓ (2 * π - ℓ) / 3 with hη
  have hη0 : 0 < η := div_pos (lt_min hℓ.1 (by linarith [hℓ.2])) (by norm_num)
  have hη1 : 3 * η ≤ ℓ := by rw [hη]; linarith [min_le_left ℓ (2 * π - ℓ)]
  have hη2 : 3 * η ≤ 2 * π - ℓ := by rw [hη]; linarith [min_le_right ℓ (2 * π - ℓ)]
  have hR := Rw_nonneg a
  obtain ⟨T1, h1⟩ := one_visit (μ := μ) hq hc (ℓ := ℓ - 2 * η) ⟨by linarith, by linarith⟩
  obtain ⟨T2, h2⟩ := one_visit (μ := μ) hq hc (ℓ := ℓ + 2 * η) ⟨by linarith, by linarith⟩
  refine ⟨η / (Rw a + 1), by positivity, max T1 T2, fun b hb hδ => ?_⟩
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hb.ord (hb.not_killed hε)
  have hB : IsBrownianReal N21_1Pair.codeNoise P := hX.2.2.1.1
  have hx := hb.ord.2 (hb.sib.lab m)
  have hV := measurableSet_visitEv (obs_gap a m) ℓ 0 (max T1 T2)
  rw [← hL, Measure.map_apply hX.2.1 hV]
  have g1 := h1 b.w _ hx hB
  have g2 := h2 b.w _ hx hB
  set A1 := {c | ¬ ∃ t ≤ T1, (onePath q a.total μ b.w (b.gap (hb.sib.lab m)) c).oneGap t = ℓ - 2 * η}
  set A2 := {c | ¬ ∃ t ≤ T2, (onePath q a.total μ b.w (b.gap (hb.sib.lab m)) c).oneGap t = ℓ + 2 * η}
  have hsub : (X ⁻¹' visitEv (fun r => r.gap a m) ℓ 0 (max T1 T2))ᶜ ≤ᵐ[P] (A1 ∪ A2 : Set PCode) := by
    filter_upwards [hX.2.2.2.2, ae_onePath (q := q) (μ := μ) (w := b.w) hc hx hB] with c hs hY hcn
    by_contra hcon
    simp only [A1, A2, mem_union, mem_setOf_eq, not_or, not_not] at hcon
    obtain ⟨⟨t1, ht1, e1⟩, t2, ht2, e2⟩ := hcon
    have hB0 := N21_1Pair.codeNoise_zero c
    have hr := run_of_solves hb.sib hs (life_eq_top hε hb hs hB0) hB0
    have hg0 := gap_zero_of_solves hb.sib hs hB0
    have hnear := fun t => hr.abs_top_sub_le hc hm (δ := η / (Rw a + 1)) (by positivity)
      (fun i => by have := hr.mono i₀ i 0 (hi i); rw [hg0 m]; rw [hg0 i₀] at this; linarith)
      (by rw [hg0 m]; exact hY.1) hB0 t
    have hle : (∑ j, |a.ρ j|) / 2 * (η / (Rw a + 1)) ≤ η := by
      show Rw a * (η / (Rw a + 1)) ≤ η
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have k1 := (abs_le.1 ((hnear t1).trans hle)).2
    have k2 := (abs_le.1 ((hnear t2).trans hle)).1
    rw [e1] at k1; rw [e2] at k2
    apply hcn
    refine (mem_visitEv (f := fun r => r.gap a m) (hr.cont m) zero_le).2 ?_
    have hsub2 : uIcc t1 t2 ⊆ Icc 0 (max T1 T2) := fun u hu =>
      ⟨zero_le, hu.2.trans (max_le_max ht1 ht2)⟩
    obtain ⟨u, hu, he⟩ := intermediate_value_uIcc ((hr.cont m).continuousOn (s := uIcc t1 t2))
      (show ℓ ∈ uIcc ((X c).gap a m t1) ((X c).gap a m t2) from
        mem_uIcc_of_le (by linarith) (by linarith))
    exact ⟨u, hsub2 hu, he⟩
  have h3 : P (X ⁻¹' visitEv (fun r => r.gap a m) ℓ 0 (max T1 T2))ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add g1 g2).trans ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [prob_compl_eq_one_sub (hX.2.1 hV), tsub_le_iff_right] at h3
  have h5 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h5] at h3
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h3

/-- **Restart at a visit**, with the distances already small. -/
theorem visit_restart (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) {m i₀ : a.Idx}
    (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (2 * π)) {δ : ℝ} (hδ : 0 < δ)
    {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (hMp : ∀ b (hb : Cls a ε b), b.gap (hb.sib.lab m) = ℓ →
      b.gap (hb.sib.lab m) - b.gap (hb.sib.lab i₀) ≤ δ → p ≤ radial q μ b M) (hb : Cls a ε b) :
    p * ENNReal.ofReal (1 / 2) ≤ radial q μ b {r | ∃ u : ℝ≥0, r.rest u ∈ M} := by
  obtain ⟨δ', hδ', T, hT⟩ := visit_prob (μ := μ) hq hε hc hm hi hℓ
  have := isProb (μ := μ) hq hb
  -- the time after which the distances are small
  obtain ⟨N, hN⟩ : ∃ N : ℝ≥0, 2 * π * Real.exp (-(N : ℝ) / 2) ≤ min δ δ' := by
    have h1 : Tendsto (fun N : ℕ => 2 * π * Real.exp (-(N : ℝ) / 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => -(N : ℝ) / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (2 * π)
    obtain ⟨N, hN⟩ := (h1.eventually (Iic_mem_nhds (lt_min hδ hδ'))).exists
    exact ⟨N, by simpa using hN⟩
  have hgood := ae_good (μ := μ) hq hε hb
  have hsmall : ∀ r, Good a ε q μ r → ∀ t, N ≤ t → r.gap a m t - r.gap a i₀ t ≤ min δ δ' := by
    intro r hr t ht
    obtain ⟨B, -, -, hrun, -⟩ := hr.run
    refine le_trans ?_ hN
    refine (le_abs_self _).trans ((hrun.decay m i₀ (zero_le : 0 ≤ t)).trans ?_)
    rw [mul_comm]
    have e1 : |r.gap a m 0 - r.gap a i₀ 0| ≤ 2 * π :=
      abs_sub_le_of_nonneg_of_le (hrun.mem m 0).1 (hrun.mem m 0).2 (hrun.mem i₀ 0).1 (hrun.mem i₀ 0).2
    refine mul_le_mul e1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have : (N : ℝ) ≤ t := ht
    simp only [NNReal.coe_zero]
    linarith
  set T' := N + T + 1
  set τ := visitStop (fun r => r.gap a m) ℓ N T' with hτdef
  have hNT : N ≤ T' := (le_self_add (a := N) (b := T)).trans le_self_add
  have hcont : ∀ᵐ r ∂radial q μ b, Continuous (r.gap a m) := hgood.mono fun r hr => hr.1.gap_cont m
  have hτ : RecordStop (radial q μ b) Radial.past τ :=
    recordStop_visitStop (obs_gap a m) hcont ℓ hNT
  -- a visit before `T'`
  have h1 : ENNReal.ofReal (1 / 2) ≤ radial q μ b {r | τ r < T'} := by
    have h2 := restart_le (A := univ) hq hε hb (recordStop_const N) MeasurableSet.univ
      (measurableSet_visitEv (obs_gap a m) ℓ 0 T) (p := ENNReal.ofReal (1 / 2)) (by
        filter_upwards [hgood] with r hr _
        refine hT _ (hr.1.cut N) ?_
        rw [cut_gap, cut_gap]
        exact (hsmall r hr.1 N le_rfl).trans (min_le_right _ _))
    simp only [mem_univ, setOf_true, measure_univ, mul_one, true_and] at h2
    refine h2.trans (measure_mono_ae ?_)
    filter_upwards [hgood] with r hr hrV
    have hc1 : Continuous ((r.rest N).gap a m) :=
      (hr.1.gap_cont m).comp (continuous_const.add continuous_id)
    obtain ⟨u, hu, he⟩ := (mem_visitEv (f := fun r => r.gap a m) hc1 zero_le).1 hrV
    have hlt : N + u < T' := by
      refine (add_le_add_right hu.2 N).trans_lt ?_
      exact lt_add_of_pos_right _ one_pos
    exact ((visitStop_le_iff (f := fun r => r.gap a m) (hr.1.gap_cont m) hlt).2
      ⟨N + u, ⟨le_self_add, le_rfl⟩, he⟩).trans_lt hlt
  have h3 := restart_le (A := Iio T' ×ˢ univ) hq hε hb hτ (measurableSet_Iio.prod MeasurableSet.univ)
    hM (p := p) (by
      filter_upwards [hgood] with r hr hrA
      have hlt : τ r < T' := hrA.1
      refine hMp _ (hr.1.cut _) ?_ ?_
      · rw [cut_gap]; exact visitStop_val (f := fun r => r.gap a m) (hr.1.gap_cont m) hlt
      · rw [cut_gap, cut_gap]
        exact (hsmall r hr.1 _ (le_visitStop hNT)).trans (min_le_left _ _))
  have e : {r : Radial | r.record a (τ r) ∈ Iio T' ×ˢ (univ : Set (Hist × CircleWord))} =
      {r | τ r < T'} := by ext r; simp [Radial.record]
  rw [e] at h3
  refine (mul_le_mul_right h1 p).trans (h3.trans (measure_mono fun r hr => ⟨τ r, hr.2⟩))

end IGBlueprint.Lib.N35_2Fin
