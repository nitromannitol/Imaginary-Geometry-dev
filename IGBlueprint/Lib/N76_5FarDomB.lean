import IGBlueprint.Lib.N76_5FarDomBase

/-! Lemma 76.5, far field: the bound, the denominator, finiteness and absolute continuity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson

variable {γ W : ℝ} {M : Measure BeadSequence} {N : Measure (Fld quantumStrip)} [SigmaFinite N]

set_option maxHeartbeats 4000000 in
theorem far_event_le [SFinite M] (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    (hN : diskHeightLaw γ W N) (hα : 0 < farAlpha γ W) :
    ∀ (r : ℝ) (H : Set FarCode), MeasurableSet H →
      let δ := Real.exp (-γ * r / 2)
      (∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
        markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          ∫⁻ f, (beadWindow γ δ).indicator
            (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
              f ∂N ∂M) ≤ ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H * farI γ M δ := by
  have hgap := far_gap_bounds γ
  have hpm := measurable_farPair γ
  set pair := farPair γ with hpair
  set bstar := farBstar with hbstar
  intro r H hH δ
  have hδ : 0 < δ := Real.exp_pos _
  have hTm := measurable_farTailMass N M hH
  have hLH := far_L_apply (γ := γ) (N := N) (M := M) H hH
  have key : ∀ t E, markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
        (∫⁻ f, (beadWindow γ δ).indicator
          (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
            f ∂N)
      ≤ markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
        (ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H) := by
    intro t E
    by_cases h0' : markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) = 0
    · simp [h0']
    obtain ⟨hd1, hd2⟩ := hgap δ E t h0'
    set d := farGap γ E t with hd
    have hd0 : 0 < d := hδ.trans hd1
    refine mul_le_mul_right ?_ _
    set Sd : Set (ℝ × ℝ) := {p | p.1 * d / δ ∈ Ioo (4 : ℝ) 5 ∧ p.2 * d / δ ∈ Ioo (8 : ℝ) 9}
      with hSd
    have hSdm : MeasurableSet Sd :=
      (((measurable_fst.mul_const d).div_const δ) measurableSet_Ioo).inter
        (((measurable_snd.mul_const d).div_const δ) measurableSet_Ioo)
    have e : (fun f => (beadWindow γ δ).indicator
          (fun f => farTailMass N M H (farNorm γ (0, f)) (d / farSize γ (0, f))) f)
        = fun f => Sd.indicator
          (fun _ => farTailMass N M H (farNorm γ (0, f)) (d / farSize γ (0, f)))
            ((beadLen γ .left f).toReal / d, (beadLen γ .right f).toReal / d) := by
      funext f
      have h1 : f ∈ beadWindow γ δ ↔
          ((beadLen γ .left f).toReal / d, (beadLen γ .right f).toReal / d) ∈ Sd := by
        simp only [hSd, mem_setOf_eq, div_mul_cancel₀ _ hd0.ne']
        rfl
      simp only [indicator, h1]
    rw [e, far_disk_gap hγ hdisk hN hd0 _ hTm Sd hSdm, hLH]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hδ hd1.le (neg_nonpos.2 hα.le)))
      (lintegral_mono fun g => ?_)
    refine indicator_le_indicator_of_subset (fun p hp => ?_) (fun _ => zero_le) (pair g)
    have h1 : (1 : ℝ) < d / δ := (one_lt_div hδ).2 hd1
    have h2 : d / δ < 5 / 2 := (div_lt_iff₀ hδ).2 hd2
    have h3 : p.1 * d / δ = p.1 * (d / δ) := mul_div_assoc _ _ _
    have h4 : p.2 * d / δ = p.2 * (d / δ) := mul_div_assoc _ _ _
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
    rw [h3] at a1 a2
    rw [h4] at b1 b2
    have ha0 : 0 < p.1 := pos_of_mul_pos_left (lt_trans (by norm_num) a1) (by positivity)
    have hb0 : 0 < p.2 := pos_of_mul_pos_left (lt_trans (by norm_num) b1) (by positivity)
    have a3 := mul_lt_mul_of_pos_left h1 ha0
    have a4 := mul_lt_mul_of_pos_left h2 ha0
    have b3 := mul_lt_mul_of_pos_left h1 hb0
    have b4 := mul_lt_mul_of_pos_left h2 hb0
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hzm : Measurable fun p : ℝ × BeadSequence =>
      markLen δ ((totals γ p.2 p.1).1.toReal, (totals γ p.2 p.1).2.toReal) :=
    (measurable_markLen δ).comp ((measurable_totals γ).fst.ennreal_toReal.prodMk
      (measurable_totals γ).snd.ennreal_toReal)
  calc _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
        markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          (ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H) ∂M :=
        lintegral_mono fun t => lintegral_mono fun E => key t E
    _ = farI γ M δ * (ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H) := by
        have h1 : ∀ t, ∫⁻ E, markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
            (ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H) ∂M
            = (∫⁻ E, markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ∂M) *
              (ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * farL γ N M H) := fun t =>
          lintegral_mul_const _ (hzm.comp (measurable_const.prodMk measurable_id))
        simp_rw [h1]
        have h4 : Measurable fun t : ℝ => ∫⁻ E,
            markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ∂M :=
          Measurable.lintegral_prod_right' (ν := M) hzm
        rw [lintegral_mul_const _ h4]
        rfl
    _ = _ := mul_comm _ _

set_option maxHeartbeats 4000000 in
theorem far_den [IsProbabilityMeasure M] (h : quantumWedge γ W M) (hev : FarEvent γ W N M) (c : ℝ)
    (hwin : ∀ δ : ℝ, 0 < δ →
      N (beadWindow γ δ) = ENNReal.ofReal (δ ^ (2 * W / γ ^ 2 - 1) * c)) :
    ∀ r : ℝ, let δ := Real.exp (-γ * r / 2)
      (M.prod (volume.restrict (Icc (1 : ℝ) 2))) {p | ∃ n, beadAt γ r p.1 p.2 n}
        = ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * ENNReal.ofReal c * farI γ M δ := by
  unfold FarEvent at hev
  set U := volume.restrict (Icc (1 : ℝ) 2) with hU
  intro r δ
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨hSm, hsum⟩ := hev r univ MeasurableSet.univ
  simp only [mem_univ, and_true] at hSm hsum
  have e : {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n}
      = ⋃ n, {p | beadAt γ r p.1 p.2 n} := by
    ext p; simp
  have hd : (M.prod U) {p | ∃ n, beadAt γ r p.1 p.2 n}
      = ∑' n, (M.prod U) {p | beadAt γ r p.1 p.2 n} := by
    rw [e, Measure.prod_apply (MeasurableSet.iUnion hSm)]
    have h1 : ∑' n, (M.prod U) {p | beadAt γ r p.1 p.2 n}
        = ∫⁻ E, ∑' n, U (Prod.mk E ⁻¹' {p | beadAt γ r p.1 p.2 n}) ∂M := by
      rw [lintegral_tsum fun n => (measurable_measure_prodMk_left (hSm n)).aemeasurable]
      exact tsum_congr fun n => Measure.prod_apply (hSm n)
    rw [h1]
    refine lintegral_congr_ae ?_
    obtain ⟨_, _, _, hinj, -⟩ := h
    filter_upwards [hinj] with E hE
    have hm : ∀ n, MeasurableSet (Prod.mk E ⁻¹' {p : BeadSequence × ℝ | beadAt γ r p.1 p.2 n}) :=
      fun n => measurable_prodMk_left (hSm n)
    have hd : Pairwise (Function.onFun Disjoint fun n =>
        (Prod.mk E ⁻¹' {p : BeadSequence × ℝ | beadAt γ r p.1 p.2 n}) ∩ Icc (1 : ℝ) 2) := by
      intro n k hnk
      refine disjoint_left.2 fun ℓ h1 h2 => hnk ?_
      exact beadAt_unique (zero_le_one.trans h1.2.1) hE.1 h1.1 h2.1
    rw [preimage_iUnion, hU, Measure.restrict_apply (MeasurableSet.iUnion hm), iUnion_inter,
      measure_iUnion hd fun n => (hm n).inter measurableSet_Icc]
    exact tsum_congr fun n => (Measure.restrict_apply (hm n)).symm
  have hsum' : ∑' n, (M.prod U) {p | beadAt γ r p.1 p.2 n}
      = ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
        markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          ∫⁻ f, (beadWindow γ δ).indicator
            (fun f => farTailMass N M univ (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
              f ∂N ∂M := hsum
  rw [hd, hsum']; unfold farI
  have h1 : ∀ t E, (∫⁻ f, (beadWindow γ δ).indicator
        (fun f => farTailMass N M univ (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
          f ∂N) = ENNReal.ofReal (δ ^ (-(farAlpha γ W))) * ENNReal.ofReal c := by
    intro t E
    have h2 : ∀ g s, farTailMass N M univ g s = 1 := fun g s => by
      unfold farTailMass
      simp only [mem_univ, setOf_true, measure_univ]
    simp only [h2]
    rw [lintegral_indicator_const (measurableSet_beadWindow γ δ), one_mul, hwin δ hδ,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
    congr 3
    unfold farAlpha
    ring
  simp only [h1]
  have hzm : Measurable fun p : ℝ × BeadSequence =>
      markLen δ ((totals γ p.2 p.1).1.toReal, (totals γ p.2 p.1).2.toReal) :=
    (measurable_markLen δ).comp ((measurable_totals γ).fst.ennreal_toReal.prodMk
      (measurable_totals γ).snd.ennreal_toReal)
  have h3 : ∀ t C, ∫⁻ E, markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) * C ∂M
      = (∫⁻ E, markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ∂M) * C :=
    fun t C => lintegral_mul_const _ (hzm.comp (measurable_const.prodMk measurable_id))
  simp_rw [h3]
  have h4 : Measurable fun t : ℝ => ∫⁻ E,
      markLen δ ((totals γ E t).1.toReal, (totals γ E t).2.toReal) ∂M :=
    Measurable.lintegral_prod_right' (ν := M) hzm
  rw [lintegral_mul_const _ h4, mul_comm]

theorem far_suffix_finite [IsProbabilityMeasure M] (hfinS : FarPieces N M)
    (hcomp : FarComp γ W N M) :
    ∀ᵐ E ∂M, ∀ n, (E n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint E n) →
      ∀ k, (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))
        (farS N k) < ⊤ := by
  unfold FarComp at hcomp
  unfold FarPieces at hfinS
  have hcnt := far_cnt (γ := γ) (W := W) (N := N) (M := M) hfinS
  set A : Set (ℝ × Fld quantumStrip) :=
    Icc (1 : ℝ) 2 ×ˢ {f | 0 < (beadLen γ .left f).toReal} with hAd
  have hA : MeasurableSet A := measurableSet_Icc.prod
    (measurableSet_lt measurable_const (measurable_beadLen γ .left).ennreal_toReal)
  set H : Set FarCode := ⋃ k, {q | q.2 (∅, k) = ⊤} with hHd
  have hH : MeasurableSet H := MeasurableSet.iUnion fun k =>
    ((measurable_pi_apply ((∅ : Finset ℕ), k)).comp measurable_snd) (measurableSet_singleton ⊤)
  have hS0 : ∀ (m : Measure (ℝ × Fld quantumStrip)) k, farCounts N m (∅, k) = m (farS N k) :=
    fun m k => by simp [farCounts, farC]
  have h0T : ∀ g u, farTailMass N M H g u = 0 := by
    intro g u
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hfinS] with E' hE'
    simp only [mem_setOf_eq, hHd, mem_iUnion, not_exists, hS0]
    exact fun k => (hE' k).ne
  have h1 := hcomp A hA Subset.rfl (fun _ => 1) measurable_const H hH
  have h2 : (∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E, (fun _ : ℝ × ℝ => (1 : ℝ≥0∞))
        ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
        ∫⁻ f, ((fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A).indicator
          (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
            f ∂N ∂M) = 0 := by
    simp [h0T]
  rw [h2] at h1
  have hfm : ∀ n, AEMeasurable (fun E => A.indicator
      (fun x => (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) ((totals γ E x.1).1.toReal,
          (totals γ E x.1).2.toReal)
        * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
          farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n)) M := by
    intro n
    have h3 : Measurable fun E : BeadSequence => A.indicator
        (fun _ => H.indicator (1 : FarCode → ℝ≥0∞) (farCode γ W N E n)) (beadPoint E n) :=
      Measurable.ite (measurable_beadPoint n hA)
        ((measurable_one.indicator hH).comp (measurable_farCode γ W N n)) measurable_const
    refine h3.aemeasurable.congr ?_
    filter_upwards [hcnt] with E hE
    have hc' : farCode γ W N E n = ((farNorm γ (beadPoint E n),
        farGap γ E (E n).1 / farSize γ (beadPoint E n)),
        farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) := by
      unfold farCode; rw [hE n]
    by_cases h4 : beadPoint E n ∈ A
    · rw [indicator_of_mem h4, indicator_of_mem h4, hc', one_mul]
      rfl
    · rw [indicator_of_notMem h4, indicator_of_notMem h4]
  rw [lintegral_tsum hfm, ENNReal.tsum_eq_zero] at h1
  have h5 := ae_all_iff.2 fun n => (lintegral_eq_zero_iff' (hfm n)).1 (h1 n)
  filter_upwards [h5] with E hE n ht hj k
  refine lt_top_iff_ne_top.2 fun htop => ?_
  have h6 := hE n
  have hxA : beadPoint E n ∈ A := ⟨ht, hj⟩
  have hxH : ((farNorm γ (beadPoint E n),
      farGap γ E (beadPoint E n).1 / farSize γ (beadPoint E n)), farCounts N
      (farSuffix γ W (beadPoint E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) ∈ H := by
    rw [hHd]
    exact mem_iUnion.2 ⟨k, show farCounts N _ (∅, k) = ⊤ by rw [hS0]; exact htop⟩
  rw [indicator_of_mem hxA, indicator_of_mem hxH] at h6
  simp at h6

set_option maxHeartbeats 4000000 in
theorem far_ac [IsProbabilityMeasure M] (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    (hN : diskHeightLaw γ W N) (hfinS : FarPieces N M) (hcomp : FarComp γ W N M) (r c : ℝ)
    (hden : (M.prod (volume.restrict (Icc (1 : ℝ) 2))) {p | ∃ n, beadAt γ r p.1 p.2 n}
      = ENNReal.ofReal (Real.exp (-γ * r / 2) ^ (-(farAlpha γ W))) * ENNReal.ofReal c
        * farI γ M (Real.exp (-γ * r / 2)))
    (hr : (M.prod (volume.restrict (Icc (1 : ℝ) 2))) {p | ∃ n, beadAt γ r p.1 p.2 n} ≠ 0) :
    farL γ N M ≪ Measure.sum fun n => (M.restrict {E | (E n).1 ∈ Icc (1 : ℝ) 2 ∧
      0 < farGap γ E (E n).1 ∧ 0 < farSize γ (beadPoint E n)}).map
        fun E => farCode γ W N E n := by
  unfold FarComp at hcomp
  have hcnt := far_cnt (γ := γ) (W := W) (N := N) (M := M) hfinS
  have hgap := far_gap_bounds γ
  have hbm := measurableSet_farBstar
  set pair := farPair γ with hpair
  set bstar := farBstar with hbstar
  refine Measure.AbsolutelyContinuous.mk fun H hH h0' => ?_
  set δ := Real.exp (-γ * r / 2) with hδd
  have hIne : farI γ M δ ≠ 0 := by
    intro h1
    apply hr
    rw [hden, h1, mul_zero]
  set A : Set (ℝ × Fld quantumStrip) :=
    Icc (1 : ℝ) 2 ×ˢ {f | 0 < (beadLen γ .left f).toReal} with hAd
  have hA : MeasurableSet A := measurableSet_Icc.prod
    (measurableSet_lt measurable_const (measurable_beadLen γ .left).ennreal_toReal)
  set w1 : ℝ × ℝ → ℝ≥0∞ := {z : ℝ × ℝ | 0 < z.2 - z.1}.indicator 1 with hw1
  have hw1m : Measurable w1 := measurable_one.indicator
    (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst))
  have h1 := hcomp A hA Subset.rfl w1 hw1m H hH
  have h2 : ∀ᵐ E ∂M, ∀ n, A.indicator
      (fun x => w1 ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal)
        * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
          farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n)
      = ({E : BeadSequence | (E n).1 ∈ Icc (1 : ℝ) 2 ∧ 0 < farGap γ E (E n).1 ∧
          0 < farSize γ (beadPoint E n)} ∩ (fun E => farCode γ W N E n) ⁻¹' H).indicator 1 E := by
    filter_upwards [hcnt] with E hE n
    have hc' : farCode γ W N E n = ((farNorm γ (beadPoint E n),
        farGap γ E (E n).1 / farSize γ (beadPoint E n)),
        farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) := by
      unfold farCode; rw [hE n]
    have hAiff : beadPoint E n ∈ A ↔
        (E n).1 ∈ Icc (1 : ℝ) 2 ∧ 0 < farSize γ (beadPoint E n) := Iff.rfl
    have hwiff : w1 ((totals γ E (E n).1).1.toReal, (totals γ E (E n).1).2.toReal)
        = if 0 < farGap γ E (E n).1 then 1 else 0 := rfl
    have hHiff : H.indicator (1 : FarCode → ℝ≥0∞) ((farNorm γ (beadPoint E n),
        farGap γ E (E n).1 / farSize γ (beadPoint E n)),
        farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E)))
        = if farCode γ W N E n ∈ H then 1 else 0 := by
      rw [← hc']; rfl
    have hx1 : (beadPoint E n).1 = (E n).1 := rfl
    by_cases hx : beadPoint E n ∈ A
    swap
    · rw [indicator_of_notMem hx, indicator_of_notMem]
      exact fun h => hx (hAiff.2 ⟨h.1.1, h.1.2.2⟩)
    have a := hAiff.1 hx
    rw [indicator_of_mem hx]
    simp only [hx1]
    rw [hwiff, hHiff]
    by_cases a3 : 0 < farGap γ E (E n).1
    swap
    · rw [if_neg a3, zero_mul, indicator_of_notMem]
      exact fun h => a3 h.1.2.1
    by_cases a4 : farCode γ W N E n ∈ H
    swap
    · rw [if_neg a4, mul_zero, indicator_of_notMem]
      exact fun h => a4 h.2
    rw [if_pos a3, if_pos a4, indicator_of_mem]
    · simp
    · exact ⟨⟨a.1, a3, a.2⟩, a4⟩
  have hrefm : ∀ n, MeasurableSet {E : BeadSequence | (E n).1 ∈ Icc (1 : ℝ) 2 ∧
      0 < farGap γ E (E n).1 ∧ 0 < farSize γ (beadPoint E n)} := by
    intro n
    have hg : Measurable fun E : BeadSequence => farGap γ E (E n).1 :=
      (measurable_farGap γ).comp ((measurable_beadPoint n).fst.prodMk measurable_id)
    exact ((measurable_beadPoint n).fst measurableSet_Icc).inter
      ((measurableSet_lt measurable_const hg).inter
        (measurableSet_lt measurable_const ((measurable_farSize γ).comp (measurable_beadPoint n))))
  have hlhs : ∫⁻ E, ∑' n, A.indicator
      (fun x => w1 ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal)
        * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
          farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n) ∂M
      = 0 := by
    have h3 : ∀ n, ({E : BeadSequence | (E n).1 ∈ Icc (1 : ℝ) 2 ∧ 0 < farGap γ E (E n).1 ∧
        0 < farSize γ (beadPoint E n)} ∩ (fun E => farCode γ W N E n) ⁻¹' H)
        ∈ {s : Set BeadSequence | MeasurableSet s ∧ M s = 0} := by
      intro n
      have hfm := measurable_farCode γ W N n
      refine ⟨(hrefm n).inter (hfm hH), ?_⟩
      rw [Measure.sum_apply _ hH, ENNReal.tsum_eq_zero] at h0'
      have h4 := h0' n
      rw [Measure.map_apply hfm hH, Measure.restrict_apply (hfm hH), inter_comm] at h4
      exact h4
    rw [lintegral_congr_ae (h2.mono fun E hE => tsum_congr hE),
      lintegral_tsum fun n => (measurable_one.indicator (h3 n).1).aemeasurable,
      ENNReal.tsum_eq_zero]
    intro n
    rw [lintegral_indicator_one (h3 n).1]
    exact (h3 n).2
  rw [hlhs] at h1
  set Z := ∫⁻ g, ({p : ℝ × ℝ | 0 < p.1}).indicator
    (fun _ => farTailMass N M H (farNorm γ (0, g)) (1 / farSize γ (0, g))) (pair g) ∂N with hZ
  set q : ℝ × BeadSequence → ℝ≥0∞ := fun p => if 0 < farGap γ p.2 p.1 then
    ENNReal.ofReal (farGap γ p.2 p.1 ^ (-(farAlpha γ W))) else 0 with hq
  have hqm : Measurable q := Measurable.ite
    (measurableSet_lt measurable_const (measurable_farGap γ))
    ((measurable_farGap γ).pow_const _).ennreal_ofReal measurable_const
  have hrhs : (∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E,
        w1 ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          ∫⁻ f, ((fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A).indicator
            (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
              f ∂N ∂M) = (∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E, q (t, E) ∂M) * Z := by
    have h3 : ∀ t ∈ Icc (1 : ℝ) 2, ∀ E,
        w1 ((totals γ E t).1.toReal, (totals γ E t).2.toReal) *
          (∫⁻ f, ((fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A).indicator
            (fun f => farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)))
              f ∂N) = q (t, E) * Z := by
      intro t ht E
      have hwiff : w1 ((totals γ E t).1.toReal, (totals γ E t).2.toReal)
          = if 0 < farGap γ E t then 1 else 0 := rfl
      rw [hwiff]
      simp only [hq]
      split_ifs with hd0
      swap
      · rw [zero_mul, zero_mul]
      rw [one_mul]
      set d := farGap γ E t with hd
      have e : (fun f => ((fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A).indicator
            (fun f => farTailMass N M H (farNorm γ (0, f)) (d / farSize γ (0, f))) f)
          = fun f => ({p : ℝ × ℝ | 0 < p.1}).indicator
            (fun _ => farTailMass N M H (farNorm γ (0, f)) (d / farSize γ (0, f)))
              ((beadLen γ .left f).toReal / d, (beadLen γ .right f).toReal / d) := by
        funext f
        have h4 : f ∈ (fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A ↔
            ((beadLen γ .left f).toReal / d, (beadLen γ .right f).toReal / d)
              ∈ {p : ℝ × ℝ | 0 < p.1} := by
          change (t ∈ Icc (1 : ℝ) 2 ∧ 0 < (beadLen γ .left f).toReal) ↔
            0 < (beadLen γ .left f).toReal / d
          rw [div_pos_iff_of_pos_right hd0]
          exact and_iff_right ht
        simp only [indicator, h4]
      rw [e, far_disk_gap hγ hdisk hN hd0 _ (measurable_farTailMass N M hH) _
        (measurableSet_lt measurable_const measurable_fst)]
      rfl
    rw [setLIntegral_congr_fun measurableSet_Icc fun t ht => lintegral_congr (h3 t ht)]
    have h5 : ∀ t, ∫⁻ E, q (t, E) * Z ∂M = (∫⁻ E, q (t, E) ∂M) * Z := fun t =>
      lintegral_mul_const _ (hqm.comp measurable_prodMk_left)
    simp_rw [h5]
    rw [lintegral_mul_const _ hqm.lintegral_prod_right']
  rw [hrhs, eq_comm, mul_eq_zero] at h1
  have hQ : (∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ E, q (t, E) ∂M) ≠ 0 := by
    intro h3
    apply hIne
    have hzm : Measurable fun p : ℝ × BeadSequence =>
        markLen δ ((totals γ p.2 p.1).1.toReal, (totals γ p.2 p.1).2.toReal) :=
      (measurable_markLen δ).comp ((measurable_totals γ).fst.ennreal_toReal.prodMk
        (measurable_totals γ).snd.ennreal_toReal)
    unfold farI
    refine (lintegral_eq_zero_iff hzm.lintegral_prod_right').2 ?_
    filter_upwards [(lintegral_eq_zero_iff hqm.lintegral_prod_right').1 h3] with t ht
    refine (lintegral_eq_zero_iff (hzm.comp measurable_prodMk_left)).2 ?_
    filter_upwards [(lintegral_eq_zero_iff (hqm.comp measurable_prodMk_left)).1 ht] with E hE
    by_contra h4
    have h5 := (hgap δ E t h4).1
    have h6 : 0 < farGap γ E t := (Real.exp_pos _).trans h5
    simp only [Function.comp, hq, if_pos h6, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hE
    exact absurd (Real.rpow_pos_of_pos h6 _) (not_lt.2 hE)
  have hZ0 : Z = 0 := h1.resolve_left hQ
  have hLH := far_L_apply (γ := γ) (N := N) (M := M) H hH
  refine le_antisymm ?_ zero_le
  rw [hLH, ← hZ0]
  refine lintegral_mono fun g => ?_
  refine indicator_le_indicator_of_subset (fun p hp => ?_) (fun _ => zero_le) (pair g)
  exact lt_trans (by norm_num) hp.1.1

end IGBlueprint.N765
