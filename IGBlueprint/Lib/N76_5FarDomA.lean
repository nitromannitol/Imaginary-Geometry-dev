import IGBlueprint.Lib.N76_5FarDomBase

/-! Lemma 76.5, far field: the compensation identity and the event, bead by bead. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson

variable {γ W : ℝ} {M : Measure BeadSequence} {N : Measure (Fld quantumStrip)} [SigmaFinite N]

theorem far_pieces
    (hP : PoissonCounts M beadMeasure ((volume.restrict (Ioi 0)).prod N)) : FarPieces N M := by
  refine ae_all_iff.2 fun k => ?_
  have hA := measurableSet_farS N k
  have h1 := hP PUnit (fun _ => farS N k) (fun _ => hA)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => farS_finite N k)
  have h2 : M.map (fun E => beadMeasure E (farS N k))
      = countLaw ((volume.restrict (Ioi 0)).prod N (farS N k)) := by
    have h3 := congrArg (Measure.map fun f : PUnit → ℝ≥0∞ => f PUnit.unit) h1
    have hf2 : Measurable fun (E : BeadSequence) (_ : PUnit) => beadMeasure E (farS N k) :=
      measurable_pi_iff.2 fun _ => (Measure.measurable_coe hA).comp measurable_beadMeasure
    rw [Measure.map_map (measurable_pi_apply _) hf2,
      (measurePreserving_eval (fun _ : PUnit => countLaw _) PUnit.unit).map_eq] at h3
    exact h3
  have h4 : ∀ᵐ v ∂countLaw ((volume.restrict (Ioi 0)).prod N (farS N k)), v < ⊤ := by
    unfold countLaw
    refine (ae_map_iff (measurable_of_countable _).aemeasurable
      (measurableSet_lt measurable_id measurable_const)).2 ?_
    exact ae_of_all _ fun m => ENNReal.natCast_lt_top m
  rw [← h2] at h4
  exact ae_of_ae_map ((Measure.measurable_coe hA).comp measurable_beadMeasure).aemeasurable h4

set_option maxHeartbeats 4000000 in
theorem far_comp [IsProbabilityMeasure M] (hpalm : FarPalm γ W N M) : FarComp γ W N M := by
  unfold FarPalm at hpalm
  intro A hA hAs w hw H hH
  set Φ : (ℝ × Fld quantumStrip) × (ℝ≥0∞ × ℝ≥0∞) × (Finset ℕ × ℕ → ℝ≥0∞) → ℝ≥0∞ :=
    fun y => w (y.2.1.1.toReal, y.2.1.2.toReal) * H.indicator 1
      ((farNorm γ y.1, (y.2.1.2.toReal - y.2.1.1.toReal) / farSize γ y.1), y.2.2) with hΦ
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun y : (ℝ × Fld quantumStrip) × (ℝ≥0∞ × ℝ≥0∞) ×
        (Finset ℕ × ℕ → ℝ≥0∞) => y.2.1.1.toReal := measurable_snd.fst.fst.ennreal_toReal
    have h2 : Measurable fun y : (ℝ × Fld quantumStrip) × (ℝ≥0∞ × ℝ≥0∞) ×
        (Finset ℕ × ℕ → ℝ≥0∞) => y.2.1.2.toReal := measurable_snd.fst.snd.ennreal_toReal
    exact (hw.comp (h1.prodMk h2)).mul ((measurable_one.indicator hH).comp
      ((((measurable_farNorm γ).comp measurable_fst).prodMk
        ((h2.sub h1).div ((measurable_farSize γ).comp measurable_fst))).prodMk
          measurable_snd.snd))
  have hsub : A ⊆ Ioi 0 ×ˢ {f | beadLen γ .left f ∈ Ioo 0 ⊤} := by
    intro x hx
    have h1 := hAs hx
    have h2 := ENNReal.toReal_pos_iff.1 h1.2
    exact ⟨lt_of_lt_of_le one_pos h1.1.1, h2⟩
  refine (hpalm A hA hsub Φ hΦm).trans ?_
  have hF : Measurable fun x : ℝ × Fld quantumStrip => ∫⁻ E, ∫⁻ E',
      Φ (x, totals γ E x.1, farCounts N (beadMeasure E')) ∂M ∂M := by
    have h1 : Measurable fun q : ((ℝ × Fld quantumStrip) × BeadSequence) × BeadSequence =>
        Φ (q.1.1, totals γ q.1.2 q.1.1.1, farCounts N (beadMeasure q.2)) :=
      hΦm.comp (measurable_fst.fst.prodMk
        (((measurable_totals γ).comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
          (((measurable_farCounts N).comp measurable_beadMeasure).comp measurable_snd)))
    exact (h1.lintegral_prod_right' (ν := M)).lintegral_prod_right' (ν := M)
  rw [← lintegral_indicator hA]
  have hG : ∀ x : ℝ × Fld quantumStrip,
      (∫⁻ E, ∫⁻ E', Φ (x, totals γ E x.1, farCounts N (beadMeasure E')) ∂M ∂M)
        = ∫⁻ E, w ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal) *
            farTailMass N M H (farNorm γ x) (farGap γ E x.1 / farSize γ x) ∂M := by
    intro x
    refine lintegral_congr fun E => ?_
    have hm : Measurable fun E' : BeadSequence =>
        ((farNorm γ x, farGap γ E x.1 / farSize γ x), farCounts N (beadMeasure E')) :=
      measurable_const.prodMk ((measurable_farCounts N).comp measurable_beadMeasure)
    have e : (fun E' => Φ (x, totals γ E x.1, farCounts N (beadMeasure E')))
        = fun E' => w ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal) *
            ((fun E' => ((farNorm γ x, farGap γ E x.1 / farSize γ x),
              farCounts N (beadMeasure E'))) ⁻¹' H).indicator 1 E' := rfl
    rw [e, lintegral_const_mul _ (measurable_one.indicator (hm hH)),
      lintegral_indicator_one (hm hH)]
    rfl
  have hAF : Measurable (A.indicator fun x => ∫⁻ E, ∫⁻ E',
      Φ (x, totals γ E x.1, farCounts N (beadMeasure E')) ∂M ∂M) := hF.indicator hA
  rw [lintegral_prod _ hAF.aemeasurable]
  have hIcc : ∀ F : ℝ → ℝ≥0∞, (∀ t ∉ Icc (1 : ℝ) 2, F t = 0) →
      ∫⁻ t in Ioi 0, F t = ∫⁻ t in Icc (1 : ℝ) 2, F t := by
    intro F hF0
    have e : F = (Icc (1 : ℝ) 2).indicator F :=
      (indicator_eq_self.2 fun t ht => by_contra fun h => ht (hF0 t h)).symm
    conv_lhs => rw [e]
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.2 (show Icc (1 : ℝ) 2 ⊆ Ioi 0 from fun t ht =>
        lt_of_lt_of_le one_pos ht.1)]
  rw [hIcc _ fun t ht => by
    have : ∀ f : Fld quantumStrip, ((t, f) : ℝ × Fld quantumStrip) ∉ A :=
      fun f hf => ht (hAs hf).1
    simp [indicator_of_notMem (this _)]]
  refine lintegral_congr fun t => ?_
  set B : Set (Fld quantumStrip) := (fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A with hB
  have hBm : MeasurableSet B := measurable_prodMk_left hA
  set z : BeadSequence → ℝ≥0∞ := fun E =>
    w ((totals γ E t).1.toReal, (totals γ E t).2.toReal) with hz
  have hzm : Measurable z := by
    have h1 : Measurable fun E : BeadSequence => totals γ E t :=
      (measurable_totals γ).comp (measurable_const.prodMk measurable_id)
    exact hw.comp (h1.fst.ennreal_toReal.prodMk h1.snd.ennreal_toReal)
  set T : BeadSequence → Fld quantumStrip → ℝ≥0∞ := fun E f =>
    farTailMass N M H (farNorm γ (0, f)) (farGap γ E t / farSize γ (0, f)) with hT
  have h0 : Measurable fun q : Fld quantumStrip × BeadSequence => ((0 : ℝ), q.1) :=
    measurable_const.prodMk measurable_fst
  have hTm : Measurable fun q : Fld quantumStrip × BeadSequence => T q.2 q.1 := by
    have h1 : Measurable fun q : Fld quantumStrip × BeadSequence => farGap γ q.2 t :=
      (measurable_farGap γ).comp (measurable_const.prodMk measurable_snd)
    exact (measurable_farTailMass N M hH).comp (((measurable_farNorm γ).comp h0).prodMk
      (h1.div ((measurable_farSize γ).comp h0)))
  have h2 : ∀ f, A.indicator (fun x => ∫⁻ E, ∫⁻ E',
        Φ (x, totals γ E x.1, farCounts N (beadMeasure E')) ∂M ∂M) (t, f)
      = ∫⁻ E, z E * B.indicator (T E) f ∂M := by
    intro f
    by_cases hf : (t, f) ∈ A
    · rw [indicator_of_mem hf, hG]
      refine lintegral_congr fun E => ?_
      rw [indicator_of_mem (show f ∈ B from hf)]
      rfl
    · rw [indicator_of_notMem hf]
      simp [indicator_of_notMem (show f ∉ B from hf)]
  simp_rw [h2]
  have h3 : Measurable (Function.uncurry fun f E => z E * B.indicator (T E) f) := by
    have e : (Function.uncurry fun f E => z E * B.indicator (T E) f)
        = fun q : Fld quantumStrip × BeadSequence =>
          z q.2 * (Prod.fst ⁻¹' B).indicator (fun q => T q.2 q.1) q := by
      funext q
      simp only [Function.uncurry, indicator, mem_preimage]
    rw [e]
    exact (hzm.comp measurable_snd).mul (hTm.indicator (measurable_fst hBm))
  rw [lintegral_lintegral_swap h3.aemeasurable]
  refine lintegral_congr fun E => ?_
  have h4 : Measurable fun f => T E f :=
    hTm.comp (measurable_id.prodMk (measurable_const (a := E)))
  exact lintegral_const_mul _ (h4.indicator hBm)

set_option maxHeartbeats 4000000 in
theorem far_event [IsProbabilityMeasure M] (hfinS : FarPieces N M) (hcomp : FarComp γ W N M) :
    FarEvent γ W N M := by
  unfold FarComp at hcomp
  unfold FarEvent
  intro U
  have hU : U = volume.restrict (Icc (1 : ℝ) 2) := rfl
  have hcnt := far_cnt (γ := γ) (W := W) hfinS
  have hgapm : ∀ n, Measurable fun E : BeadSequence => (totals γ E (E n).1) := fun n =>
    (measurable_totals γ).comp ((measurable_beadPoint n).fst.prodMk measurable_id)
  set w : ℝ → ℝ × ℝ → ℝ≥0∞ := fun δ z => markLen δ z with hwd
  intro r H hH δ A S
  have hδ : 0 < δ := Real.exp_pos _
  have hA : MeasurableSet A := measurableSet_Icc.prod (measurableSet_beadWindow γ δ)
  have hSeq : ∀ n, S n = {p : BeadSequence × ℝ | (beadPoint p.1 n ∈ A ∧
      ((totals γ p.1 (p.1 n).1).1.toReal, (totals γ p.1 (p.1 n).1).2.toReal) ∈ markBox δ p.2) ∧
      farCode γ W N p.1 n ∈ H} := by
    intro n
    ext p
    exact and_congr (beadAt_iff γ r p.2 p.1 n) Iff.rfl
  have hSm : ∀ n, MeasurableSet (S n) := by
    intro n
    have h1 : Measurable fun p : BeadSequence × ℝ => beadPoint p.1 n :=
      (measurable_beadPoint n).comp measurable_fst
    have h2 : Measurable fun p : BeadSequence × ℝ =>
        (((totals γ p.1 (p.1 n).1).1.toReal, (totals γ p.1 (p.1 n).1).2.toReal), p.2) :=
      (((hgapm n).comp measurable_fst).fst.ennreal_toReal.prodMk
        ((hgapm n).comp measurable_fst).snd.ennreal_toReal).prodMk measurable_snd
    rw [hSeq]
    exact ((h1 hA).inter (h2 (measurableSet_markBox δ))).inter
      (((measurable_farCode γ W N n).comp measurable_fst) hH)
  refine ⟨hSm, ?_⟩
  have hAs : A ⊆ Icc (1 : ℝ) 2 ×ˢ {f | 0 < (beadLen γ .left f).toReal} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have h1 : 4 * δ < (beadLen γ .left x.2).toReal := (lt_div_iff₀ hδ).1 hx.2.1.1
    exact lt_trans (by positivity) h1
  have h1 := hcomp A hA hAs (w δ) (measurable_markLen δ) H hH
  have h2 : ∀ n, (M.prod U) (S n) = ∫⁻ E, A.indicator
      (fun x => w δ ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal)
        * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
          farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n) ∂M := by
    intro n
    rw [Measure.prod_apply (hSm n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hcnt] with E hE
    have hc' : farCode γ W N E n = ((farNorm γ (beadPoint E n),
        farGap γ E (E n).1 / farSize γ (beadPoint E n)),
        farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) := by
      unfold farCode; rw [hE n]
    by_cases h3 : beadPoint E n ∈ A ∧ farCode γ W N E n ∈ H
    · have e : Prod.mk E ⁻¹' S n = {ℓ | ((totals γ E (E n).1).1.toReal,
          (totals γ E (E n).1).2.toReal) ∈ markBox δ ℓ} := by
        ext ℓ
        rw [hSeq]
        simp only [mem_preimage, mem_setOf_eq, h3.1, h3.2, true_and, and_true]
      rw [e, indicator_of_mem h3.1, indicator_of_mem (show ((farNorm γ (beadPoint E n),
        farGap γ E (beadPoint E n).1 / farSize γ (beadPoint E n)), farCounts N
        (farSuffix γ W (beadPoint E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) ∈ H from
        hc' ▸ h3.2), Pi.one_apply, mul_one]
      rfl
    · have e : Prod.mk E ⁻¹' S n = ∅ := by
        ext ℓ
        rw [hSeq]
        simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h => h3 ⟨h.1.1, h.2⟩
      rw [e, measure_empty]
      by_cases h4 : beadPoint E n ∈ A
      · have h5 : ((farNorm γ (beadPoint E n),
            farGap γ E (beadPoint E n).1 / farSize γ (beadPoint E n)), farCounts N
            (farSuffix γ W (beadPoint E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) ∉ H :=
          fun h => h3 ⟨h4, hc'.symm ▸ h⟩
        rw [indicator_of_mem h4, indicator_of_notMem h5, mul_zero]
      · rw [indicator_of_notMem h4]
  have h6 : ∀ n, AEMeasurable (fun E => A.indicator
      (fun x => w δ ((totals γ E x.1).1.toReal, (totals γ E x.1).2.toReal)
        * H.indicator 1 ((farNorm γ x, farGap γ E x.1 / farSize γ x),
          farCounts N (farSuffix γ W x.1 (farSize γ x) (beadMeasure E)))) (beadPoint E n)) M := by
    intro n
    have h7 : Measurable fun E : BeadSequence => A.indicator
        (fun _ => w δ ((totals γ E (E n).1).1.toReal, (totals γ E (E n).1).2.toReal)
          * H.indicator 1 (farCode γ W N E n)) (beadPoint E n) := by
      have h8 : Measurable fun E : BeadSequence =>
          w δ ((totals γ E (E n).1).1.toReal, (totals γ E (E n).1).2.toReal)
            * H.indicator 1 (farCode γ W N E n) :=
        ((measurable_markLen δ).comp ((hgapm n).fst.ennreal_toReal.prodMk
          (hgapm n).snd.ennreal_toReal)).mul
            ((measurable_one.indicator hH).comp (measurable_farCode γ W N n))
      exact Measurable.ite (measurable_beadPoint n hA) h8 measurable_const
    refine h7.aemeasurable.congr ?_
    filter_upwards [hcnt] with E hE
    have hc' : farCode γ W N E n = ((farNorm γ (beadPoint E n),
        farGap γ E (E n).1 / farSize γ (beadPoint E n)),
        farCounts N (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))) := by
      unfold farCode; rw [hE n]
    by_cases h4 : beadPoint E n ∈ A
    · rw [indicator_of_mem h4, indicator_of_mem h4, hc']
      rfl
    · rw [indicator_of_notMem h4, indicator_of_notMem h4]
  rw [tsum_congr h2, ← lintegral_tsum h6, h1]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have e : (fun f => ((t, f) : ℝ × Fld quantumStrip)) ⁻¹' A = beadWindow γ δ :=
    mk_preimage_prod_right ht
  refine lintegral_congr fun E => ?_
  rw [e]

end IGBlueprint.N765
