import InteractingSLE.Spec.Exist.Param12Canonical

/-!
# Node 2.3, (K): the canonical coupling laws form a measurable set jointly in the variance

Leo's `Param12.measurableSet_canonCond κ` is stated for a fixed variance `κ`. The variance enters the
canonical conditions only through
* `√κ` in the driver equation (`defect`),
* the factor `π/√κ` of the harmonic extension (`wordExt κ = (√κ)⁻¹ • wordExt 1`), and
* `chiC κ` in the tested mean of the protected characteristic function.
Here the same proofs are run with `(κ, θ)` as the parameter.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3K

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.Param12 InteractingSLE.Sec2.Assembly
open InteractingSLE.Exist.Staged LQGMetric InteractingSLE.Coupling InteractingSLE.Restart

variable {nL nR : ℕ}

/-! ### The harmonic extension -/

theorem wordExt_eq_inv_sqrt (κ : ℝ) (w : WordData nL nR) (z : ℂ) :
    wordExt κ w z = (Real.sqrt κ)⁻¹ * wordExt 1 w z := by
  have h1 : wordExt κ w z = Real.pi / Real.sqrt κ * (-1 + 2 * Impl.jumpExt 0 z
        - ∑ i, w.2.1 i * (1 - Impl.jumpExt (min 0 (w.1.1 i)) z)
        + ∑ i, w.2.2 i * Impl.jumpExt (max 0 (w.1.2 i)) z) := rfl
  have h2 : wordExt 1 w z = Real.pi / Real.sqrt 1 * (-1 + 2 * Impl.jumpExt 0 z
        - ∑ i, w.2.1 i * (1 - Impl.jumpExt (min 0 (w.1.1 i)) z)
        + ∑ i, w.2.2 i * Impl.jumpExt (max 0 (w.1.2 i)) z) := rfl
  rw [h1, h2, Real.sqrt_one]
  ring

/-- **The harmonic extension is jointly measurable in the variance, the word and the point.** -/
theorem measurable_wordExtJ :
    Measurable fun p : (ℝ × WordData nL nR) × ℂ => wordExt p.1.1 p.1.2 p.2 := by
  have e : (fun p : (ℝ × WordData nL nR) × ℂ => wordExt p.1.1 p.1.2 p.2) =
      fun p => (Real.sqrt p.1.1)⁻¹ * wordExt 1 p.1.2 p.2 :=
    funext fun p => wordExt_eq_inv_sqrt _ _ _
  rw [e]
  obtain ⟨E, hE⟩ : ∃ E : WordData nL nR → ℂ → ℝ, E = wordExt 1 := ⟨_, rfl⟩
  have hEm : Measurable fun p : WordData nL nR × ℂ => E p.1 p.2 := by
    rw [hE]; exact measurable_wordExt 1
  rw [← hE]
  have h2 : Measurable fun p : (ℝ × WordData nL nR) × ℂ => E p.1.2 p.2 :=
    hEm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst)).inv.mul h2

theorem measurable_shiftJ :
    Measurable fun p : (ℝ × WordData nL nR) × DistOn upperHalfPlaneOpens =>
      p.2 + meanH (wordExt p.1.1 p.1.2) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have hI : Measurable fun w : ℝ × WordData nL nR => ∫ z, wordExt w.1 w.2 z * φ z :=
    (measurable_wordExtJ.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun p : (ℝ × WordData nL nR) × DistOn upperHalfPlaneOpens =>
      (p.2 + meanH (wordExt p.1.1 p.1.2)) φ) = fun p => p.2 φ + ∫ z, wordExt p.1.1 p.1.2 z * φ z := by
    funext p
    rw [← meanH_apply_eq (continuousOn_wordExt p.1.1 p.1.2) φ]
    rfl
  rw [he]
  exact ((measurable_distOn_apply φ).comp measurable_snd).add (hI.comp measurable_fst)

theorem measurable_unshiftJ :
    Measurable fun p : (ℝ × WordData nL nR) × DistOn upperHalfPlaneOpens =>
      p.2 - meanH (wordExt p.1.1 p.1.2) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have hI : Measurable fun w : ℝ × WordData nL nR => ∫ z, wordExt w.1 w.2 z * φ z :=
    (measurable_wordExtJ.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun p : (ℝ × WordData nL nR) × DistOn upperHalfPlaneOpens =>
      (p.2 - meanH (wordExt p.1.1 p.1.2)) φ) = fun p => p.2 φ - ∫ z, wordExt p.1.1 p.1.2 z * φ z := by
    funext p
    rw [← meanH_apply_eq (continuousOn_wordExt p.1.1 p.1.2) φ]
    rfl
  rw [he]
  exact ((measurable_distOn_apply φ).comp measurable_snd).sub (hI.comp measurable_fst)

theorem measurable_fieldLawWJ :
    Measurable fun θ : ℝ × WordData nL nR => fieldLawW θ.1 θ.2 := by
  have e : (fun θ : ℝ × WordData nL nR => fieldLawW θ.1 θ.2) = mapKernel (zbLaw upperHalfPlaneOpens)
      (fun r : (ℝ × WordData nL nR) × DistOn upperHalfPlaneOpens => r.2 + meanH (wordExt r.1.1 r.1.2))
      measurable_shiftJ := by
    funext θ
    rw [fieldLawW, fieldLaw0_eq_map]
    rfl
  rw [e]
  exact (mapKernel _ _ _).measurable

/-! ### The solution relation -/

section Rel

local notation "PX" => (ℝ × WordData nL nR) × XCode nL nR

theorem measurable_proj : Measurable fun p : PX => (p.1.2, p.2) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem measurable_xLJ : Measurable fun p : PX => p.1.2.1.1 := measurable_wxL.comp measurable_proj
theorem measurable_xRJ : Measurable fun p : PX => p.1.2.1.2 := measurable_wxR.comp measurable_proj
theorem measurable_ρLJ : Measurable fun p : PX => p.1.2.2.1 := measurable_wρL.comp measurable_proj
theorem measurable_ρRJ : Measurable fun p : PX => p.1.2.2.2 := measurable_wρR.comp measurable_proj

theorem measurable_defectJ (t : ℝ≥0) :
    Measurable fun p : PX => defect p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2 p.2 t := by
  simp only [defect_eq]
  have hL : ∀ i, Measurable fun x : XCode nL nR => ∫ s in (0 : ℝ)..t, (cw x s.toNNReal - cvL x i s.toNNReal)⁻¹ :=
    fun i => measurable_intervalIntegral (g := fun x s => (cw x s.toNNReal - cvL x i s.toNNReal)⁻¹)
      (measurable_cw_real.sub (measurable_cvL_real i)).inv t
  have hR : ∀ j, Measurable fun x : XCode nL nR => ∫ s in (0 : ℝ)..t, (cw x s.toNNReal - cvR x j s.toNNReal)⁻¹ :=
    fun j => measurable_intervalIntegral (g := fun x s => (cw x s.toNNReal - cvR x j s.toNNReal)⁻¹)
      (measurable_cw_real.sub (measurable_cvR_real j)).inv t
  have fL : ∀ i, Measurable fun x : XCode nL nR =>
      ∫ s in (0 : ℝ)..t, 2 / (cvL x i s.toNNReal - cw x s.toNNReal) := fun i =>
    measurable_intervalIntegral (g := fun x s => 2 / (cvL x i s.toNNReal - cw x s.toNNReal))
      (measurable_const.div ((measurable_cvL_real i).sub measurable_cw_real)) t
  have fR : ∀ j, Measurable fun x : XCode nL nR =>
      ∫ s in (0 : ℝ)..t, 2 / (cvR x j s.toNNReal - cw x s.toNNReal) := fun j =>
    measurable_intervalIntegral (g := fun x s => 2 / (cvR x j s.toNNReal - cw x s.toNNReal))
      (measurable_const.div ((measurable_cvR_real j).sub measurable_cw_real)) t
  have hs : Measurable (Prod.snd : PX → XCode nL nR) := measurable_snd
  have ha : Measurable fun p : PX => Real.sqrt p.1.1 :=
    Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_fst)
  refine (((measurable_cw_at t).comp hs).sub (((ha.mul ((Param12.measurable_cb_at t).comp hs)).add
    (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_ρLJ).mul ((hL i).comp hs))).add
    (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_ρRJ).mul ((hR j).comp hs)))).prodMk
    ((measurable_pi_iff.2 fun i => ((measurable_cvL_at i t).comp hs).sub
      (((measurable_pi_apply i).comp measurable_xLJ).add ((fL i).comp hs))).prodMk
    (measurable_pi_iff.2 fun j => ((measurable_cvR_at j t).comp hs).sub
      (((measurable_pi_apply j).comp measurable_xRJ).add ((fR j).comp hs))))

theorem measurableSet_paramMSetJ :
    MeasurableSet {p : PX | p.2 ∈ MSet p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2} := by
  have hs : Measurable (Prod.snd : PX → XCode nL nR) := measurable_snd
  refine measurableSet_setOfPred.2 ?_
  unfold MSet
  simp only [mem_ofPred_eq]
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))))))
  · exact (measurable_eq_real ((measurable_cw_at 0).comp hs) measurable_const).and
      ((Measurable.forall fun i => measurable_eq_real ((measurable_cvL_at i 0).comp hs)
        ((measurable_pi_apply i).comp measurable_xLJ)).and
        (Measurable.forall fun j => measurable_eq_real ((measurable_cvR_at j 0).comp hs)
          ((measurable_pi_apply j).comp measurable_xRJ)))
  · exact Measurable.forall fun n => Measurable.forall fun k =>
      (((measurable_coe_lt _ measurable_cζ).imp
        (measurableSet_setOfPred.1 (measurable_stateAt _ isClosed_ordSet.measurableSet))).comp hs)
  · exact Measurable.forall fun n => Measurable.forall fun k =>
      ((measurable_coe_lt _ measurable_cζ).imp (measurable_intAt _)).comp hs
  · exact Measurable.forall fun n => Measurable.forall fun k =>
      ((measurable_coe_lt _ measurable_cζ).comp hs).imp
        (measurableSet_setOfPred.1 (measurable_defectJ _ (measurableSet_singleton 0)))
  · exact Measurable.forall fun i =>
      (measurable_collision measurable_cw_real (measurable_cvL_real i)).comp hs
  · exact Measurable.forall fun j =>
      (measurable_collision measurable_cw_real (measurable_cvR_real j)).comp hs
  · exact measurable_paramNThr.comp measurable_proj
  · exact ((measurableSet_setOfPred.1 (measurable_cζ (measurableSet_singleton 0))).comp hs).imp
      (measurable_thresholdCondition measurable_ρLJ measurable_ρRJ measurable_const measurable_xLJ
        measurable_xRJ)

theorem measurableSet_paramCRelJ :
    MeasurableSet {p : PX | p.2 ∈ CRel p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2} := by
  have e : {p : PX | p.2 ∈ CRel p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2} =
      (({p : PX | Good p.2} ∩ {p | LimThr p.1.2.2.1 p.1.2.2.2 p.2}) ∩
        {p | p.2 ∈ MSet p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2}) ∩
        {p | Canon p.1.2.1.1 p.1.2.1.2 p.2} := by
    ext p
    simp only [CRel, Sec2.Assembly.Rel, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hg, hl, hp⟩, hc⟩
      exact ⟨⟨⟨hg, hl⟩, (isIntegratedSLEPath_iff_mem_mSet hg hl).1 hp⟩, hc⟩
    · rintro ⟨⟨⟨hg, hl⟩, hm⟩, hc⟩
      exact ⟨⟨hg, hl, (isIntegratedSLEPath_iff_mem_mSet hg hl).2 hm⟩, hc⟩
  rw [e]
  exact (((measurableSet_good.preimage measurable_snd).inter
    (measurableSet_setOfPred.2 (measurable_paramLimThr.comp measurable_proj))).inter
      measurableSet_paramMSetJ).inter (measurableSet_setOfPred.2 (measurable_paramCanon.comp measurable_proj))

end Rel


/-! ### Evolution laws -/

/-- **Evolution laws form a measurable set**, jointly in the variance, the word and the law. -/
theorem measurableSet_isEvoLawJ {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω' → XCode nL nR}
    (hg : Measurable g) :
    MeasurableSet {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
      IsEvoLaw p.1.1 p.1.2 ((p.2 : Measure Ω').map g)} := by
  set S : Set ((ℝ × WordData nL nR) × Ω') :=
    {q | g q.2 ∈ CRel q.1.1 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2} with hS
  have hSm : MeasurableSet S :=
    (measurable_fst.prodMk (hg.comp measurable_snd)) measurableSet_paramCRelJ
  have h1 : MeasurableSet {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
      ((p.2 : Measure Ω').map g) (CRel p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2)ᶜ = 0} := by
    have e : {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
        ((p.2 : Measure Ω').map g) (CRel p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2)ᶜ = 0} =
        {p | (p.2 : Measure Ω') {y | (p.1, y) ∉ S} = 0} := by
      ext p
      simp only [mem_ofPred_eq]
      rw [Measure.map_apply hg (measurableSet_cRel _ _ _ _ _).compl]
      rfl
    rw [e]
    exact measurableSet_ae_mem_section hSm
  have h2 : MeasurableSet {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
      ((p.2 : Measure Ω').map g).map (fun x => x.1) = wienerCode} := by
    have e : ∀ p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω',
        ((p.2 : Measure Ω').map g).map (fun x => x.1) = (p.2 : Measure Ω').map (fun y => (g y).1) :=
      fun p => Measure.map_map measurable_fst hg
    simp_rw [e]
    have : IsProbabilityMeasure wienerCode := by
      rw [wienerCode]; infer_instance
    exact measurableSet_eq_measure ((measurable_coe_map (measurable_fst.comp hg)).comp measurable_snd)
      measurable_const fun p => inferInstance
  have h3 : ∀ n k n' k' : ℕ, MeasurableSet {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
      dyad n k ≤ dyad n' k' →
        ((p.2 : Measure Ω').map g).map (fun x => (codeObs (dyad n k) x, cb x (dyad n' k') - cb x (dyad n k))) =
          (((p.2 : Measure Ω').map g).map (codeObs (dyad n k))).prod
            (gaussianReal 0 (dyad n' k' - dyad n k))} := by
    intro n k n' k'
    by_cases hle : dyad n k ≤ dyad n' k'
    swap
    · convert MeasurableSet.univ using 1
      ext p
      simp [hle]
    simp only [hle, true_imp_iff]
    have hΦ : Measurable fun x : XCode nL nR =>
        (codeObs (dyad n k) x, cb x (dyad n' k') - cb x (dyad n k)) :=
      (measurable_codeObs _).prodMk ((Param12.measurable_cb_at _).sub (Param12.measurable_cb_at _))
    have e1 : ∀ p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω',
        ((p.2 : Measure Ω').map g).map (fun x => (codeObs (dyad n k) x, cb x (dyad n' k') - cb x (dyad n k))) =
          (p.2 : Measure Ω').map ((fun x => (codeObs (dyad n k) x, cb x (dyad n' k') - cb x (dyad n k))) ∘ g) :=
      fun p => Measure.map_map hΦ hg
    have e2 : ∀ p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω',
        ((p.2 : Measure Ω').map g).map (codeObs (dyad n k)) = (p.2 : Measure Ω').map (codeObs (dyad n k) ∘ g) :=
      fun p => Measure.map_map (measurable_codeObs _) hg
    simp_rw [e1, e2]
    exact measurableSet_eq_measure ((measurable_coe_map (hΦ.comp hg)).comp measurable_snd)
      ((measurable_prod_const _).comp ((measurable_coe_map ((measurable_codeObs _).comp hg)).comp measurable_snd))
      fun p => inferInstance
  have e : {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' | IsEvoLaw p.1.1 p.1.2 ((p.2 : Measure Ω').map g)} =
      {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' |
        ((p.2 : Measure Ω').map g) (CRel p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2)ᶜ = 0} ∩
      {p | ((p.2 : Measure Ω').map g).map (fun x => x.1) = wienerCode} ∩
      ⋂ n, ⋂ k, ⋂ n', ⋂ k', {p : (ℝ × WordData nL nR) × ProbabilityMeasure Ω' | dyad n k ≤ dyad n' k' →
        ((p.2 : Measure Ω').map g).map (fun x => (codeObs (dyad n k) x, cb x (dyad n' k') - cb x (dyad n k))) =
          (((p.2 : Measure Ω').map g).map (codeObs (dyad n k))).prod
            (gaussianReal 0 (dyad n' k' - dyad n k))} := by
    ext p
    simp only [IsEvoLaw, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [e]
  exact (h1.inter h2).inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun n' => MeasurableSet.iInter fun k' => h3 n k n' k')

/-! ### The protected characteristic function -/

theorem measurable_chiC : Measurable chiC := by
  unfold chiC
  exact (measurable_const.div Real.continuous_sqrt.measurable).sub
    (Real.continuous_sqrt.measurable.div_const 2)

/-- The tested mean, jointly measurable in the variance. -/
theorem measurable_meanPJ (ψ : LQGMetric.TestOn upperHalfPlaneOpens) {δ : ℝ} (hδ : 0 < δ) (q : ℝ≥0) :
    Measurable fun r : ℝ × (WordData nL nR × XCode nL nR) => meanP r.1 ψ δ q r.2 := by
  have hS := measurableSet_safeSetP (nL := nL) (nR := nR) ψ hδ q
  have hf := measurable_fwdSafeP (nL := nL) (nR := nR) ψ hδ q
  have hl := measurable_logSafeP (nL := nL) (nR := nR) ψ hδ q
  have hst : Measurable fun r : ℂ × (ℝ × (WordData nL nR × XCode nL nR)) => stWord r.2.2 q :=
    (measurable_stWord q).comp (measurable_snd.comp measurable_snd)
  obtain ⟨E, hE⟩ : ∃ E : ℝ → WordData nL nR → ℂ → ℝ, E = fun κ w => wordExt κ w := ⟨_, rfl⟩
  have hEm : Measurable fun p : (ℝ × WordData nL nR) × ℂ => E p.1.1 p.1.2 p.2 := by
    rw [hE]; exact measurable_wordExtJ
  have hdrop : Measurable fun r : ℂ × (ℝ × (WordData nL nR × XCode nL nR)) => (r.1, r.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hw : Measurable fun r : ℂ × (ℝ × (WordData nL nR × XCode nL nR)) =>
      E r.2.1 (stWord r.2.2 q) (fwdSafe cwP cζP goodP ψ δ q r.1 r.2.2) :=
    hEm.comp (((measurable_fst.comp measurable_snd).prodMk hst).prodMk (hf.comp hdrop))
  have hI : Measurable fun r : ℂ × (ℝ × (WordData nL nR × XCode nL nR)) =>
      (if r.2.2 ∈ safeSet cwP cζP goodP ψ δ q then
        (E r.2.1 (stWord r.2.2 q) (fwdSafe cwP cζP goodP ψ δ q r.1 r.2.2) -
          chiC r.2.1 * (logSafe cwP cζP goodP ψ δ q r.1 r.2.2).im) * ψ r.1 else 0) :=
    Measurable.ite ((measurable_snd.comp measurable_snd) hS)
      ((hw.sub ((measurable_chiC.comp (measurable_fst.comp measurable_snd)).mul
        (Complex.measurable_im.comp (hl.comp hdrop)))).mul
        (ψ.continuous.measurable.comp measurable_fst)) measurable_const
  rw [hE] at hI
  exact measurable_integral_param hI

/-- **The protected characteristic function at a fixed time, restricted to the alive codes, is jointly
measurable in the variance, the word and the code.** -/
theorem measurable_cfAt_indicatorJ {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H)
    (ψ : LQGMetric.TestOn upperHalfPlaneOpens) (hψK : tsupport (ψ : ℂ → ℝ) ⊆ K) (q : ℝ≥0) :
    Measurable fun p : ℝ × (WordData nL nR × XCode nL nR) =>
      if p.2.2 ∈ codeAlive K q then cfAt p.1 cwP (uP p.1) ψ 1 (fun _ => q) p.2 else 0 := by
  have hψH : tsupport (ψ : ℂ → ℝ) ⊆ H := tsupport_subset_H ψ
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδdef
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  set T : ℕ → ℝ × (WordData nL nR × XCode nL nR) → ℂ := fun j p =>
    if p.2.2 ∈ codeAlive K q ∧ p.2 ∈ safeSet cwP cζP goodP ψ (δ j) q then
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((meanP p.1 ψ (δ j) q p.2 : ℝ) : ℂ) -
        ((1 : ℝ) : ℂ) ^ 2 * ((energyK cwP cζP goodP ψ (δ j) q p.2 : ℝ) : ℂ) / 2) else 0 with hT
  have hTm : ∀ j, Measurable (T j) := fun j => by
    have hS := measurableSet_safeSet (𝓖 := fullFilt (WordData nL nR × XCode nL nR)) (G := goodP)
      adaptedBefore_cwP (fun p hp => Good.continuousOn_w hp) measurableSet_goodP hψH (hδ j) q
    have hE := measurable_energyK (𝓖 := fullFilt (WordData nL nR × XCode nL nR)) (G := goodP)
      adaptedBefore_cwP (fun p hp => Good.continuousOn_w hp) measurableSet_goodP hψH (hδ j)
      ψ.continuous.measurable q
    rw [fullFilt_apply] at hS hE
    refine Measurable.ite (((measurable_snd.comp measurable_snd)
      (measurableSet_codeAlive hK hKH q)).inter (measurable_snd hS)) ?_ measurable_const
    have hM := measurable_meanPJ (nL := nL) (nR := nR) ψ (hδ j) q
    have hE' : Measurable fun p : ℝ × (WordData nL nR × XCode nL nR) =>
        energyK cwP cζP goodP ψ (δ j) q p.2 := hE.comp measurable_snd
    fun_prop
  refine measurable_of_tendsto_metrizable hTm (tendsto_pi_nhds.2 fun p => ?_)
  by_cases hp : p.2.2 ∈ codeAlive K q
  · obtain ⟨hg, hq, hal⟩ := hp
    obtain ⟨δ₀, hδ₀, hsafe⟩ := exists_isSafeAt_of_alive hg.continuousOn_w hK hKH hq hal
    obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hδ₀
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hδj : δ j ≤ δ₀ := by
      refine le_trans ?_ hj₀.le
      simp only [hδdef]
      gcongr
    have hmem : p.2 ∈ safeSet cwP cζP goodP ψ (δ j) q :=
      ⟨hg, (hsafe.subset hψK).mono hδj le_rfl le_rfl⟩
    simp only [hT, show p.2.2 ∈ codeAlive K q from ⟨hg, hq, hal⟩, hmem, and_self, ↓reduceIte,
      cfAt_eq_of_mem_safeSet p.1 ψ q hmem]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    simp [hT, hp]


/-! ### The canonical conditions -/

local notation "PL" => (ℝ × WordData nL nR) × ProbabilityMeasure (XCode nL nR × DistOn upperHalfPlaneOpens)

theorem measurable_sampRJ (F : RatBallSet) (q : ℝ≥0) {A : Set (ObsY nL nR)} (hA : MeasurableSet A)
    (j : RatComb) :
    Measurable fun r : PL => sampR r.1.1 F q A j r.1.2 (r.2 : Measure _) := by
  have hc := measurable_cfAt_indicatorJ (nL := nL) (nR := nR) (isCompact_ballsK F.1) F.2 (sampTest F j)
    (tsupport_sampTest_subset F j) q
  have e : ∀ r : (ℝ × WordData nL nR) × (XCode nL nR × DistOn upperHalfPlaneOpens),
      (if r.2.1 ∈ condEv F q A then cfAt r.1.1 cwP (uP r.1.1) (sampTest F j) 1 (fun _ => q) (r.1.2, r.2.1)
        else 0) =
        if r.2.1 ∈ codeObs q ⁻¹' A then
          (if (r.1.2, r.2.1).2 ∈ codeAlive (ballsK F.1) q then
            cfAt r.1.1 cwP (uP r.1.1) (sampTest F j) 1 (fun _ => q) (r.1.2, r.2.1) else 0) else 0 := by
    intro r
    by_cases h1 : r.2.1 ∈ codeObs q ⁻¹' A <;> by_cases h2 : r.2.1 ∈ codeAlive (ballsK F.1) q <;>
      simp [condEv, h1, h2]
  refine (measurable_integral_law (f := fun r : (ℝ × WordData nL nR) × (XCode nL nR × DistOn upperHalfPlaneOpens) =>
    if r.2.1 ∈ condEv F q A then cfAt r.1.1 cwP (uP r.1.1) (sampTest F j) 1 (fun _ => q) (r.1.2, r.2.1)
      else 0) ?_)
  simp_rw [e]
  exact Measurable.ite ((measurable_codeObs q hA).preimage (measurable_fst.comp measurable_snd))
    (hc.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))) measurable_const

theorem measurable_projLJ (F : RatBallSet) (q : ℝ≥0) {A : Set (ObsY nL nR)} (hA : MeasurableSet A)
    (j : RatComb) :
    Measurable fun r : PL => projL r.1.1 F q A j r.1.2 (r.2 : Measure _) := by
  refine Measurable.mul_const ?_ _
  have hG := (projMap_spec F).1
  have hu : Measurable fun r : (ℝ × WordData nL nR) × (XCode nL nR × DistOn upperHalfPlaneOpens) =>
      r.2.2 - meanH (wordExt r.1.1 r.1.2) :=
    measurable_unshiftJ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine measurable_integral_law (f := fun r : (ℝ × WordData nL nR) × (XCode nL nR × DistOn upperHalfPlaneOpens) =>
    if r.2.1 ∈ condEv F q A then Complex.exp (Complex.I *
      ((r.2.2 (ratComb upperHalfPlaneOpens j) - projMap F (r.2.2 - meanH (wordExt r.1.1 r.1.2))
        (ratComb upperHalfPlaneOpens j) : ℝ) : ℂ)) else 0) ?_
  exact Measurable.ite ((measurableSet_condEv F q hA).preimage (measurable_fst.comp measurable_snd))
    (GFF.measurable_exp_I_mul (((measurable_distOn_apply _).comp (measurable_snd.comp measurable_snd)).sub
      ((measurable_distOn_apply _).comp (hG.comp hu)))) measurable_const

/-- **Canonical coupling laws form a measurable set** of (variance, word data, law). -/
theorem measurableSet_canonCondJ :
    MeasurableSet {r : PL | CanonCond r.1.1 r.1.2 (r.2 : Measure _)} := by
  have hc : (insert univ (obsPi nL nR)).Countable := obsPi_spec.1.insert univ
  have h3 : MeasurableSet {r : PL |
      ∀ (F : RatBallSet) (n k : ℕ), ∀ A ∈ insert univ (obsPi nL nR), ∀ j : RatComb,
        sampL F (dyad n k) A j (r.2 : Measure _) = sampR r.1.1 F (dyad n k) A j r.1.2 (r.2 : Measure _)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun F => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      MeasurableSet.biInter hc fun A hA => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((measurable_sampL F _ (measurableSet_obsPi hA) j).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          (measurable_sampRJ F _ (measurableSet_obsPi hA) j)
  have h4 : MeasurableSet {r : PL |
      ∀ (F : RatBallSet) (n k : ℕ), ∀ A ∈ insert univ (obsPi nL nR), ∀ j : RatComb,
        projL r.1.1 F (dyad n k) A j r.1.2 (r.2 : Measure _) = projR F (dyad n k) A j (r.2 : Measure _)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun F => MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      MeasurableSet.biInter hc fun A hA => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (measurable_projLJ F _ (measurableSet_obsPi hA) j)
          ((measurable_projR F _ (measurableSet_obsPi hA) j).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 := measurableSet_isEvoLawJ (nL := nL) (nR := nR)
    (g := (Prod.fst : XCode nL nR × DistOn upperHalfPlaneOpens → XCode nL nR)) measurable_fst
  have hF : Measurable fun r : PL =>
      ((r.2 : ProbabilityMeasure _) : Measure (XCode nL nR × DistOn upperHalfPlaneOpens)).map Prod.snd :=
    (measurable_coe_map measurable_snd).comp measurable_snd
  have hG : Measurable fun r : PL => fieldLawW r.1.1 r.1.2 := measurable_fieldLawWJ.comp measurable_fst
  have h2 := measurableSet_eq_measure hF hG fun _ => inferInstance
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext r
  simp only [CanonCond, mem_ofPred_eq, mem_inter_iff, and_assoc]

end IGBlueprint.Lib.N2_3K
