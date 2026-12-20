import IGBlueprint.Lib.N21_1PairCodeCouple
import IGBlueprint.Lib.N21_1PairBrownianCodeLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

def codeNoise (t : ℝ≥0) (c : PCode) : ℝ := decodeAngle c t-decodeAngle c 0

def codeFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode) where
  seq t := MeasurableSpace.comap (stopAngleCode t) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (stopAngleCode s) inferInstance ≤ MeasurableSpace.comap (stopAngleCode t) inferInstance
    have he : stopAngleCode s=stopAngleCode s ∘ stopAngleCode t := funext fun c => (stopAngleCode_stop s t hst c).symm
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_stopAngleCode s).comap_le
  le' t := (measurable_stopAngleCode t).comap_le

theorem measurable_codeNoise (t : ℝ≥0) : Measurable (codeNoise t) :=
  ((measurable_pi_apply t).comp measurable_decodeAngle).sub ((measurable_pi_apply 0).comp measurable_decodeAngle)

theorem continuous_codeNoise (c : PCode) : Continuous (codeNoise · c) :=
  (continuous_decodeAngle c).sub continuous_const

theorem codeNoise_zero (c : PCode) : codeNoise 0 c=0 := sub_self _

theorem adapted_codeNoise : Adapted codeFiltration codeNoise := by
  intro t
  have h : Measurable[codeFiltration t] (stopAngleCode t) := Measurable.of_comap_le le_rfl
  have he : codeNoise t ∘ stopAngleCode t=codeNoise t := by
    funext c
    have hc : Continuous (fun s => decodeAngle c (min t s)) := (continuous_decodeAngle c).comp (continuous_const.min continuous_id)
    simp only [Function.comp_apply,codeNoise,stopAngleCode,decodeAngle_enc hc,min_self,min_eq_right (zero_le : (0:ℝ≥0) ≤ t)]
  rw [← he]
  exact (measurable_codeNoise t).comp h

/-- The Brownian path law on the canonical code space is a Brownian
experiment with respect to its stopped-code filtration. -/
theorem codeNoise_isFilteredBrownian {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0) :
    IsFilteredBrownianReal codeFiltration codeNoise (P.map (fun ω => enc (B · ω))) := by
  let b (ω : Ω) := enc (B · ω)
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  refine ⟨?_,adapted_codeNoise,?_⟩
  · refine ⟨?_,ae_of_all _ continuous_codeNoise⟩
    constructor
    intro I
    let H (c : PCode) : I → ℝ := I.restrict (codeNoise · c)
    have hH : Measurable H := Measurable.of_eval fun i => measurable_codeNoise i.val
    refine ⟨hH.aemeasurable,?_⟩
    rw [Measure.map_map hH hb]
    have he : H ∘ b=fun ω => I.restrict (B · ω) := by
      funext ω i
      simp [H,b,codeNoise,decodeAngle_enc (hBc ω),hB0 ω]
    rw [he]
    exact (hB.1.hasLaw I).map_eq
  · intro s t hst
    let u (ω : Ω) := enc (fun r => B (min s r) ω)
    let G (c : PCode) := codeNoise t c-codeNoise s c
    have hu : Measurable[F s] u := by
      letI : MeasurableSpace Ω := F s
      exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
        (Measurable.of_eval fun r => (hB.2.1 (min s r)).mono (F.mono (min_le_left _ _)) le_rfl)
    have hG : Measurable G := (measurable_codeNoise t).sub (measurable_codeNoise s)
    have he : stopAngleCode s ∘ b=u := by funext ω; simp [stopAngleCode,b,u,decodeAngle_enc (hBc ω)]
    have hg : G ∘ b=fun ω => B t ω-B s ω := by
      funext ω; simp [G,codeNoise,b,decodeAngle_enc (hBc ω),hB0 ω]
    have hiOriginal : IndepFun (stopAngleCode s ∘ b) (G ∘ b) P := by
      rw [he,hg,IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hB.2.2 s t hst).symm hu.comap_le
    have hi : IndepFun (stopAngleCode s) G (P.map b) := by
      apply (indepFun_iff_measure_inter_preimage_eq_mul).2
      intro A C hA hC
      rw [Measure.map_apply hb (((measurable_stopAngleCode s) hA).inter (hG hC)),
        Measure.map_apply hb ((measurable_stopAngleCode s) hA),Measure.map_apply hb (hG hC)]
      exact hiOriginal.measure_inter_preimage_eq_mul A C hA hC
    exact ((IndepFun_iff_Indep _ _ _).1 hi).symm

end IGBlueprint.Lib.N21_1Pair
