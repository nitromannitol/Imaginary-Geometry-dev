import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! The measured sample exhaustion permits replacing the full tested
discrepancy by its bounded spatial clip in the actual block sums. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : Measure Z} [IsFiniteMeasure Q]
    {X : ℝ≥0 → Ω → ℝ} {g : Ω × Z → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
theorem ambient_tested_clip_time_eq
    (hgm : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2))
    {L : ℝ} (hL : 0≤L) (φ : Z → ℝ) (hφ : Measurable φ) :
    ∀ᵐ ω ∂P.restrict (ambientCoeffEvent Q g L), ∀ᵐ u ∂volume.restrict (Ioi 0),
      (∫ z,ambientClip L (g (ω,z) u)*φ z ∂Q)=∫ z,g (ω,z) u*φ z ∂Q := by
  let ν := P.restrict (ambientCoeffEvent Q g L)
  have hclip := ambientCoeffEvent_ae_clip (P:=P) (Q:=Q) hgm L
  have hEq : MeasurableSet {p : (Z × Ω) × ℝ | ambientClip L (g (p.1.2,p.1.1) p.2)=g (p.1.2,p.1.1) p.2} :=
    measurableSet_eq_fun ((ambientClip_continuous L).measurable.comp
      (hgm.comp (by fun_prop : Measurable (fun p : (Z × Ω) × ℝ => (p.1.2,p.1.1,p.2)))))
      (hgm.comp (by fun_prop : Measurable (fun p : (Z × Ω) × ℝ => (p.1.2,p.1.1,p.2))))
  have h1 : ∀ᵐ p ∂Q.prod (ν.prod (volume.restrict (Ioi 0))),
      ambientClip L (g (p.2.1,p.1) p.2.2)=g (p.2.1,p.1) p.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hclip] with z hz
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((ambientClip_continuous L).measurable.comp (hgm.comp
          (by fun_prop : Measurable (fun p : Ω × ℝ => (p.1,z,p.2)))))
        (hgm.comp (by fun_prop : Measurable (fun p : Ω × ℝ => (p.1,z,p.2)))))).2 hz
    · exact hEq.preimage (by fun_prop : Measurable (fun p : Z × (Ω × ℝ) => ((p.1,p.2.1),p.2.2)))
  have hswap := (Measure.measurePreserving_swap (μ:=ν.prod (volume.restrict (Ioi (0:ℝ)))) (ν:=Q)).quasiMeasurePreserving
  have h2 := hswap.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h2)] with ω hω
  filter_upwards [hω] with u hu
  exact integral_congr_ae (hu.mono fun z hz => congrArg (fun v => v*φ z) hz)

theorem ambient_tested_clip_sum (hgm : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2))
    {L : ℝ} (hL : 0≤L) (φ : Z → ℝ) (hφ : Measurable φ) (n : ℕ) :
    predSum X (fun ω u => ∫ z,ambientClip L (g (ω,z) u)*φ z ∂Q) n =ᵐ[P.restrict (ambientCoeffEvent Q g L)]
    predSum X (fun ω u => ∫ z,g (ω,z) u*φ z ∂Q) n := by
  filter_upwards [ambient_tested_clip_time_eq (P:=P) (Q:=Q) hgm hL φ hφ] with ω hω
  exact ambient_predSum_congr_ae_time (g:=fun ω u => ∫ z,ambientClip L (g (ω,z) u)*φ z ∂Q)
    (h:=fun ω u => ∫ z,g (ω,z) u*φ z ∂Q) ω hω n

end IGBlueprint.Lib.N4_1
