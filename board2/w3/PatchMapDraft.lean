import IGBlueprint.Lib.N5_3PairSlitRecovery
import IGBlueprint.Lib.N5_3MatchedPairWindow
import IGBlueprint.Lib.N5_3IteratedDisintegration

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Mapping a conditional experiment and its observation through a measurable
change of observation is the corresponding mapped conditional kernel. -/
theorem compProd_map_observation {X Y Z T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    (e : X ≃ᵐ Y) {F : X × Z → T} (hF : Measurable F) :
    (μ ⊗ₘ κ).map (fun z => (e z.1,F z)) =
      μ.map e ⊗ₘ ((dependentReadKernel κ F).fst.comap e.symm e.symm.measurable) := by
  let K := (dependentReadKernel κ F).fst
  letI : IsMarkovKernel (dependentReadKernel κ F) := dependentReadKernel_markov κ hF
  have hK (x : X) : K x = (κ x).map (fun z => F (x,z)) := by
    rw [K,Kernel.fst_apply,dependentReadKernel_apply κ hF,Measure.map_map measurable_fst
      ((hF.prodMk measurable_snd).comp measurable_prodMk_left)]
    rfl
  let E : X × Z → Y × T := fun z => (e z.1,F z)
  have hE : Measurable E := (e.measurable.comp measurable_fst).prodMk hF
  ext A hA
  rw [Measure.map_apply hE hA,Measure.compProd_apply (hE hA),Measure.compProd_apply hA]
  let B (y : Y) := (K.comap e.symm e.symm.measurable) y ((Prod.mk y) ⁻¹' A)
  have hB : Measurable B := (K.comap e.symm e.symm.measurable).measurable_kernel_prodMk_left hA
  rw [lintegral_map hB e.measurable]
  refine lintegral_congr fun x => ?_
  change κ x ((Prod.mk x) ⁻¹' (E ⁻¹' A)) = K (e.symm (e x)) ((Prod.mk (e x)) ⁻¹' A)
  rw [e.symm_apply_apply,hK,Measure.map_apply (hF.comp measurable_prodMk_left) (measurable_prodMk_left hA)]
  rfl

/-- A patch on a fixed observed pair is the restricted field on the
complement, with this domain included as an observed constant. -/
theorem pairPatch_fixed_law {c y : Curve} {P Q : Measure HField}
    (h : P.map (restrictField (pairWindow c y)) = Q.map (restrictField (pairWindow c y))) :
    P.map (fun H => pairPatch (c,y,H)) = Q.map (fun H => pairPatch (c,y,H)) := by
  let W := pairWindow c y
  have hW : W ≤ hWin := by intro z hz; change z ∈ points W at hz; rw [points_pairWindow] at hz; exact hz.1
  let J : Fld W → Patch := fun H => ⟨W,H⟩
  have hJ : Measurable J := by
    apply N2_3.measurable_patch_iff.2
    refine ⟨measurable_const,fun φ => ?_⟩
    by_cases hφ : tsupport φ ⊆ points W
    · simpa only [J,Patch.read,if_pos hφ] using (LQGMetric.measurable_distOn_apply (asTest W φ))
    · simp only [J,Patch.read,if_neg hφ]; exact measurable_const
  change P.map (J ∘ restrictField W) = Q.map (J ∘ restrictField W)
  rw [←Measure.map_map hJ (N25_2.measurable_restrictField hW),
    ←Measure.map_map hJ (N25_2.measurable_restrictField hW),h]

end IGBlueprint.Lib.N5_3
