import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: the kernel of the pair formed by the conditioning variable and the output. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem PairGiven {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Z} {X : Ω → Y}
    {K : Kernel Z Y} [IsMarkovKernel K] (hk : Given P F X K) [Nonempty Y] :
    Given P F (fun ω => (F ω,X ω)) (Kernel.id ×ₖ K) := by

  obtain ⟨κ, hκ, hκK, hmap⟩ := N1_1.map_pair_eq_compProd hk
  have hg : AEMeasurable (fun ω => (F ω, X ω)) P := hk.1.prodMk hk.2.1
  have h1 : P.map (fun ω => (F ω, X ω)) = P.map F ⊗ₘ K :=
    hmap.trans (Measure.compProd_congr hκK)
  refine N21_2.given_of_compProd_ae hk.1 hg (Kernel.id ×ₖ K) ?_
  have hd : Measurable (fun p : Z × Y => (p.1, p)) := measurable_fst.prodMk measurable_id
  have h2 : P.map (fun ω => (F ω, (F ω, X ω))) =
      (P.map (fun ω => (F ω, X ω))).map (fun p => (p.1, p)) :=
    (AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hg).symm
  rw [h2, h1]
  ext s hs
  rw [Measure.map_apply hd hs, Measure.compProd_apply (hd hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  rw [Kernel.id_prod_apply' _ _ (measurable_prodMk_left hs)]
  rfl

end IGBlueprint.Lib.N27_1
