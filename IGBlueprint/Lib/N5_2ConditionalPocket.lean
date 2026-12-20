import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N1_1Cond
import Mathlib.Probability.Kernel.Disintegration.Unique

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- Condition once on the actual holder. Its canonical kernel has the
full eligible-pocket field law, and any joint almost-sure property of
the original coupling remains almost sure in that kernel. -/
theorem conditional_holder {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) [IsProbabilityMeasure (paired k w)]
    {R : Curve → HField → Prop} (hR : ∀ᵐ p ∂paired k w,R p.1 p.2) :
    ∀ᵐ c ∂(paired k w).map Prod.fst,
      PocketFields k w c ((paired k w).condKernel c) ∧ ∀ᵐ H ∂(paired k w).condKernel c,R c H := by
  let P := paired k w
  haveI : IsProbabilityMeasure P := N4_5K.isProb_paired hk hw
  obtain ⟨K,hK,hPocket⟩ := N4_5ConditionalAll.C2 hk hw
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have he : P=P.fst ⊗ₘ κ := by
    have he' : (fun z : Curve×HField=>(z.1,z.2))=id := by funext z; rfl
    rw [he',Measure.map_id] at hκlaw
    exact hκlaw
  have hκeq := eq_condKernel_of_measure_eq_compProd κ he
  have hEq : K=ᵐ[P.map Prod.fst] P.condKernel := by
    filter_upwards [hκK,hκeq] with c hK hκ
    exact hK.symm.trans hκ
  have hR' : ∀ᵐ c ∂P.map Prod.fst,∀ᵐ H ∂P.condKernel c,R c H := by
    have h : ∀ᵐ p ∂P.fst ⊗ₘ P.condKernel,R p.1 p.2 := by
      rw [P.disintegrate P.condKernel]
      exact hR
    exact Measure.ae_ae_of_ae_compProd h
  filter_upwards [hEq,hPocket,hR'] with c hEq hP hR
  exact ⟨hEq ▸ hP,hR⟩

end IGBlueprint.Lib.N5_2
