import IGBlueprint.Lib.N5_3FixedPairConditioning
import IGBlueprint.Lib.N5_3IteratedDisintegration

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The actual first-holder kernel and the full two-observation field kernel
can be chosen jointly measurably, with their precise fiber laws. -/
theorem sampled_field_kernel {k b : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hb : -2 < b) {side : Side}
    {F : Curve × HField → Curve} (hF : Measurable F)
    (hFg : Given (paired k w) Prod.fst F (holderDraw k v side b)) :
    ∃ κ : Kernel Curve HField, ∃ η : Kernel (Curve × Curve) HField,
      IsMarkovKernel κ ∧ IsMarkovKernel η ∧
      paired k w = chordal k w ⊗ₘ κ ∧
      (paired k w).map (fun z => ((z.1,F z),z.2)) =
        ((paired k w).map (fun z => (z.1,F z))) ⊗ₘ η ∧
      (∀ c, Given (κ c) (fun H => F (c,H)) id (fun y => η (c,y))) ∧
      (∀ᵐ c ∂chordal k w, (c.Simple ∧ halfChord c) ∧ SideThin side c ∧
        PocketFields k w c (κ c) ∧ (κ c).map (fun H => F (c,H)) = holderDraw k v side b c) := by
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  haveI := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  obtain ⟨K,hK,hP⟩ := (n4_5 k w hk (N5_2.ready_of_legal hw)).2.1
  obtain ⟨κ,hκ,hκK,hκlaw⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have hm := N4_5ZT.paired_fst hk.1 hw.1
  rw [hm] at hκlaw hκK hP
  have hpair : paired k w = chordal k w ⊗ₘ κ := by
    exact Measure.map_id.symm.trans hκlaw
  obtain ⟨η,hη,hηlaw,hηGiven⟩ := iterated_disintegration (chordal k w) κ hF
  have hKκ : K =ᵐ[chordal k w] κ := (show (κ : Curve → Measure HField) =ᵐ[chordal k w] K from hκK).symm
  have hG : Given (paired k w) Prod.fst Prod.snd κ :=
    N20_0.given_kernel_congr hK (hm.symm ▸ hKκ)
  have hF' := given_dependent_output measurable_fst hG hF
  have hEq := given_kernel_unique hF' hFg
  rw [hm] at hEq
  refine ⟨κ,η,hκ,hη,hpair,by rw [hpair]; exact hηlaw,hηGiven,?_⟩
  filter_upwards [ae_ordinary_holder hk hw side,hP,hκK,hEq] with c hc hP he hEq
  exact ⟨hc.1,hc.2,he.symm ▸ hP,hEq⟩

end IGBlueprint.Lib.N5_3
