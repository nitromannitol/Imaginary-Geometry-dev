import IGBlueprint.Walk
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling

/-! A jointly Borel stage reader for every ordinary ready word. The conditional
kernel of the coupled law reads the countable stage code from the field; the
continuous stage decoding is independent of both parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace IGBlueprint.Lib.N42_1Sampler

open IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N2_3Graph

/-- One field-to-stage Borel map works in each admissible coupling, including
for deterministic parameters of zero probability under any chosen prior. -/
theorem exists_sampler : ∃ S : ℝ × Word × HField → Stage, Sampler S := by
  let D : Set (ℝ × Word) := {p | 0 < p.1 ∧ p.2.ordered}
  obtain ⟨L, hL, hLe⟩ := N2_3KK.exists_coupled_kernel
  have hK : ProbKernelOn D (fun p => coupled p.1 p.2) :=
    ⟨⟨L, hL, fun p hp => hLe p.1 p.2 hp.1 hp.2⟩,
      fun p hp => N2_3KK.isProbabilityMeasure_coupled hp.1 hp.2⟩
  let : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  have hFm : Measurable (Function.uncurry
      (fun (_ : ℝ × Word) (x : Stage × HField) => x.2)) :=
    measurable_snd.comp measurable_snd
  have hGm : Measurable (Function.uncurry
      (fun (_ : ℝ × Word) (x : Stage × HField) => x.1)) :=
    measurable_fst.comp measurable_snd
  obtain ⟨G, hG, hGe⟩ := exists_uniform_graph_decode (Θ := ℝ × Word)
    (R := Stage × HField) (Y := HField) (Z := Stage) (C := StageCode)
    (F := fun _ x => x.2) (G := fun _ x => x.1) hK hFm
    (c := code) measurable_code
    (measurable_code.comp hGm) (d := fun p => decode p.2)
    (measurable_decode.comp measurable_snd) (fun p hp => ae_decode_coupled hp.1 hp.2)
  refine ⟨fun p => G ((p.1,p.2.1),p.2.2),
    hG.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)), ?_⟩
  intro k hk w hw
  exact hGe (k,w) (show (k,w) ∈ D from ⟨hk.1,hw.1⟩)
    (N4_1Stage.recovers_stage_of hk.1 hw.1 (N4_1.coupled_spec hk.1 hw.1))

/-- The sampler selected in the frozen walk definition satisfies its specification. -/
theorem sampler_sampleStage : Sampler sampleStage := Classical.epsilon_spec exists_sampler

/-- Sampling a stage from its actual boundary field reproduces the joint
coupled law, with the field retained as the second coordinate. -/
theorem sampler_pair_law {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun h => (sampleStage (k,w,h),h)) = coupled k w := by
  have hm : Measurable (fun h : HField => (sampleStage (k,w,h),h)) :=
    (sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))).prodMk measurable_id
  rw [← N4_1.coupled_snd' hk.1 hw.1, Measure.map_map hm measurable_snd]
  have he : (fun h => (sampleStage (k,w,h),h)) ∘ Prod.snd =ᵐ[coupled k w]
      (id : Stage × HField → Stage × HField) := by
    filter_upwards [sampler_sampleStage.2 k hk w hw] with a ha
    exact Prod.ext ha rfl
  rw [Measure.map_congr he, Measure.map_id]

/-- At a random launch whose prior observation fixes the current word, the
actual sampled stage and retained field have the coupled conditional law. -/
theorem sampler_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {H : Ω → HField}
    {w : X → Word} (hw : Measurable w) {k : ℝ} (hk : ordinary k)
    (hReady : ∀ᵐ x ∂P.map F, (w x).ready)
    (h : Given P F H (fun x => (w x).field k)) :
    Given P F (fun ω => (sampleStage (k,w (F ω),H ω),H ω))
      (fun x => coupled k (w x)) := by
  obtain ⟨κ, hκ, hκe, hpair⟩ := N1_1.map_pair_eq_compProd h
  letI := hκ
  let T : X × HField → Stage × HField := fun p => (sampleStage (k,w p.1,p.2),p.2)
  have hT : Measurable T :=
    (sampler_sampleStage.1.comp (measurable_const.prodMk
      ((hw.comp measurable_fst).prodMk measurable_snd))).prodMk measurable_snd
  let L : Kernel X (Stage × HField) :=
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ κ) T
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hT
  have hL (x : X) : L x = (κ x).map (fun y => T (x,y)) := by
    rw [show L = Kernel.map (Kernel.deterministic id measurable_id ×ₖ κ) T from rfl,
      Kernel.map_apply _ hT, Kernel.prod_apply, Kernel.deterministic_apply,
      Measure.dirac_prod, Measure.map_map hT measurable_prodMk_left]
    rfl
  let U : X × HField → X × (Stage × HField) := fun p => (p.1,T p)
  have hU : Measurable U := measurable_fst.prodMk hT
  have hmap : P.map (fun ω => (F ω,T (F ω,H ω))) = (P.map F) ⊗ₘ L := by
    have h1 : P.map (fun ω => (F ω,T (F ω,H ω))) =
        (P.map (fun ω => (F ω,H ω))).map U :=
      (AEMeasurable.map_map_of_aemeasurable hU.aemeasurable (h.1.prodMk h.2.1)).symm
    rw [h1,hpair]
    ext S hS
    rw [Measure.map_apply hU hS, Measure.compProd_apply (hS.preimage hU),
      Measure.compProd_apply hS]
    apply lintegral_congr
    intro x
    have hTx : Measurable (fun y : HField => T (x,y)) := hT.comp measurable_prodMk_left
    have hSx : MeasurableSet ((Prod.mk x : Stage × HField → X × (Stage × HField)) ⁻¹' S) :=
      hS.preimage measurable_prodMk_left
    rw [hL x, Measure.map_apply hTx hSx]
    rfl
  have hL' : ∀ᵐ x ∂P.map F, L x = coupled k (w x) := by
    filter_upwards [hκe,hReady] with x hx hr
    rw [hL x,hx]
    exact sampler_pair_law hk hr
  exact N20_0.given_kernel_congr
    (N21_2.given_of_compProd_ae h.1 (hT.comp_aemeasurable (h.1.prodMk h.2.1)) L hmap) hL'

end IGBlueprint.Lib.N42_1Sampler

#print axioms IGBlueprint.Lib.N42_1Sampler.exists_sampler
#print axioms IGBlueprint.Lib.N42_1Sampler.sampler_sampleStage

#print axioms IGBlueprint.Lib.N42_1Sampler.sampler_pair_law

#print axioms IGBlueprint.Lib.N42_1Sampler.sampler_given
