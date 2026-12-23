import IGBlueprint.Lib.N62_6FinRea
import IGBlueprint.Lib.N62_6FinDis
import IGBlueprint.Lib.N62_6FinHld
import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N13_2FinOv
import IGBlueprint.Lib.N40_1FinLaw

/-!
# Node 62.6: held stages read from a field near a corner

`held_of_ac`: if the joint law of the record and of a field is absolutely continuous with respect to the law of the record times a fixed law, then the stage sampled from
this field, with a word and a coordinate which depend on the record, is a held stage. The record is encoded in the probe with the number `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

/-- A code of the records. -/
theorem exists_code : ∃ e : Rec → ℝ, MeasurableEmbedding e := MeasureTheory.exists_measurableEmbedding_real Rec

/-- A code of the condition. -/
theorem given_code {Ω X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {g : X → X'} (hg : MeasurableEmbedding g) {K' : X' → Measure Y} (hK : ∀ x, K' (g x) = K x) :
    Given P (fun ω => g (F ω)) G K' := by
  have e : P.map (fun ω => g (F ω)) = (P.map F).map g := (AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable h.1).symm
  have eK : K' ∘ g = K := funext hK
  refine ⟨hg.measurable.comp_aemeasurable h.1, h.2.1, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [e, hg.aemeasurable_map_iff, eK]; exact h.2.2.1
  · rw [e, hg.ae_map_iff]
    exact h.2.2.2.1.mono fun x hx => (hK x).symm ▸ hx
  · refine (h.2.2.2.2 (g ⁻¹' A) B (hg.measurable hA) hB).trans ?_
    simp only [hK]; rfl

/-- The stage of the record `r` and the field `g`: `w` the word, `q` the probes, `U` the coordinate. -/
def heldAt (k : ℝ) (e : Rec → ℝ) (w : Rec → Word) (q : Rec → ℕ → ℝ) (U : Rec × HField → HField) (p : Rec × HField) : HeldStage :=
  ⟨w p.1, fun n => n.casesOn (e p.1) (q p.1), U p, sampleStage (k, w p.1, U p)⟩

theorem held_of_ac {k : ℝ} (hk : flowing k) {T : Type} [MeasurableSpace T] [StandardBorelSpace T] {M : Measure T} [IsProbabilityMeasure M] {ρ : T → Rec} (hρ : Measurable ρ)
    {γ : T → HField} (hγ : Measurable γ) {ν : Measure HField} [IsProbabilityMeasure ν] (hac : M.map (fun x => (ρ x, γ x)) ≪ (M.map ρ).prod ν)
    {e : Rec → ℝ} (he : MeasurableEmbedding e) {w : Rec → Word} (hw : Measurable w) (hwr : ∀ r, (w r).ready) {q : Rec → ℕ → ℝ} (hq : Measurable q)
    {U : Rec × HField → HField} (hU : Measurable U) (hUl : ∀ r, ν.map (fun g => U (r, g)) = (w r).field k) :
    heldLaw k M fun x => heldAt k e w q U (ρ x, γ x) := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have : IsProbabilityMeasure (M.map ρ) := N13_2Fin.prob_map hρ.aemeasurable
  -- the law of the field given the record
  set J : Kernel Rec HField := condDistrib γ ρ M with hJ
  have hJe : M.map ρ ⊗ₘ J = M.map fun x => (ρ x, γ x) := compProd_map_condDistrib hρ.aemeasurable hγ.aemeasurable
  have hJac : ∀ᵐ r ∂M.map ρ, J r ≪ ν := by
    have h1 : M.map ρ ⊗ₘ J ≪ M.map ρ ⊗ₘ Kernel.const Rec ν := by rw [hJe, Measure.compProd_const]; exact hac
    exact h1.kernel_of_compProd
  have hG : Given M ρ γ J := N37_3Kr.given_of_map_pair (K := J) hρ hγ J.measurable hJe.symm
  -- the stage and its field
  let T₂ : Rec × HField → Stage × HField := fun p => (sampleStage (k, w p.1, U p), U p)
  have hT : Measurable T₂ := (N42_1Fin.sampler.1.comp (measurable_const.prodMk ((hw.comp measurable_fst).prodMk hU))).prodMk hU
  have hG2 := N14_1.given_dependent_output hρ hG hT
  let pr : Rec → ℕ → ℝ := fun r n => n.casesOn (e r) (q r)
  have hpr : Measurable pr := measurable_pi_iff.2 fun n => by
    cases n with
    | zero => exact he.measurable
    | succ n => exact (measurable_pi_apply n).comp hq
  let g : Rec → Word × (ℕ → ℝ) := fun r => (w r, pr r)
  have hg : Measurable g := hw.prodMk hpr
  have hgi : Function.Injective g := fun r r' h => he.injective (congrFun (congrArg Prod.snd h) 0)
  have hge : MeasurableEmbedding g := hg.measurableEmbedding hgi
  let K' : Word × (ℕ → ℝ) → Measure (Stage × HField) := fun b => (J (Function.invFun g b)).map fun y => T₂ (Function.invFun g b, y)
  have hK : ∀ r, (J r).map (fun y => T₂ (r, y)) = K' (g r) := fun r => by
    show _ = (J (Function.invFun g (g r))).map fun y => T₂ (Function.invFun g (g r), y)
    rw [Function.leftInverse_invFun hgi r]
  refine ⟨K', given_code hG2 hge fun r => (hK r).symm, ?_⟩
  have e1 : M.map (fun x => ((heldAt k e w q U (ρ x, γ x)).w, (heldAt k e w q U (ρ x, γ x)).probes)) = (M.map ρ).map g := by
    rw [Measure.map_map hg hρ]; rfl
  rw [e1, hge.ae_map_iff]
  filter_upwards [hJac] with r hr
  refine ⟨hwr r, ?_⟩
  rw [← hK r]
  have hm : Measurable fun y : HField => T₂ (r, y) := hT.comp (measurable_const.prodMk measurable_id)
  have hUr : Measurable fun y : HField => U (r, y) := hU.comp (measurable_const.prodMk measurable_id)
  refine (hr.map hm).trans (Measure.absolutelyContinuous_of_eq ?_)
  have h3 : Measurable fun y : HField => (sampleStage (k, w r, y), y) :=
    (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  show ν.map ((fun y : HField => (sampleStage (k, w r, y), y)) ∘ fun y => U (r, y)) = coupled k (w r)
  rw [← Measure.map_map h3 hUr, hUl r]
  exact N40_1Fin.sample_law hk (hwr r)

end IGBlueprint.Lib.N62_6Fin
