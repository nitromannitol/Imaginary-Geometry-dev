import IGBlueprint.Lib.N21_1DiskRestartMeanAt
import IGBlueprint.Lib.N21_1DiskRestartFixedTail
import IGBlueprint.Lib.N21_1DiskRestartParamConv
import IGBlueprint.Lib.N21_1DiskRestartParamFiber
import IGBlueprint.Lib.N21_1DiskCommonSealed

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Restart
open QuantumZipper.StrongMarkov
open LQGMetric

/-- The measurable word parameters and actual continued radial path at a live stop. -/
theorem diskRestart_observations {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q b : ℝ} (hq : 0<q) {a : CircleWord} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {T : Ω → ℝ≥0} (hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0))) :
    let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
    let H (ω : Ω) := (X ω).record a (T ω)
    let R (ω : Ω) := (X ω).rest (T ω)
    MeasurableSet E ∧ Measurable H ∧ Measurable R ∧
      Given (P.restrict E) H R (fun x => radial q (b/Real.sqrt q) x.2.2) ∧
      ∀ᵐ x ∂(P.restrict E).map H,x.2.2.ordered ∧ x.2.2.data.length=a.data.length := by
  dsimp only
  let G := filt F P
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  let H (ω : Ω) := (X ω).record a (T ω)
  let R (ω : Ω) := (X ω).rest (T ω)
  have hTm := measurable_of_isStoppingTime hT
  have hE : MeasurableSet E := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hTm) (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
  have had : Adapted G (fun t ω => (X ω).past t) := fun t => (hs.2.2.2.1 t).mono (Ito.le_usualAugmentation F P t) le_rfl
  have hHm := (measurable_record_atStop hT had hc a).mono ((restartFiltration G T hT).le 0) le_rfl
  have hRa := adapted_radial_rest_atStop hT had hc
  have hRc (ω : Ω) : Continuous (R ω).W ∧ ∀ i,Continuous ((R ω).V i) :=
    ⟨(hc ω).1.comp (continuous_const.add continuous_id),fun i => ((hc ω).2 i).comp (continuous_const.add continuous_id)⟩
  obtain ⟨hRw,hRv⟩ := radial_adapted_coordinates hRa
  have hRm : Measurable R := measurable_radial_of_frozen_coordinates
    (fun t => (hRw t).mono ((restartFiltration G T hT).le t) le_rfl) (fun i t => (hRv i t).mono ((restartFiltration G T hT).le t) le_rfl)
    ((IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1).sub (measurable_coe_nnreal_ennreal.comp hTm)) hRc
  have hGiven := given_radial_atStop hq (Ito.isFilteredBrownianReal_usualAugmentation hs.2.2.1) hBc hs.2.1 had hc hs.2.2.2.2 hT
  refine ⟨hE,hHm,hRm,hGiven,?_⟩
  let N := a.data.length
  have hm : MeasurableSet {x : Rec | x.2.2.ordered ∧ x.2.2.data.length=N} := by
    have he : {x : Rec | x.2.2.ordered ∧ x.2.2.data.length=N} =
        {x | (paramWord N (readParamWord N x.2.2)).ordered} ∩ {x | x.2.2.data.length=N} := by
      ext x; simp only [mem_setOf_eq,mem_inter_iff]
      constructor <;> rintro ⟨h₁,h₂⟩
      · exact ⟨(paramWord_read N h₂).symm ▸ h₁,h₂⟩
      · exact ⟨paramWord_read N h₂ ▸ h₁,h₂⟩
    rw [he]
    exact (((measurable_readParamWord N).comp measurable_snd.snd) (measurableSet_paramOrdered N)).inter
      (measurableSet_eq_fun (measurable_wordLength.comp measurable_snd.snd) measurable_const)
  apply (ae_map_iff hHm.aemeasurable hm).2
  filter_upwards [ae_restrict_of_ae (s := E) hs.2.2.2.2,ae_restrict_mem hE] with ω hsol hLive
  exact ⟨(hsol.2 (T ω) hLive.le).1,cutWord_length (X ω) a (T ω)⟩


end IGBlueprint.Lib.N21_1Pair
