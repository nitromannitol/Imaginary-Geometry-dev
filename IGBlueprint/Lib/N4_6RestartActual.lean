import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6Active

/-! The measurable stopped record is the actual lifted future, active field and
reworded data at every prescribed positive alive stopping time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6RestartActual

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6RestartGen
open Sec5.Markov Sec7 LocalExt

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

/-- The progressive-version restarted driver is the shifted frozen driver. -/
theorem pvStage_driver_eq {T : Ω → ℝ≥0} {ω : Ω}
    (hp : IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hg : StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω)) (ht : (T ω : ℝ≥0∞) < ζ ω) :
    (pvStage w W VL VR ζ T ω).W = fun s => (stageOfC w W VL VR ζ ω).W (T ω+s) -
      (stageOfC w W VL VR ζ ω).W (T ω) := by
  let A := stageOfC w W VL VR ζ ω
  let L := ζ ω - (T ω : ℝ≥0∞)
  let g : ℝ≥0 → ℝ := fun s => A.W (T ω+s)-A.W (T ω)
  have hsum : (T ω : ℝ≥0∞)+L = ζ ω := by dsimp [L]; rw [add_comm,tsub_add_cancel_of_le ht.le]
  have hgc : Continuous g := (hg.1.1.comp (continuous_const.add continuous_id)).sub continuous_const
  have hfr (s : ℝ≥0) (hs : L ≤ s) : g s = g L.toNNReal := by
    have hLf : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs
    have hζf : ζ ω ≠ ⊤ := by
      rw [← hsum]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,hLf⟩
    have hsum' : T ω+L.toNNReal = (ζ ω).toNNReal := by
      apply ENNReal.coe_injective
      rw [ENNReal.coe_add,ENNReal.coe_toNNReal hLf,ENNReal.coe_toNNReal hζf,hsum]
    have hζs : ζ ω ≤ ((T ω+s : ℝ≥0) : ℝ≥0∞) := by rw [← hsum,ENNReal.coe_add]; gcongr
    change A.W (T ω+s)-A.W (T ω) = A.W (T ω+L.toNNReal)-A.W (T ω)
    have hconst : A.W (T ω+s) = A.W (ζ ω).toNNReal := (hg.1.2.2.2 (T ω+s) hζs).1
    rw [hsum',hconst]
  have hfg (s : ℝ≥0) (hs : (s : ℝ≥0∞) < L) : pvW W ζ T W s ω = g s := by
    have hs' : ((T ω+s : ℝ≥0) : ℝ≥0∞) < ζ ω := by
      rw [ENNReal.coe_add,add_comm]
      exact lt_tsub_iff_right.1 hs
    rw [pvW,Sec2.Restart.progVersion_eq hp.2.2.2.1 hs',Sec2.Restart.progVersion_eq hp.2.2.2.1 ht]
    change _ = A.W (T ω+s)-A.W (T ω)
    have he1 : A.W (T ω+s) = W (T ω+s) ω := (hg.2.2 _ hs').1
    have he2 : A.W (T ω) = W (T ω) ω := (hg.2.2 _ ht).1
    rw [he1,he2]
  change StageLaw.frzPath 0 L (fun s => pvW W ζ T W s ω) = g
  exact frzPath_of_frozen hgc hfr (fun _ => by simp [g]) hfg

section Restart
variable [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {h : Ω → HField}

/-- The record from the stopped kernel reads the actual restarted word, lifted
future and active field almost surely on every positive alive stop. -/
theorem restart_identified_with_history (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∃ K : Ω → DrivingHist w.left.length w.right.length, Measurable[hT.measurableSpace] K ∧
    ∃ R : Restart κ w.left.length w.right.length hT.measurableSpace P,
      ∀ᵐ ω ∂P, 0 < T ω → (T ω : ℝ≥0∞) < ζ ω →
        K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω ∧
        (pvStage w W VL VR ζ T ω).generated ∧ Continuous (pvStage w W VL VR ζ T ω).W ∧
        (pvStage w W VL VR ζ T ω).W 0 = 0 ∧
        (pvStage w W VL VR ζ T ω).life = (stageOfC w W VL VR ζ ω).life - T ω ∧
        (∀ s : ℝ≥0, (s : ℝ≥0∞) < (pvStage w W VL VR ζ T ω).life →
          (pvStage w W VL VR ζ T ω).W s = (stageOfC w W VL VR ζ ω).W (T ω+s)-(stageOfC w W VL VR ζ ω).W (T ω)) ∧
        ω ∈ R.F ∧
        R.u ω = (stageOfC w W VL VR ζ ω).reword w (T ω) ∧
        R.Y ω = ((stageOfC w W VL VR ζ ω).liftedFuture (T ω),
          (stageOfC w W VL VR ζ ω).active κ (h ω) (T ω)) := by
  obtain ⟨K,hKm,hK,R,hRF,hRY,hRu⟩ := restart_at hκ hC hX T hT
  let A := stageOfC w W VL VR ζ
  let D := pvStage w W VL VR ζ T
  refine ⟨K,hKm,R,?_⟩
  filter_upwards [ae_stageOfC_gen hκ hw hC,ae_good_stageOfC hκ hC,
    ae_pvStage_gen hκ hC hX T hT K hKm hK,hC.1.2.2.2.2,hK,hRu]
    with ω hA hgood hD hp hKω hu hT0 ht
  have hD' : D ω ∈ Gen := hD ht
  have ha : (A ω).generated := generated_of_mem hA
  have hb : (D ω).generated := generated_of_mem hD'
  have hs := pvStage_driver_eq (T := T) hp hgood ht
  have hpath := N4_6Lifted.liftedFuture_eq ha hb hA.1.1.1 hD'.1.1.1 hA.1.2.1 hD'.1.2.1
    hT0 ht (show (D ω).life = (A ω).life-T ω from rfl) (fun s _ => congrFun hs s)
  have hfield := N4_6Active.restartField_eq_active (T := T) (h ω) hp hgood ht
  refine ⟨hKω ht,hb,hD'.1.1.1,hD'.1.2.1,rfl,fun s _ => congrFun hs s,
    hRF ▸ ht,(hu ht).trans (reword_eq_of_good hgood ht).symm,?_⟩
  rw [hRY]
  change (Curve.ofRaw (PathMeasurable.raw (D ω)),restartField κ (h ω,K ω)) = _
  rw [hKω ht,← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb),← hpath,hfield]

/-- The history-free form used by the original restart graph. -/
theorem restart_identified_at (hκ : 0 < κ) (hw : w.ordered)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∃ R : Restart κ w.left.length w.right.length hT.measurableSpace P,
      ∀ᵐ ω ∂P, 0 < T ω → (T ω : ℝ≥0∞) < ζ ω → ω ∈ R.F ∧
        R.u ω = (stageOfC w W VL VR ζ ω).reword w (T ω) ∧
        R.Y ω = ((stageOfC w W VL VR ζ ω).liftedFuture (T ω),
          (stageOfC w W VL VR ζ ω).active κ (h ω) (T ω)) := by
  obtain ⟨K,hKm,R,hR⟩ := restart_identified_with_history hκ hw hC hX T hT
  refine ⟨R,?_⟩
  filter_upwards [hR] with ω hω ht0 ht
  obtain ⟨-, -, -, -, -, -,hF,hu,hY⟩ := hω ht0 ht
  exact ⟨hF,hu,hY⟩

end Restart
end IGBlueprint.Lib.N4_6RestartActual
