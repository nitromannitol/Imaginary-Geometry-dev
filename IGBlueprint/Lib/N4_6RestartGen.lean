import IGBlueprint.Lib.N4_6LandingStop
import IGBlueprint.Lib.N15_1Markov
import InteractingSLE.Spec.Sec5.Lemma56Stages

/-! The actual progressive-version restarted stage is generating almost surely
on the event that its cut precedes the lifetime. The conditional kernel gives
this through the Borel generating carrier. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6RestartGen

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6
open IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N15_1M
open Sec5.Markov Sec7 LocalExt

/-- Generating-stage membership for a stage read from its driver is independent
of the word used for the force coordinates. -/
theorem gen_stageOfC_word {Ω : Type} [MeasurableSpace Ω] (w u : Word) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (VL' : Fin u.left.length → ℝ≥0 → Ω → ℝ) (VR' : Fin u.right.length → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (ω : Ω) (hg : stageOfC u W VL' VR' ζ ω ∈ Gen) :
    stageOfC w W VL VR ζ ω ∈ Gen := by
  have hc := StageLaw.continuous_driveOf (w := w) (W := W) (VL := VL) (VR := VR) (ζ := ζ) ω
  refine ⟨⟨⟨hc.1,hc.2,StageLaw.continuous_creg _⟩,hg.1.2.1,hg.1.2.2⟩,hg.2.1,rfl⟩

section Coupled
variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The original frozen drive is good almost surely, including its agreements
with the original driving processes throughout the alive interval. -/
theorem ae_good_stageOfC (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
  have hE := hC.1
  filter_upwards [hE.2.2.2.2,InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hκ] with ω hp hl
  exact StageLaw.mkDrive_good hp fun x hx hT => by
    obtain ⟨a,b,c,hh,-⟩ := hl x hx hT
    exact ⟨a,b,c,hh⟩

/-- At an alive stop the reworded initial data are ordered and the progressive
version of the restart has a generating stage, on the original probability space. -/
theorem ae_pvStage_gen (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0))
    (K : Ω → DrivingHist w.left.length w.right.length) (hKm : Measurable[hT.measurableSpace] K)
    (hK : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω →
      K ω = stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) :
    ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → pvStage w W VL VR ζ T ω ∈ Gen := by
  set v : Ω → Word := fun ω => wordOf (rwData w (drivingState W VL VR (T ω) ω)) with hv
  have hvL : ∀ ω, (v ω).left.length = w.left.length := fun _ => List.length_ofFn
  have hvR : ∀ ω, (v ω).right.length = w.right.length := fun _ => List.length_ofFn
  have hxL : ∀ ω i, (v ω).xL i = VL (Fin.cast (hvL ω) i) (T ω) ω - W (T ω) ω := fun ω i =>
    congrArg Prod.fst (List.get_ofFn _ i)
  have hxR : ∀ ω j, (v ω).xR j = VR (Fin.cast (hvR ω) j) (T ω) ω - W (T ω) ω := fun ω j =>
    congrArg Prod.fst (List.get_ofFn _ j)
  have hρL : ∀ ω i, (v ω).ρL i = w.ρL (Fin.cast (hvL ω) i) := fun ω i => by
    show ((v ω).left.get i).2 = (w.left.get (Fin.cast (hvL ω) i)).2
    rw [show (v ω).left.get i = _ from List.get_ofFn _ i]
    rfl
  have hρR : ∀ ω j, (v ω).ρR j = w.ρR (Fin.cast (hvR ω) j) := fun ω j => by
    show ((v ω).right.get j).2 = (w.right.get (Fin.cast (hvR ω) j)).2
    rw [show (v ω).right.get j = _ from List.get_ofFn _ j]
    rfl
  have hord : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → (v ω).ordered := by
    filter_upwards [ae_good_stageOfC hκ hC] with ω hg ht
    change (wordOf (rwData w (drivingState W VL VR (T ω) ω))).ordered
    rw [← reword_eq_of_good hg ht]
    exact (ready_reword_of_path hg.2.1 ht).1
  have hpath := hC.1.2.2.2.2
  have hfm : Measurable fun ω => restartField κ (h ω,K ω) :=
    (measurable_restartField κ).comp (hC.2.1.prodMk (hKm.mono hT.measurableSpace_le le_rfl))
  let F := {ω : Ω | (T ω : ℝ≥0∞) < ζ ω}
  have hF : MeasurableSet[hT.measurableSpace] F := measurableSet_lt_life hX hT
  let E := Fᶜ ∪ (pvStage w W VL VR ζ T) ⁻¹' Gen
  have hEm : MeasurableSet E := (hT.measurableSpace_le _ hF).compl.union
    (measurableSet_gen.preimage (measurable_pvStage hX T hT))
  have hker : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P hT.measurableSpace ω₀, ω ∈ E := by
    filter_upwards [ae_isCoupledLaw_restart hκ hC hX T hT K hKm hK v hvL hvR hxL hxR hρL hρR,hord,
      Sec7.Aux122Disint.ae_ae_condExpKernel (P := P) hT.measurableSpace_le hpath,
      Sec7.Aux122Disint.ae_ae_condExpKernel_mem (P := P) hT.measurableSpace_le hF.compl]
      with ω₀ hc ho hcont hdead
    by_cases hlt : (T ω₀ : ℝ≥0∞) < ζ ω₀
    · have hμ := hc hlt (ho hlt)
      have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
      have hGm := (measurable_pvStage_of hX T hT (v ω₀)
        (VL' := fun i => VL (Fin.cast (hvL ω₀) i)) (VR' := fun j => VR (Fin.cast (hvR ω₀) j))
        (fun i => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VL hX _))
        (fun j => Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VR hX _))).prodMk hfm
      have hFm : AEMeasurable (fun ω => (stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω,
          restartField κ (h ω,K ω))) (condExpKernel P hT.measurableSpace ω₀) :=
        hGm.aemeasurable.congr (hcont.mono fun ω hp => Prod.ext
        (pvStage_eq_of T (v ω₀) (VL' := fun i => VL (Fin.cast (hvL ω₀) i))
          (VR' := fun j => VR (Fin.cast (hvR ω₀) j)) hp.2.2.2.1 (fun i => hp.2.2.2.2.1 _)
          (fun j => hp.2.2.2.2.2.1 _)) rfl)
      have hg := ae_of_ae_map hFm (ae_gen_of_coupled hμ)
      filter_upwards [hg,hcont] with ω hg hp
      have hg' : stageOfC (v ω₀) (restartDrv W T)
          (fun i => restartMark (VL (Fin.cast (hvL ω₀) i)) W T)
          (fun j => restartMark (VR (Fin.cast (hvR ω₀) j)) W T) (restartLife ζ T) ω ∈ Gen := hg
      rw [← pvStage_eq_of T (v ω₀) (VL' := fun i => VL (Fin.cast (hvL ω₀) i))
        (VR' := fun j => VR (Fin.cast (hvR ω₀) j)) hp.2.2.2.1 (fun i => hp.2.2.2.2.1 _)
        (fun j => hp.2.2.2.2.2.1 _)] at hg'
      exact Or.inr (gen_stageOfC_word w _ _ _ _ _ _ _ _ hg')
    · filter_upwards [hdead hlt] with ω hω
      exact Or.inl hω
  filter_upwards [Sec5.Lemma56Stages.ae_of_ae_condExpKernel hT.measurableSpace_le hEm hker] with ω hω hlt
  exact hω.resolve_left (fun hn => hn hlt)

end Coupled
end IGBlueprint.Lib.N4_6RestartGen
