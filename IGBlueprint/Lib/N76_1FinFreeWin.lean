import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinWinRestrict
import QuantumZipper.Proofs.Zipper.SWCoreWinRArea
import QuantumZipper.Proofs.Zipper.AreaWinMkFinal
import QuantumZipper.Proofs.Zipper.BdryWinMkFinal
import QuantumZipper.Proofs.LQG.WedgeCanonical
import QuantumZipper.Proofs.LQG.PositivityArea
import QuantumZipper.Proofs.LQG.AtomlessUncond
import QuantumZipper.Proofs.LQG.AllOffsets

/-!
# Node 76.1: the window property of the free field on the half-plane

The circle averages of the free boundary field of the public library (`QuantumZipper`) have the window
property on the half-plane (area) and on the line (length).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore QuantumZipper QuantumZipper.E6 QuantumZipper.SWCore
  QuantumZipper.GoodSample QuantumZipper.F1

theorem goodRad_one (n : ℕ) : goodRad (n, 1) = ((2 : ℝ) ^ n)⁻¹ := by
  simp [goodRad, radius]

theorem tendsto_goodRad_one : Tendsto (fun n : ℕ => ((n, 1) : ℕ × ℝ)) atTop goodFilter :=
  tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => by norm_num))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → FieldSample}

/-- Area, on the half-plane. -/
theorem ae_free_area (hX : IsFreeGFFModConstH X P) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᵐ ω ∂P, HasWindowProperty volume H γ (γ ^ 2 / 2) (swC γ) (swC' γ)
      (fun z r => evalReg (X ω) (foldedCircle z r)) (qAreaMeasure γ (X ω)) := by
  filter_upwards [freeWindowStmt_of_splitR hγ hγ2 (swWindowSplitStmtR_holds hγ hγ2) P X hX,
    RegSample.ae_isRegularSample hX, AreaOffsets.ae_hasAreaLimit hX hγ hγ2,
    WedgeCan.ae_sphere_null_uncond hX hγ hγ2, PositivityArea.ae_forall_pos_qAreaMeasure hX hγ hγ2]
    with ω hW hreg hA h0 hp
  obtain ⟨F, hF⟩ := hreg
  have hc : ContinuousOn (fun p : ℂ × ℝ => evalReg (X ω) (foldedCircle p.1 p.2)) (H ×ˢ Ioi 0) :=
    (hF.1.mono (prod_mono H_subset_Hbar Subset.rfl)).congr fun p hp =>
      hF.evalReg_fc_of_mem (H_subset_Hbar hp.1) hp.2
  refine ⟨hc, ⟨hA.1, fun K hK hKc => hA.2.1 K hKc hK, fun K hK hKc => Eventually.of_forall fun n =>
    qMeasure_compact_lt_top isOpen_H hc hKc hK (by positivity), fun f hf hfc hfH => ?_⟩,
    ⟨fun z => ?_, fun B hB hBo hBn => hp B hBo hB hBn⟩, fun N hN f hf hfc hfH hf0 => ?_⟩
  · refine ((hA.2.2 f hf hfc hfH).comp tendsto_goodRad_one).congr fun n => ?_
    simp only [Function.comp_apply, goodRad_one]
    rfl
  · by_cases hz : z ∈ H
    · refine measure_mono_null (singleton_subset_iff.2 ?_) (h0 ‖z‖)
      exact ⟨by simp, hz⟩
    · exact measure_mono_null (singleton_subset_iff.2 hz) hA.1
  · exact hW N hN f hf hfc hfH hf0

/-- Length, on the line. -/
theorem ae_free_line (hX : IsFreeGFFModConstH X P) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᵐ ω ∂P, HasWindowProperty volume univ (γ / 2) (γ ^ 2 / 4) (swC (γ / √2)) (swC' (γ / √2))
      (fun (x : ℝ) r => evalReg (X ω) (foldedCircle (x : ℂ) r)) (qBoundaryMeasure γ (X ω)) := by
  filter_upwards [ae_bWindowLimits_of_splitR hγ hγ2 (swBdryWindowSplitStmtR_holds hγ hγ2) hX,
    RegSample.ae_isRegularSample hX, AllOffsets.ae_hasBdryLimit hX hγ hγ2,
    AtomlessUncond.ae_noAtoms_free' hX hγ hγ2, Positivity.ae_forall_pos_qBoundaryMeasure hX hγ hγ2]
    with ω hW hreg hA h0 hp
  obtain ⟨F, hF⟩ := hreg
  have hre : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => by simp [Hbar]
  have hc : ContinuousOn (fun p : ℝ × ℝ => evalReg (X ω) (foldedCircle (p.1 : ℂ) p.2))
      (univ ×ˢ Ioi 0) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => F ((p.1 : ℂ), p.2)) (univ ×ˢ Ioi 0) :=
      hF.1.comp ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        continuous_snd).continuousOn fun p hp => ⟨hre p.1, hp.2⟩
    exact h1.congr fun p hp => hF.evalReg_fc_of_mem (hre p.1) hp.2
  have hfin : ∀ K : Set ℝ, IsCompact K → qBoundaryMeasure γ (X ω) K < ⊤ := fun K hK =>
    have := hA.1
    hK.measure_lt_top
  refine ⟨hc, ⟨by simp, fun K _ hKc => hfin K hKc, fun K hK hKc => Eventually.of_forall fun n =>
    qMeasure_compact_lt_top isOpen_univ hc hKc hK (by positivity), fun f hf hfc _ => ?_⟩,
    ⟨fun z => measure_singleton z, fun B _ hBo hBn => hp B (by rwa [hBo.interior_eq])⟩,
    fun N hN f hf hfc _ hf0 => ?_⟩
  · refine ((hA.2 f hf hfc).comp tendsto_goodRad_one).congr fun n => ?_
    simp only [Function.comp_apply, goodRad_one, qMeasure, Measure.restrict_univ]
    unfold bdryR weight qDens bdryDens
    rfl
  · simp only [Measure.restrict_univ]
    exact hW N hN f hf hfc hf0

end IGBlueprint.Lib.N76_1Fin
