import IGBlueprint.Lib.PrintedP4BdryTipCap
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N6_4InteriorPiece

/-!
# The germ at a stopping time of the line's own driving filtration

A line of a ready word is restarted at a stopping time of its driving filtration. When the tip is off
the real line, the restarted word has no weight at the opening, so the germ of the future is read by
the cap graph of the bare word.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6

variable {k : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **The germ holds at a stopping time of the line at which the tip is off the real line.** -/
theorem ae_germ_at_stop (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) (T : Ω → ℝ≥0)
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → (stageOfC w W VL VR ζ ω).η (T ω) ∈ QuantumZipper.H →
      ((stageOfC w W VL VR ζ ω).liftedFuture (T ω),
        (stageOfC w W VL VR ζ ω).active k (h ω) (T ω)) ∈ germSet k := by
  obtain ⟨R, hR⟩ := N4_6RestartActual.restart_identified_at hk hw hC hX T hT
  have hE := ae_class_of_restarts hk (ι := Unit) (fun _ => R) (measurableSet_germSet hk)
    (Cl := fun u => u.ready ∧ ∀ s, u.cum s 0 = 0)
    (fun u hu => ⟨hu.1.1, ae_germSet hk hu.1 hu.2⟩)
  filter_upwards [hE, hR, N4_6LandingStop.ae_stageOfC_gen hk hw hC,
    N4_6RestartGen.ae_good_stageOfC hk hC] with ω h1 h2 hgen hgood hlt hH
  have hg := N4_6Gen.generated_of_mem hgen
  have h0 : 0 < T ω := by
    refine pos_iff_ne_zero.2 fun hn => ?_
    rw [hn, hg.1.1] at hH
    simp [QuantumZipper.H] at hH
  obtain ⟨hF, hu, hY⟩ := h2 h0 hlt
  have h3 := h1 () hF (by
    rw [hu]
    exact ⟨N15_1M.ready_reword_of_path hgood.2.1 hlt,
      fun s => N6_4.interior_cum_zero hg hgood.2.1 hlt hH s⟩)
  rwa [hY] at h3

end IGBlueprint.PrintedIV.BdryTip
