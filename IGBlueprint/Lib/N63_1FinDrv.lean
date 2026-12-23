import IGBlueprint.Lib.N63_1FinRun
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N47_2FinWalFix

/-!
# Node 63.1: the second piece of a boundary walk as a function of the field

`driver_pair'`: the path of a flow-line driver of angle `θ`, with its shifted field, has the law `paired`.
`field_eq`: the shifted field of the piece which a boundary walk launches at the mark `y` is the shifted field seen from `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open IGBlueprint.Lib.N16_1Fin (Nice driver_path)
open IGBlueprint.Lib.N17_1Fin (markChart)
open IGBlueprint (jointGraph)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The path of a flow-line driver of any angle with its field.** -/
theorem driver_pair' {κ θ : ℝ} (hκ : 0 < κ) {b : ℝ → ℝ} {J : Finset ℝ}
    {h : Ω → HField} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLineDriver κ b J θ P h W ζ) (hl : ((Steps.mk b J).word κ 0 θ).legal) :
    ∃ h' : Ω → HField, (∀ ω, IsTranslateAddConst 0 (θ * chiC κ) (h ω) (h' ω)) ∧
      HasLawOn P (fun ω => (drvPath (fun t => W t ω) (ζ ω), h' ω)) (paired κ ((Steps.mk b J).word κ 0 θ)) := by
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hκ hF
  have hline : IsFlowLine κ b J 0 θ P h (Theorem14.GW2aSingle.chosenTrace W ζ) ζ := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, W, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  have hm := N7_1L.aemeasurable_ct (b := ⟨b, J⟩) hκ hl hline
  simp only [N7_1L.map_translate_zero] at hm
  have hX : BoundaryLine κ (Steps.mk b J) 0 θ P h
      (fun ω => completedTrace (Theorem14.GW2aSingle.chosenTrace W ζ ω) (ζ ω)) :=
    ⟨hm, _, ζ, hline, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨h', ht, hp⟩ := N5_2.pathOf_boundary' hκ hl hX
  refine ⟨h', ht, ?_⟩
  unfold PathOf at hp
  have hae : (fun ω => ((completedTrace (Theorem14.GW2aSingle.chosenTrace W ζ ω) (ζ ω)).map (translate (-((0 : ℝ) : ℂ))), h' ω)) =ᵐ[P]
      fun ω => (drvPath (fun t => W t ω) (ζ ω), h' ω) := by
    filter_upwards [hγ, (driver_path hκ hF hl).2.2] with ω h1 h2
    obtain ⟨h3, a, ha, haW, hap⟩ := h2
    refine Prod.ext ?_ rfl
    show (completedTrace _ _).map _ = drvPath _ _
    rw [N7_1L.map_translate_zero, hap, h3]
    refine N33_1FinBd.path_of_trace ha ?_
    rw [haW, ← h3]
    exact h1.1
  exact ⟨hp.1.congr hae, (Measure.map_congr hae).symm.trans hp.2⟩

theorem mass_push (y : ℝ) (φ : HTest) : mass (Chart.pushTest (Exist.isConformal_shiftChart y) φ) = mass φ := by
  show ∫ z, Chart.pushTest (Exist.isConformal_shiftChart y) φ z = ∫ z, φ z
  simp only [Exist.pushTest_shiftChart_apply]
  exact integral_sub_right_eq_self (fun z => φ z) (y : ℂ)

/-- The field of the piece. -/
theorem field_eq {y c : ℝ} {h h' : HField} (H : IsTranslateAddConst 0 c (Exist.flowField y 0 h) h') :
    h' = moveField hWin y 0 (shift h c) := by
  rw [N47_2Fin.moveField_eq]
  refine N25_2.fld_ext fun φ => ?_
  rw [H φ φ fun z => by simp, Exist.flowField_apply, Exist.flowField_apply, N25_2Pin.shift_apply, mass_push]
  show _ + c * mass φ = _
  ring

end IGBlueprint.Lib.N63_1Fin
