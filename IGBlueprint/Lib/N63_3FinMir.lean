import IGBlueprint.Lib.N63_3FinCnt
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N63_1FinStg
import InteractingSLE.Spec.Sec7.FlowReflectCoupling

/-!
# Node 63.3: the mirror image of the coupling

`coupled_swap`: the reflected stage and the flipped field have the coupled law of the swapped word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflDrive reflStage measurable_reflStage generated_refl reflStage_reflStage)
open IGBlueprint.Lib.N15_3 (len_swap_left len_swap_right xL_swap xR_swap ρL_swap ρR_swap ordered_swap frozen_swap)

theorem flip_refl (h : HField) : N43_3Fin.flip h = InteractingSLE.Sec7.FlowReflect.reflField h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N43_3Fin.flip_apply, InteractingSLE.Sec7.FlowReflect.reflField_apply]
  refine congrArg (fun ψ => -h ψ) (DFunLike.ext _ _ fun z => ?_)
  rw [N43_3Fin.mir_apply, InteractingSLE.Sec7.FlowReflect.reflTest_apply]
  rfl

theorem hull_cast {a : ℝ} {nL nL' nR nR' : ℕ} (hL : nL = nL') (hR : nR = nR')
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (H : InteractingSLE.IsOptionalHullCoupling a xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling a (fun i => xL (Fin.cast hL.symm i))
      (fun i => xR (Fin.cast hR.symm i)) (fun i => ρL (Fin.cast hL.symm i))
      (fun i => ρR (Fin.cast hR.symm i)) P 𝓕 W (fun i => VL (Fin.cast hL.symm i))
      (fun i => VR (Fin.cast hR.symm i)) B ζ h := by
  subst hL hR
  exact H

theorem hull_eq {a : ℝ} {nL nR : ℕ} {xL xL' ρL ρL' : Fin nL → ℝ} {xR xR' ρR ρR' : Fin nR → ℝ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W W' : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ} {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ ζ' : Ω → ℝ≥0∞} {h h' : Ω → HField}
    (h1 : xL = xL') (h2 : xR = xR') (h3 : ρL = ρL') (h4 : ρR = ρR') (h5 : W = W')
    (h6 : VL = VL') (h7 : VR = VR') (h8 : ζ = ζ') (h9 : h = h')
    (H : InteractingSLE.IsOptionalHullCoupling a xL xR ρL ρR P 𝓕 W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling a xL' xR' ρL' ρR' P 𝓕 W' VL' VR' B ζ' h' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact H

/-- The mirror image of a stage with its field. -/
def turnover (p : Stage × HField) : Stage × HField := (reflStage p.1, N43_3Fin.flip p.2)

theorem meas_turnover : Measurable turnover :=
  (measurable_reflStage.comp measurable_fst).prodMk (N43_3Fin.meas_flip.comp measurable_snd)

/-- **The mirror image of the coupling.** -/
theorem coupled_swap {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (coupled k w).map turnover = coupled k w.swap := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hg⟩, hae⟩, hlaw⟩ := N37_3.coupled_spec hk hw
  refine N2_3.isCoupledLaw_unique hk (ordered_swap hw) ⟨e, reflStage ∘ X, N43_3Fin.flip ∘ h, ⟨measurable_reflStage.comp hXm, ⟨F, -B, hP, ?_, ?_⟩, ?_⟩, ?_⟩
    (N37_3.coupled_spec hk (ordered_swap hw))
  · have h2 := hull_cast (len_swap_left w).symm (len_swap_right w).symm (InteractingSLE.Sec7.FlowReflect.IsOptionalHullCoupling.reflect hC)
    refine hull_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h2
    · funext i; rw [xL_swap]
    · funext i; rw [xR_swap]
    · funext i; rw [ρL_swap]
    · funext i; rw [ρR_swap]
    · rfl
    · rfl
    · rfl
    · rfl
    · funext ω; exact (flip_refl _).symm
  · filter_upwards [hae] with ω hω using (generated_refl hω.2).1
  · filter_upwards [hae] with ω hω using ⟨frozen_swap hω.1, generated_refl hω.2⟩
  · refine ⟨meas_turnover.comp_aemeasurable hlaw.1, ?_⟩
    rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable meas_turnover.aemeasurable hlaw.1]
    rfl

theorem swap_swap (w : Word) : w.swap.swap = w := by
  rcases w with ⟨l, r⟩
  simp [Word.swap, List.map_map, Function.comp_def]

end IGBlueprint.Lib.N63_3Fin
