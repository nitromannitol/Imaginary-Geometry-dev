import MoT.Sk16Join
import MoT.Anc_4_text
import MoT.Anc_4_text2
import MoT.Anc_4_text3
import MoT.Anc_3_1
import MoT.GEN
import IGBlueprint.S76WeldingData
import IGBlueprint.S04Path

/-!
# The constants and laws of Section 76 in the terms of `MoT`

The constant `Q`, the drift of the disk, the law of the curve of 76.3 and the readings of the two shores of a strip field are those of `MoT`. An almost
sure fact which is read through a Borel map passes between two laws with the same image (`ae_transfer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

theorem quantumQ_eq (γ : ℝ) : quantumQ γ = MoT.Q γ := by
  unfold quantumQ MoT.Q QuantumZipper.Qc; ring

/-- `m = γ/2 - W/γ` of the disk is the drift of the beads of the thin wedge. -/
theorem diskDrift_eq {γ : ℝ} (hγ : γ ≠ 0) (W : ℝ) : γ / 2 - W / γ = -MoT.wedgeDrift γ W := by
  unfold MoT.wedgeDrift; field_simp; ring

theorem diskDrift_pos {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ ^ 2 / 2)) : 0 < γ / 2 - W / γ := by
  have h := hγ.1
  have h1 : W / γ < γ / 2 := by rw [div_lt_iff₀ h]; nlinarith [hW.2]
  linarith

theorem diskDrift_lt {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ ^ 2 / 2)) : γ / 2 - W / γ < γ / 2 := by
  have : 0 < W / γ := div_pos hW.1 hγ.1
  linarith

/-- The curve of 76.3 has the law of the outward whole-plane curve. -/
theorem zipper_law {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : zipperOrientedLaw γ W = wpTrace (γ ^ 2) (W - 2) 0 :=
  MoT.Sk16.zipperOrientedLaw_eq hγ hW

/-- The point `iπ - z`: the reading of the left shore is a change of chart. -/
theorem stripShore_left (γ : ℝ) (g : Fld quantumStrip) :
    stripShore g .left = MoT.chg γ quantumStrip (fun z => π * Complex.I - z) g := by
  have e : MoT.corr γ (fun z : ℂ => π * Complex.I - z) = fun _ => 0 := by
    funext z
    have : deriv (fun z : ℂ => π * Complex.I - z) z = -1 := by
      simp
    simp [MoT.corr, this]
  unfold stripShore MoT.chg
  rw [e]; simp

theorem stripShore_right (g : Fld quantumStrip) : stripShore g .right = g := by
  simp [stripShore]

/-- **Transfer.** An almost sure fact which is read through a Borel map passes between two laws with the same image. No measurability
of the fact is asked. -/
theorem ae_transfer {X X' Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure X'} {f : X → Y} {g : X' → Y} (hf : Measurable f)
    (hg : AEMeasurable g ν) (e : μ.map f = ν.map g) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ x ∂ν, p (g x) := by
  have h1 := MoT.S16C3B.ae_map_exists hf h
  rw [e] at h1
  filter_upwards [ae_of_ae_map hg h1] with x ⟨y, hy, hxy⟩
  rwa [hxy] at hy

instance (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
instance : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve

end MoT.Weld
