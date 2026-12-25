import MoT.S03A1AN
import MoT.S03A1AP

/-!
# A1a.

The text: "Along one deterministic subsequence `n_j ≥ 2^j`, we get almost sure local vague convergence
[...] by `L¹` convergence on countably many continuous compact tests". Here `n_j = 2^j` (`areaSeq`),
so the `L¹` convergence is stated with a rate, a power of `ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

open MoT.S03F1 MoT.S03F2

/-- **A1a, for every covariance of the class.** The rate `β` depends on `γ` only. -/
theorem area_of_ker {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (K : ℂ → ℂ → ℝ)
      (h : Ω → Fld U), AreaKer U K → IsGauss U K P h → AreaConv γ β P h := by
  refine ⟨brate γ, brate_pos hγ, fun Ω _ P U K h hK hh => ?_⟩
  obtain ⟨g, a, h1, h2, h3, h4⟩ := hK.split
  exact conv_of_split hγ ⟨hK.ker, h1, h2, h3, h4⟩ hh

/-- **A1a, for the fields of the text**: the zero boundary field on a disk; the free fields on `ℂ` and `ℍ`
with any pin; the free field on `𝔻` with a smooth pin; the mixed field on a half-disk (in the interior). -/
theorem area_exists {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      (∀ (z : ℂ) (r : ℝ) (Z : Ω → Fld (S03F2.ballWin z r)),
        LQGMetric.IsZeroBoundaryGFF (S03F2.ballWin z r) Z P → AreaConv γ β P Z) ∧
      (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ) (h : Ω → Fld U), Flat U K → IsPin U σ →
        IsGauss U (pinKer K σ) P h → AreaConv γ β P h) ∧
      (∀ (ρ : Test dWin) (h : Ω → Fld dWin), ∫ z, ρ z = 1 → IsGauss dWin (pinT kerD ρ) P h →
        AreaConv γ β P h) ∧
      ∀ (x r : ℝ) (Y : Ω → Fld (Cell.half x r).dom), IsMixed x r P Y → AreaConv γ β P Y := by
  refine ⟨brate γ, brate_pos hγ, fun Ω _ P => ⟨fun z r Z hZ => ?_, fun U K σ h hM hσ hh => ?_, fun ρ h _ hh => ?_,
    fun x r Y hY => ?_⟩⟩
  · exact conv_of_split hγ (split_zb z r) (zb_gauss hZ)
  · obtain ⟨g, hg⟩ := split_flat hM hσ
    exact conv_of_split hγ hg hh
  · obtain ⟨g, hg⟩ := split_disk ρ
    exact conv_of_split hγ hg hh
  · obtain ⟨g, hg⟩ := split_mixed x r
    exact conv_of_split hγ hg (mixed_gauss hY)

end MoT.S03A1A
