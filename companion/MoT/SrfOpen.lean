import IGBlueprint.S76WeldingData
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import MoT.SrfFan

/-!
# Open obligations about the words

These are not numbered statements of the text. They say that the words of the files `Srf*.lean` are
neither empty nor trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-! ## 1. Existence of the ingredients -/

theorem gaussField_spec {U : Window} {G : ℂ → ℂ → ℝ} (H : ∃ P, IsGaussField U G P) :
    IsGaussField U G (gaussField U G) := by
  unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec

/-! ### The laws of the curves are probability measures -/

theorem asProb_adjLaw {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))) =
      oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))) := by
    unfold oneCurve; infer_instance
  exact asProb_eq _

theorem isProbabilityMeasure_wpTrace {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have := (Lib.N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
  unfold wpTrace; infer_instance

/-! ## 2. Area and length (text Lemma 3.1, §4.3) -/

/-- The area exists as a limit, is diffuse with full support, and follows, on one event, every
continuous addition and every conformal chart: "One Borel choice made from the distribution on the open
domain commutes almost surely with all conformal changes of chart." -/
structure AreaReadings (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  limit : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)
  diffuse : diffuseSupport (points U) (qArea γ h)
  add : ∀ u : ℂ → ℝ, ContinuousOn u (points U) →
    qArea γ (h + regular U u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))
  chart : ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V U → ∀ B ⊆ points V, MeasurableSet B →
    qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B)

/-- The same for the length on the two rays; charts are those which carry an open part `I` of the real
line into the real line. -/
structure LengthReadings (γ : ℝ) (h : HField) : Prop where
  limit : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h)
  diffuse : diffuseSupport {0}ᶜ (qLen γ h)
  add : ∀ u : ℂ → ℝ, ContinuousOn u {z | 0 ≤ z.im ∧ z ≠ 0} →
    qLen γ (h + regular hWin u) =
      (qLen γ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))
  chart : ∀ ψ : ℂ → ℂ, Conf ψ hWin hWin → ∀ I : Set ℝ, IsOpen I → ∀ g : ℝ → ℝ,
    (∀ x ∈ I, g x ≠ 0 ∧ Tendsto ψ (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) →
    ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin ψ h) B = qLen γ h (g '' B)

end MoT
