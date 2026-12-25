import MoT.Anc3Def
import MoT.S04L4F

/-!
# 4.L5, part C: the common scheme for area and length

`Size`: a measure `Φ h` on the half-line of the radii, read from the field `h`, which is multiplied by `e^{λ f(log r)}` if the radial path `f` is added.
* `Size.fin` (S04L5E): finite mass near the root: sum over the unit bands of `E (sup e^{-λR})^q · E (mass)^q`.
* `Size.top` (S04L5D): infinite total mass. The first-hit chart seen from its first hit of the level `a`, less `a`, has the same law, so the total mass
  `M` has the law of `e^{-λa} M` for every `a`; since `M > 0` it is infinite. (Shorter than the unit bands after the first hits of the text.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Anc S04L4

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d γ lam : ℝ} {Φ : Fld U → Measure ℝ}

/-- The rules of a size: Borel; additions; change of chart; moments of the unit bands of the lateral field. -/
structure Size (γ lam : ℝ) (U : Window) (G : ℂ → ℂ → ℝ) (Φ : Fld U → Measure ℝ) : Prop where
  pos : 0 < lam
  meas : Measurable Φ
  weyl : ∀ᵐ Y ∂gaussField U G, ∀ f : C(ℝ, ℝ), Tme f →
    Φ (radField γ f Y) = (Φ (latField γ Y)).withDensity fun r => ENNReal.ofReal (Real.exp (lam * f (Real.log r)))
  chart : ∀ᵐ Y ∂gaussField U G, ∀ f : C(ℝ, ℝ), Tme f → ∀ T a : ℝ,
    Φ (chg γ U (mulChart (Real.exp T)) (shift (radField γ f Y) (-a))) univ =
      ENNReal.ofReal (Real.exp (-(lam * a))) * Φ (radField γ f Y) univ
  mom : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
    ∫⁻ Y, Φ (latField γ Y) (Icc (Real.exp x) (Real.exp (x + 1))) ^ q ∂gaussField U G ≤ C

theorem latField_eq (γ : ℝ) (Y : Fld U) : latField γ Y = fieldOf γ ((0 : C(ℝ, ℝ)), Y) := by
  have h : Tme (0 : C(ℝ, ℝ)) := by
    show LocallyIntegrable fun _ : ℂ => (0 : ℝ)
    exact locallyIntegrable_const 0
  exact (ite_eq_left h).symm

theorem measurable_latField (γ : ℝ) : Measurable (latField γ : Fld U → Fld U) := by
  rw [show (latField γ : Fld U → Fld U) = fun Y => fieldOf γ ((0 : C(ℝ, ℝ)), Y) from funext (latField_eq γ)]
  exact (measurable_fieldOf γ).comp measurable_prodMk_left

end MoT.S04L5
