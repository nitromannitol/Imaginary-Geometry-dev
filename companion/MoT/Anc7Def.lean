import MoT.Anc6Def

/-!
# Words for the stationary disk chain (text §7, "The stationary disk chain")

The library ray `a : PlaneRay` runs outward from `0`, with the time `s` = log capacity. Its image under
`z ↦ 1/z` is the inward process of the text: at the same time `s` ("inward time") the inward tip is
`1 / a.η s`. The text runs this backwards, with the reverse time `t = -s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc7

/-- The physical chart `Φ_t : 𝔻 → Ω_t` at the **reverse** time `t`, with `Φ_t(0) = 0`, `Φ_t'(0) = e^t`. -/
def rayChart (a : PlaneRay) (t : ℝ) : ℂ → ℂ := localCoord (invert ∘ a.inv (-t))

/-- The driving point `U_t` and the force point `V_t` on the unit circle, at the reverse time `t`. -/
def rayTip (a : PlaneRay) (t : ℝ) : ℂ := cis (a.w (-t))
def rayForce (a : PlaneRay) (t : ℝ) : ℂ := cis (a.v (-t))

/-- **The geometric information `𝒟_t`**: "the marked driver through time `t` in this reverse direction",
that is the driving point and the gap (a number in `[0, 2π]`, so with the side at a collision) at all inward
times `≥ -t`. The physical chart `Φ_t` is not included. -/
@[instance_reducible] def drivenBy (t : ℝ) : MeasurableSpace PlaneRay :=
  MeasurableSpace.comap (fun a : PlaneRay => fun s : Ici (-t) => (cis (a.w s), a.X s)) inferInstance

/-- The mean `-α₀ log|z|` of the whole-plane field, `α₀ = Q - w/(2γ)`. -/
def planeMean (γ w : ℝ) (z : ℂ) : ℝ := -(Q γ - w / (2 * γ)) * Real.log ‖z‖

/-- **The common experiment**: the ray `a` has the law of whole-plane `SLE_k(w-2)` and, given the entire
ray, `h` is the whole-plane free field `- α₀ log|z|`, modulo constants. -/
structure InwardPair (γ w : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PlaneRay)
    (h : Ω → PlaneField) : Prop where
  meas : Measurable a
  law : P.map a = wpLaw (γ ^ 2) (w - 2) 0
  field : Anc6.FreeGiven (MeasurableSpace.comap a inferInstance) P ⊤ S03F1.kerC
    (fun _ => planeMean γ w) h

/-- The field in the current disk, `Φ_t^* h`. -/
def fieldInDisk (γ : ℝ) (a : PlaneRay) (h : PlaneField) (t : ℝ) : Fld dWin :=
  chg γ dWin (rayChart a t) h

end MoT.Anc7
