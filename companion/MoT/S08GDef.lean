import MoT.Anc8Def
import MoT.Anc7Def

/-!
# Piece 8g, words: the strip chart of the slit plane in the case without collisions

The physical picture is that of Section 8 of the text: the inward ray is `s ↦ 1 / a.η s`, from `∞` (time `-∞`) to `0` (time `+∞`).
`slitPlane a`: the plane without the inward ray and its two ends.
`SlitChart a ψ`: `ψ` maps the strip conformally onto it, `-∞ ↦ 0`, `+∞ ↦ ∞`.
`Walls a ψ x₁ x₂`: the horizontal coordinates of the point `1 / a.η s` on the lower and on the upper bank.
`CutChart a ψ x₁ x₂ v F`: `F` is the chart read in the current disk at the inward time `v`, with all its boundary values.
Text: `paper/parts/11-geometry.tex`, last paragraph of the subsection "Two translates in the disk problem" ("For `w ≥ k/2` ...").
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Real

namespace MoT.S08G
open Anc7 Anc8

/-- The plane without the inward ray `1 / a.η` and without `0`. -/
def slitPlane (a : PlaneRay) : Set ℂ := {z | z ≠ 0 ∧ z⁻¹ ∉ range a.η}

/-- `ψ` maps the strip conformally onto the slit plane, with `-∞ ↦ 0` and `+∞ ↦ ∞`. -/
structure SlitChart (a : PlaneRay) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ S
  bij : BijOn ψ S (slitPlane a)
  neg : Tendsto ψ endNeg (𝓝 0)
  pos : Tendsto ψ endPos (cocompact ℂ)

/-- `x` runs through the whole line, continuously and strictly downwards. -/
structure Descends (x : ℝ → ℝ) : Prop where
  anti : StrictAnti x
  cont : Continuous x
  onto : Function.Surjective x

/-- **The wall coordinates**: the lower and the upper bank of the strip are both run by the whole inward ray; the point `1 / a.η s` is at
`x₁ s` on the lower and at `x₂ s + πi` on the upper bank. -/
structure Walls (a : PlaneRay) (ψ : ℂ → ℂ) (x₁ x₂ : ℝ → ℝ) : Prop where
  run₁ : Descends x₁
  run₂ : Descends x₂
  low : ∀ s, Tendsto ψ (edge (x₁ s) 0) (𝓝 (a.η s)⁻¹)
  up : ∀ s, Tendsto ψ (edge (x₂ s) π) (𝓝 (a.η s)⁻¹)

/-- The values of `F` on one bank with the coordinate `x`, at height `y`, at the inward time `v`: what is drawn by the time `v` is on the
circle, with the driving point at the end, and what comes later is on the future ray. -/
structure BankValues (a : PlaneRay) (v : ℝ) (F : ℂ → ℂ) (x : ℝ → ℝ) (y : ℝ) : Prop where
  drawn : ∀ s < v, ∃ ζ ∈ circle, ζ ≠ rayTip a (-v) ∧ ζ ≠ rayForce a (-v) ∧ Tendsto F (edge (x s) y) (𝓝 ζ)
  tip : Tendsto F (edge (x v) y) (𝓝 (rayTip a (-v)))
  later : ∀ s > v, Tendsto F (edge (x s) y) (𝓝 ((a.inward v).tip (s - v).toNNReal))

/-- **The chart in the current disk** at the inward time `v` (reverse time `-v`): `Φ_{-v} ∘ F = ψ`. -/
structure CutChart (a : PlaneRay) (ψ : ℂ → ℂ) (x₁ x₂ : ℝ → ℝ) (v : ℝ) (F : ℂ → ℂ) : Prop where
  reads : ∀ z ∈ S, F z ∈ D ∧ rayChart a (-v) (F z) = ψ z
  /-- the image is the disk without the future ray and without zero -/
  image : F '' S = D \ insert 0 (range (a.inward v).tip)
  low : BankValues a v F x₁ 0
  up : BankValues a v F x₂ π
  /-- the future ray is simple, and inside the disk after its start -/
  inside : ∀ t : ℝ≥0, 0 < t → (a.inward v).tip t ∈ D
  simple : Function.Injective (a.inward v).tip
  neg : Tendsto F endNeg (𝓝 0)
  /-- with the larger coordinate of the tip at zero: the geometry of Lemma 6.2, the force is the end `+∞` -/
  free : Anc6.FreeEnd .disk (fun z => F (z + (max (x₁ v) (x₂ v) : ℝ))) (rayTip a (-v)) (rayForce a (-v))

end MoT.S08G
