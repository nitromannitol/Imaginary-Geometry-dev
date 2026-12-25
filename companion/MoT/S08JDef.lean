import MoT.S08JA
import MoT.S08JB
import MoT.S08JC
import MoT.S08JD

/-!
# Piece 8j, words: the radial exploration as a `Run`

`Γ` is a good event. Outside of `Γ` the exploration is frozen: separation zero, all maps the identity.
* `run ha hΓ k`: the reverse disk exploration of the ray `a`, with the fields `k t` in the current disk;
* `fieldO`: the field `Φ_t^* h_ρ` in the current disk, with the constant fixed by `ρ` at the time zero; zero outside of `Γ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc6 Anc7 Anc8 Sk08

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The separation: the chord distance of the two marks, zero outside of the good event. -/
def sepO (a : Ω → PlaneRay) (Γ : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ Γ then sepR (a ω) t else 0

/-- The marked driver after the inward time `-t`, as a path. -/
def pathO (a : Ω → PlaneRay) (Γ : Set Ω) (t : ℝ≥0) (ω : Ω) : C(ℝ≥0, ℂ × ℝ) := if ω ∈ Γ then pathR (a ω) (-(t : ℝ)) else 0

/-- The initial zero `S₀`, and the first collisions at or after `S₀ + j`. -/
def stopO (a : Ω → PlaneRay) (Γ : Set Ω) (j : ℕ) (ω : Ω) : ℝ≥0 :=
  firstAt (fun t => sepO a Γ t ω) (firstAt (fun t => sepO a Γ t ω) 0 + j)

/-- The reverse flow from the disk at the time `s` into the disk at the time `t`. -/
def mapO (a : Ω → PlaneRay) (Γ : Set Ω) (s t : ℝ≥0) (ω : Ω) : ℂ → ℂ := if ω ∈ Γ then S07H.revFlow (a ω) s t else id

/-- The position of the cut, increasing with the reverse time. -/
def posO (a : Ω → PlaneRay) (t : ℝ≥0) (ω : Ω) : ℝ := cutOf (a ω) (prevC (a ω) (-(t : ℝ))) (nextC (a ω) (-(t : ℝ))) (-(t : ℝ))

/-- **The radial exploration.** -/
def run {a : Ω → PlaneRay} {Γ : Set Ω} (ha : Measurable a) (hΓ : MeasurableSet Γ) (k : ℝ≥0 → Ω → Fld dWin) : Run .disk Ω where
  info := infoF ha hΓ
  sep := sepO a Γ
  stop := stopO a Γ
  tip t ω := if ω ∈ Γ then rayTip (a ω) t else 0
  force t ω := if ω ∈ Γ then rayForce (a ω) t else 0
  map := mapO a Γ
  chart t ω z := gD (pathO a Γ t ω, z)
  pos := posO a
  field := k

/-- The field in the current disk, with its constant. -/
def fieldO (γ : ℝ) (a : Ω → PlaneRay) (Γ : Set Ω) (ρ : Test dWin) (h : Ω → PlaneField) (t : ℝ≥0) (ω : Ω) : Fld dWin :=
  if ω ∈ Γ then chg γ dWin (rayChart (a ω) t) (pinIn γ (rayChart (a ω) 0) ρ (h ω)) else 0

end MoT.S08J
