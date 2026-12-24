import IGBlueprint.Lib.N78_MyuTxt

/-!
# Node 78.1, `BackStep`: FACT F

`FactF`: one field, no trial, no success. `L` is the seed line of angle 0 from `z`, `X` the boundary line. For two fields of one conull set with the same `L` (curve, and countably many
readings `φ` of its ray, which hold its integer): if both boundary lines come to `L` for the first time at points of one arc of `L`, free of double points, from one side, and the
first goes on along `L`, then the second goes on along `L` too, and the seed is on the same side of both.
The curve `L` alone does not decide it (for `8/3 < q` there are contacts with a gap of whole turns); its ray does, since both boundary lines start at `0` in `H` off `L`, and
the complement of `L` in `H` has simply connected components.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxy

attribute [-instance] IGBlueprint.curveTopology

/-- From its time `s` on, the line `L` is a piece of `X`, run through forwards. -/
def RunsOn (X L : Curve) (s : ℝ) : Prop := ∃ t t' : ℝ, 0 < t ∧ t < t' ∧ t' ≤ 1 ∧ L.part s 1 = X.part t t'

/-- `X` comes to `L` for the first time at its time `t`, at the point `L(s)` of the open half plane. -/
def Comes (X L : Curve) (t s : ℝ) : Prop :=
  t ∈ Ioo (0 : ℝ) 1 ∧ s ∈ Ioo (0 : ℝ) 1 ∧ X.run t = L.run s ∧ ∀ r ∈ Ico (0 : ℝ) t, X.run r ∉ L.trace

/-- Next to the arc of `L` between the times `s₁`, `s₂` the curves `X₁` before `t₁` and `X₂` before `t₂` are on one side of `L`: every neighbourhood of the arc holds a connected
set off `L` which both visit at times as late as one likes. -/
def OneSide (L X₁ X₂ : Curve) (s₁ s₂ t₁ t₂ : ℝ) : Prop :=
  ∀ O : Set ℂ, IsOpen O → (∀ s ∈ uIcc s₁ s₂, ∃ z ∈ O, L.run s = pt z) →
    ∃ W ⊆ O ∩ H, IsConnected W ∧ (∀ z ∈ W, pt z ∉ L.trace) ∧
      (∃ᶠ r in 𝓝[<] t₁, ∃ z ∈ W, X₁.run r = pt z) ∧ ∃ᶠ r in 𝓝[<] t₂, ∃ z ∈ W, X₂.run r = pt z

/-- **FACT F** (law of one field, plane). -/
def FactF : Prop := ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H →
  ∃ (φ : Ray → ℕ → Bool) (N : Set HField), Measurable φ ∧ (∀ᵐ h ∂(movingWord p j).field p.q, h ∈ N) ∧ ∀ h₁ ∈ N, ∀ h₂ ∈ N,
    let γ := seedLine p.q (movingWord p j) z 0
    let L := seedCurve p.q (movingWord p j) z 0 h₂
    let X₁ := lineAt p j h₁
    let X₂ := lineAt p j h₂
    φ (γ h₁) = φ (γ h₂) → seedCurve p.q (movingWord p j) z 0 h₁ = L →
      ∀ t₁ t₂ s₁ s₂ : ℝ, Comes X₁ L t₁ s₁ → Comes X₂ L t₂ s₂ → (∀ s ∈ uIcc s₁ s₂, L.run s ∈ half ∧ L.times (L.run s) = {s}) → OneSide L X₁ X₂ s₁ s₂ t₁ t₂ →
          RunsOn X₁ L s₁ → RunsOn X₂ L s₂ ∧ (onRight X₂ z ↔ onRight X₁ z)

end IGBlueprint.Lib.N78_Mzr
