import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P2cBehind
import IGBlueprint.Lib.N27_4FinLaw

/-!
# Node 28.2, piece P9: the vocabulary of `gate_ahead`

`Contact`: the first contact of the two lines of a gate, with the arrival from the side `e`. `Room`: the chart behind the
contact whose base has the past of the second line on one side and the first line ahead of the contact on the other.
`Spot`: the plane picture near the contact. `flat`: the field with two constant boundary values. `FreshField`: such a
field, independent of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P9

/-- The second line `b` arrives at the time `τ` from the side `e` at its first contact `a.pos t` with the arc of `a` up to a
time after `t`. The contact is in the half-plane. -/
structure Contact (a b : Passage) (e : Side) (t τ : ℝ) : Prop where
  ht : t ∈ Ioo (0 : ℝ) 1
  hτ : τ ∈ Ioo (0 : ℝ) 1
  meet : a.pos t = b.pos τ
  new : ∃ S ∈ Ioo t 1, ∀ v ∈ Ico 0 τ, ∀ s ∈ Icc 0 S, a.pos s ≠ b.pos v
  side : ∃ f : Flattening, f.straight a t ∧ f.fromSide e b τ
  up : b.pos τ ∈ H

/-- **The chart behind a contact.** The image of the closed half-plane is bounded by the wall `W` and the real line. Near
the origin the side `e` of the base is the past of `p`, the other side is the path `a` right after the time `t`. -/
structure Room (W : Set ℂ) (e : Side) (p a : ℝ → ℂ) (τ t : ℝ) (f : ℂ → ℂ) : Prop where
  closed : IsClosed W
  holo : DifferentiableOn ℂ f H
  cont : ContinuousOn f (closure H)
  inj : InjOn f (closure H)
  far : Tendsto (fun z => ‖f z‖) (Bornology.cobounded ℂ ⊓ 𝓟 (closure H)) atTop
  maps : MapsTo f H H
  off : ∀ z ∈ H, f z ∉ W
  rim : ∀ x : ℝ, f x ∈ W ∨ (f x).im = 0
  zero : f 0 = p τ
  back : ∃ x : ℝ → ℝ, Tendsto x (𝓝[<] τ) (𝓝 0) ∧ ∀ᶠ v in 𝓝[<] τ, x v ∈ e.ray ∧ f (x v) = p v
  ahead : ∃ x : ℝ → ℝ, Tendsto x (𝓝[>] t) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] t, x r ∈ e.opp.ray ∧ f (x r) = a r

/-- The free field with the boundary values `l` on the left and `r` on the right of the origin. -/
def flat (l r : ℝ) : Measure HField := (⟨N27_4Fin.twoSided l r, {0}⟩ : Steps).law

/-- **A field which is independent of the past**, as `N28_2P2.Fresh`, without a strand. -/
structure FreshField {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] (P : Measure Ω) (k l r c₀ : ℝ)
    (h : Ω → HField) (E : Set Ω) (z : Ω → Z) (f : Z → ℂ → ℂ) (α : Z → ℂ → ℝ) (x : Ω → HField) : Prop where
  me : NullMeasurableSet E P
  mz : AEMeasurable z (P.restrict E)
  mf : ∀ w ∈ H, Measurable fun a => f a w
  mx : AEMeasurable x (P.restrict E)
  law : (P.restrict E).map (fun ω => (z ω, x ω)) ≪ ((P.restrict E).map z).prod (flat l r)
  lift : ∀ᵐ ω ∂P.restrict E, Lift H (f (z ω)) (α (z ω))
  field : ∀ᵐ ω ∂P.restrict E, x ω = coordField hWin (f (z ω)) (α (z ω)) (chi k) (shift (h ω) c₀)

/-- Near the contact the wall is, in the homeomorphism `F`, the real line (the first line) and the past of `p` strictly on
the side `σ` of it; near the points of `a` right after the contact it is only the real line. -/
structure Spot (W : Set ℂ) (p a : ℝ → ℂ) (τ t : ℝ) (F : ℂ ≃ₜ ℂ) (σ : ℝ) : Prop where
  sg : σ ≠ 0
  zero : F (p τ) = 0
  line : ∀ᶠ z in 𝓝 (p τ), (F z).im = 0 → z ∈ W
  side : ∀ᶠ z in 𝓝 (p τ), z ∈ W → (F z).im = 0 ∨ 0 < σ * (F z).im
  back : ∀ᶠ v in 𝓝[<] τ, 0 < σ * (F (p v)).im
  start : Tendsto a (𝓝[>] t) (𝓝 (p τ))
  ahead : ∀ᶠ r in 𝓝[>] t, (F (a r)).im = 0 ∧ ∀ᶠ z in 𝓝 (a r), z ∈ W → (F z).im = 0

end IGBlueprint.Lib.N28_2P9
