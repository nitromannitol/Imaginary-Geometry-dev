import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N79_1FedTsdWin

/-!
# `RootDoor` of node 79.1: the texts of the parts

The path `A` is at the time `t` at a repeated contact. In the coordinate `ζ = i w` of the half-plane the contact is the real point `z₀`. Let `f` be the copy of `A`,
lowered by the `k` turns of the earlier contact, and let `k` be the outermost such number.

* `HostStep` (lines of one half-plane field): there is a rational root such that `f` is near `z₀` the line `M` with the angle of the turn, and the line `L` of angle 0 from the
  same root is near `z₀` the line of the edge. `L` is on one side `S` of `M`, and no other earlier turn is in `S` near `z₀`.
* `LiftOrder` (the path alone): after the contact the path is not on the other side of `f`.
* `SideDoor` (complex analysis, no field): the side `S` of a simple curve has a chart at `z₀`, a half disc with its flat side on the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N79_1RulBas (lowAngle Fits Along)
open IGBlueprint.Lib.N24_2Fin (pd)
open InteractingSLE.Supp9B (leftSide rightSide)

attribute [local instance] N22_1Fin.fldStd
attribute [-instance] curveTopology

/-- The point of the path at the time `u` in the coordinate of the half-plane. -/
def spot (A : Curve) (u : ℝ) : ℂ := Complex.I * value (A.run u)

/-- `S` is the side of the curve `γ` from the real point `x` on which there is no real point near the real point `z₀`. -/
def Outer (γ : ℝ≥0 → ℂ) (x z₀ : ℝ) (S : Set ℂ) : Prop := (z₀ < x ∧ S = rightSide γ) ∨ (x < z₀ ∧ S = leftSide γ)

/-- **Part (complex analysis): the chart of one side.** `M` is a simple curve which runs up to the time `a` along the proper curve `γ`; `z₀` is a real point of `M`.
There are charts at `z₀` as small as one likes with the flat side on `M`, and the image is a neighbourhood of `z₀` in the closed side. -/
def SideDoor : Prop := ∀ (M : Curve) (γ : ℝ≥0 → ℂ) (x a τ z₀ : ℝ) (S : Set ℂ), M.Simple → M.trace ⊆ closure half → a < 1 → Fits M x a γ → τ ∈ Ioo 0 a →
  M.run τ = pt (z₀ : ℂ) → Outer γ x z₀ S → ∀ o ρ r : ℝ, |z₀ - o| < ρ → 0 < r → ∃ d : Door, d.On (wallOf M o ρ) o ρ ∧ (∀ ζ ∈ d.low, ‖d.Θ ζ - z₀‖ < r) ∧
    (∀ ζ ∈ d.low, 0 < ζ.im → d.Θ ζ ∈ S) ∧ (∃ x₁ : ℝ, |x₁ + d.c| < d.ε ∧ d.Θ x₁ = z₀) ∧ d.Θ '' d.core ∈ 𝓝[{ζ | 0 ≤ ζ.im ∧ (ζ ∈ S ∨ ζ ∈ range γ)}] (z₀ : ℂ)

/-- **Part (the path alone): the copies of the path do not cross the path.** After a contact with an earlier turn the path is not on the side of this turn on which the
edge is. -/
def LiftOrder : Prop := InRefs fun _ I _ _ A => ∀ (t t' : ℝ) (k : ℤ), 0 < t' → t' < t → t < 1 → A.run t ∈ I.base →
  A.run t' = pt (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I) →
    (k < 0 → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ upSet (deck (-k) ∘ ext A)) ∧ (0 < k → ∀ᶠ u in 𝓝[>] t, value (A.run u) ∉ downSet (deck (-k) ∘ ext A))

/-- What the lines of one half-plane field give at the repeated contact `z₀` of the time `t`, for the root `i.y` and the turn `i.m`. Here `E` is the line of the edge. -/
structure Host (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (g : HField) (A E : Curve) (t : ℝ) (y : ℚ) (k : ℤ) (z₀ : ℝ) : Prop where
  spot_eq : spot A t = z₀
  near : |(y : ℝ) - c| < ε
  ready : ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) 0).ready
  ready' : ((I.edgeSteps p c ε).word p.q (-(y : ℝ)) (lowAngle p false k)).ready
  /-- the earlier contact -/
  back : ∃ t' ∈ Ioo 0 t, A.run t' = N79_1FedPsd.lift k z₀ ∧
    ∃ (γ : ℝ≥0 → ℂ) (a τ : ℝ) (S : Set ℂ) (ν : ℝ → ℝ≥0), a < 1 ∧ Fits ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g) (-(y : ℝ)) a γ ∧ τ ∈ Ioo 0 a ∧
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).run τ = pt (z₀ : ℂ) ∧ Outer γ (-(y : ℝ)) z₀ S ∧
      ((k < 0 ∧ S = rightSide γ) ∨ (0 < k ∧ S = leftSide γ)) ∧ Along (deck (-k) ∘ ext A) γ t' 0 ν ∧
      (∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace → ζ ∈ S ∨ ζ ∈ range γ) ∧
      ∀ s < t, ∀ᶠ ζ in 𝓝 (z₀ : ℂ), ∀ j : ℤ, N79_1FedPsd.lift j ζ ∈ A.run '' Icc 0 s → ζ ∉ S
  /-- near the contact the copy of the past is the line `M` -/
  wall : ∀ᶠ ζ in 𝓝 (z₀ : ℂ), pt ζ ∈ ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) (lowAngle p false k) g).trace ↔ N79_1FedPsd.lift k ζ ∈ A.run '' Icc 0 t
  /-- the line `L` is near the contact the line of the edge, and the path has run along it -/
  line : ∃ τ ∈ Ioo (0:ℝ) 1, A.run t = rot (((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).run τ) ∧
    (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace) ∧
    ∃ O ∈ 𝓝 (A.run t), rot '' ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 g).trace ∩ O ⊆ E.trace

/-- **Part (the lines of one field).** At a repeated contact the line of the edge does not end, and there is a host. -/
def HostStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLine I x (pd ω.1).1 A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1 ∧
        ∃ (y' : ℚ) (k : ℤ) (z₀ : ℝ), Host p I c ε ω.2 A (I.edgeLine p false c ε y h) t y' k z₀

end IGBlueprint.Lib.N79_1FedRtd
