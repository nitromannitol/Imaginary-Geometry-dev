import IGBlueprint.Lib.N72_7FinAbkArc
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `AbkNew`: the parts

The path after the collision is seen in the coordinate of the root: `cv r'` is the lifted path in turns, `A` the left wall, `em` the chart. `η` is the place of the free point `y`.
`RP` is the picture there up to the first time `σ` when the path meets the segment from `η` to `1/2`. The open parts: `AbkNul` (chance), `AbkSid` (what lies beside the wall),
`AbkDom` (the domains and the pocket), `AbkBnk` (the wall in the angle coordinate).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Root)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv)
open IGBlueprint.Lib.N47_2Fin (Whole)

namespace Abk

/-- **The picture at the root**: `σ` is the first time on the segment from `η` to `1/2`; before it the path has run the wall from its end back to the real point `c < η`. -/
structure RP (r : Radial) (A : Curve) (ρ η : ℝ) (σ : ℝ≥0) (l c : ℝ) : Prop where
  pos : 0 < σ
  near : ∀ u ≤ σ, ‖cv r u‖ < ρ
  first : ∀ u < σ, ∀ ξ ∈ Icc η (1 / 2), cv r u ≠ (ξ : ℂ)
  last : ∃ ξ ∈ Ioo η (1 / 2), cv r σ = (ξ : ℂ)
  time : l ∈ Ioo (0 : ℝ) 1
  place : c ∈ Ioo 0 η
  run : A.run l = realPt c
  seen : ∀ u ∈ Icc l 1, ∃ s < σ, A.run u = pt (cv r s)
  real : ∀ u ∈ Icc l 1, ∀ ξ : ℝ, A.run u = realPt ξ → ξ ∈ Ico 0 η
  back : ∀ u ∈ Icc l 1, ∀ u' ∈ Icc l 1, u < u' → ∀ s, A.run u = pt (cv r s) → ∃ s' < s, A.run u' = pt (cv r s')

/-- **Beside the wall.** Each point `a` of the wall piece in the half plane borders a set `L` which the path never meets, with a free real point `θ < c`; a set `M` which avoids the
wall piece and reaches a real point beyond `c` is elsewhere. -/
def Sd (r : Radial) (A : Curve) (ρ l c : ℝ) : Prop := ∀ u ∈ Icc l 1, ∀ a : ℂ, A.run u = pt a → 0 < a.im →
  ∃ L : Set ℂ, IsPreconnected L ∧ (∀ z ∈ L, 0 < z.im ∧ ‖z‖ < ρ ∧ ∀ t, cv r t ≠ z) ∧ a ∈ closure L ∧
    ∃ θ ∈ Ioo 0 c, (θ : ℂ) ∈ closure L ∧ (∀ t, cv r t ≠ (θ : ℂ)) ∧
      ∀ M : Set ℂ, IsPreconnected M → (∀ z ∈ M, 0 < z.im ∧ ∀ u ∈ Icc l 1, A.run u ≠ pt z) → (∃ ξ > c, (ξ : ℂ) ∈ closure M) → Disjoint L M ∧ (θ : ℂ) ∉ closure M

/-- The chart of the domain at the time `τ`, from the coordinate of the root to the disc. -/
def Gg (r : Radial) (τ : ℝ≥0) (z : ℂ) : Sph := pt (Complex.exp (Complex.I * N72_3Fin.Lap.em r.W τ z))

/-- The place of the pocket in the coordinate of the root. -/
structure Mp (r : Radial) (τ : ℝ≥0) (η : ℝ) (σ : ℝ≥0) (M : Set ℂ) : Prop where
  con : IsPreconnected M
  up : ∀ z ∈ M, 0 < z.im ∧ ‖z‖ < 1 / 4
  miss : ∀ z ∈ M, ∀ u ≤ σ, cv (r.rest τ) u ≠ z
  adh : (η : ℂ) ∈ closure M

/-- **The domains and the pocket** `Gg '' M` of `y` at the time `τ + σ`. -/
structure Dp (r : Radial) (τ : ℝ≥0) (α ε₀ z₀ ε y η : ℝ) (σ : ℝ≥0) (M : Set ℂ) : Prop where
  before_cut : ∀ s' < τ + σ, cis y ∈ closure (r.dom s')
  free : cis z₀ ∈ closure (connectedComponentIn (r.dom (τ + σ) \ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ ≤ ε₀}) 0) \ r.trace (τ + σ)
  off : cpt y ∉ (r.arc (τ + σ)).trace
  mp : Mp r τ η σ M
  full : ∀ V : Set Sph, IsPreconnected V → V ⊆ disc \ (r.arc (τ + σ)).trace → cpt y ∈ closure V → V ⊆ Gg r τ '' M
  pocket : closure (Gg r τ '' M) ⊆ ex '' hb α ε
  late : ∀ u ∈ Icc τ (τ + σ), pt (r.tip u) ∈ ex '' hb α ε
  stay : ∀ u ∈ Icc τ (τ + σ), pt (r.tip u) ∈ closure (pt '' r.dom τ)

/-- **The wall piece in the angle coordinate.** -/
structure Bk (r : Radial) (τ : ℝ≥0) (α ε y : ℝ) (σ : ℝ≥0) (C : Curve) (O : Set Sph) : Prop where
  simple : C.Simple
  sub : C.trace ⊆ hb α ε
  finish : C.finish = realPt α
  back : BackwardsOn (r.arc (τ + σ)) (C.map ex)
  fresh : ∀ a ∈ (C.map ex).trace, a ∈ (r.arc τ).trace → a = cpt α
  left : ∀ a ∈ (C.map ex).trace ∩ disc, ∃ U : Set Sph, IsPreconnected U ∧ U ⊆ disc \ (r.arc (τ + σ)).trace ∧ Disjoint U O ∧ a ∈ closure U ∧
    ∃ θ ∈ Ioo (r.W 0) y, cpt θ ∈ closure U ∧ cpt θ ∉ (r.arc (τ + σ)).trace ∧ cpt θ ∉ closure O
  dense : (C.map ex).trace ⊆ closure ((C.map ex).trace ∩ disc)

/-- The piece of the wall from the time `l` on, in the angle coordinate. -/
def pc (r : Radial) (τ : ℝ≥0) (A : Curve) (l : ℝ) : Curve := (A.part l 1).map fun z => pt (N72_3Fin.Lap.em r.W τ (value z))

/-- What is used of chance: the path after the collision near its root, and the rational points of the circle which it does not meet. -/
structure Gn (p : ConeProfile) (x : DiskPair) : Prop where
  near : Nr (x.1.rest (T p x.1))
  miss : ∀ (v : ℚ≥0) (y : ℚ), (v : ℝ≥0) < T p x.1 → (∀ u ≤ T p x.1 - v, (x.1.rest v).tip u ≠ cis y) → ∀ u, (x.1.rest v).tip u ≠ cis y

end Abk

open Abk

/-- **Chance.** -/
def AbkNul : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → Gn p x

/-- **Beside the left wall** (plane topology of the band). -/
def AbkSid : Prop := ∀ (K : ℝ) (e : Prop) (r : Radial) (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), ¬ e → Whole r → Nr r → Root K e r Y Z q V →
  ∀ l ∈ Ioo (0 : ℝ) 1, ∀ c > 0, (Z .left).run l = realPt c → ∀ ρ > 0, (∀ u ∈ Icc l 1, ∃ z : ℂ, (Z .left).run u = pt z ∧ ‖z‖ < ρ) → Sd r (Z .left) ρ l c

/-- **The domains and the pocket.** -/
def AbkDom : Prop := ∀ (r : Radial) (τ : ℝ≥0) (α g : ℝ), Whole r → Fr r.W τ α g → Nr (r.rest τ) →
  ∃ ε₀ > 0, ∃ z₀ ∈ Ioo (α + ε₀) (r.W 0 + 2 * π), ∀ ε > 0, ∃ ρ > 0, ∀ (η y : ℝ) (σ : ℝ≥0), η ∈ Ioo 0 ρ → y ∈ Ioc α g → N72_3Fin.Lap.em r.W τ η = y → 0 < σ →
    (∀ u ≤ σ, ‖cv (r.rest τ) u‖ < ρ) → (∀ u < σ, ∀ ξ ∈ Icc η (1 / 2), cv (r.rest τ) u ≠ (ξ : ℂ)) → (∃ ξ ∈ Ioo η (1 / 2), cv (r.rest τ) σ = (ξ : ℂ)) →
      ∃ M : Set ℂ, Dp r τ α ε₀ z₀ ε y η σ M

/-- **The wall in the angle coordinate.** -/
def AbkBnk : Prop := ∀ (r : Radial) (τ : ℝ≥0) (α g : ℝ), Whole r → Fr r.W τ α g → Nr (r.rest τ) →
  ∀ ε > 0, ∃ ρ > 0, ∀ (η y : ℝ) (σ : ℝ≥0) (A : Curve) (l c : ℝ) (M : Set ℂ), η ∈ Ioo 0 ρ → y ∈ Ioc α g → N72_3Fin.Lap.em r.W τ η = y →
    A.Simple → A.finish = realPt 0 → RP (r.rest τ) A ρ η σ l c → Sd (r.rest τ) A ρ l c →
    (∀ a b : ℝ, 0 < a → a < b → b < η → ∃ ξ ∈ Ioo a b, ∀ t, cv (r.rest τ) t ≠ (ξ : ℂ)) → Mp r τ η σ M →
      Bk r τ α ε y σ (pc r τ A l) (Gg r τ '' M)

end IGBlueprint.Lib.N72_7Fin
