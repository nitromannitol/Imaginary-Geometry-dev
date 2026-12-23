import IGBlueprint.Lib.N14_1FinTrdDefs

/-!
# Node 11.4 for models without returns: the steps

The transition `Trans11_4D` (models without returns, free right test) is cut into eight statements which stand alone. All
pictures are read in one window: `cen n e c` is the curve `c` recentred at the level `lev n e`, and at the top end also
reflected (`z ↦ 1 / conj z`, which keeps the angles) and reversed. So in both pictures the curve enters from below and the
center of the strip is above.

* `rayBox θ`: the box on the ray of the angle `θ`; the line `v` is at the level `0`, the line `w` at the level `θ / 16`.
* `reading n G c`: the part of `c` between the last visits of the lines `v` of the boxes `G` before their lines `w`,
  from below and from above. `recR θ n` is the reading at the boxes `rayBox θ`.
* `Fits a θ G Γ`: the box `G` on an interior stretch of the model `Γ`, which passes it once along its axis.
* `Pass G U X`: the passage of `X` through the box `G` with the exterior part in the open set `U`. The crossing is tame at both
  ends (`Tame`): it makes no pocket with a narrow mouth at its first or at its last point.
* `lext`, `lrec`: the regions of the exterior part and of the record of a left curve: close to the model, or below the level
  `-17 a / 16`, or above the level `3 a`. `Short a σ γ G n`: the left test `A`.
* `rext`, `rrec`: the same for a right curve, close to the ray. `RightT a θ n`: the right test. It contains `RightD`.
* `Roomy a θ n`: off the sector of the angles up to `3 θ / 2` for the levels at distance at most `3 a` from the two centers.

In both tests the conditions on the two exterior parts and on the record are separate, as in `BoxData.front`.

The steps: `Kern` (the conditional laws are kernels), `BoxEx` (boxes), `LeftIn`, `RightIn` (the tests of `Trans11_4D` are in
these tests), `LFill`, `RFill` (measurable completions of the two records), `Fwd`, `Bwd` (the comparisons of two domains with
the same record). The assembly is in `N14_1FinTrcAsm.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- At the top end: reflect and reverse. -/
def turn (e : End) (c : Curve) : Curve := match e with
  | .bottom => c
  | .top => (c.map antiExchange).rev

/-- The picture of the window at the end `e`. -/
def cen (n : ℕ) (e : End) (c : Curve) : Curve := turn e (moveHeight (lev n e) c)

/-- Back from the picture of the window. -/
def unc (n : ℕ) (e : End) (c : Curve) : Curve := moveHeight (-lev n e) (turn e c)

/-- The part of the curve after the last visit of `v` before `w`, in the window at the end `e`. -/
def cut (n : ℕ) (B : EndBox) (e : End) (c : Curve) : Curve := unc n e (B.fromV (cen n e c))

/-- The central record at the boxes `G`. -/
def reading (n : ℕ) (G : End → EndBox) (c : Curve) : Curve := cut n (G .top) .top (cut n (G .bottom) .bottom c)

/-- The box on the ray of the angle `θ`. -/
def rayBox (θ : ℝ) : EndBox := ⟨fun z => logPoint (((θ / 32 : ℝ) : ℂ) * z + ((θ : ℝ) : ℂ) * Complex.I)⟩

/-- The reading of the right record. -/
def recR (θ : ℝ) (n : ℕ) : Curve → Curve := reading n fun _ => rayBox θ

/-- The box `G` on an interior stretch of `Γ`: the curve `Γ` meets it only along the axis, and runs there upwards. -/
structure Fits (a θ : ℝ) (G : EndBox) (Γ : Curve) : Prop where
  valid : G.valid
  low : G.area ⊆ band 0 (a / 4)
  off : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 7 * θ / 4 → logPoint ζ ∉ G.area
  only : Γ.trace ∩ G.area ⊆ G.F '' {z ∈ EndBox.frame | z.im = 0}
  axis : ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ Γ.run u = G.F (-4) ∧ Γ.run v = G.F 5 ∧
    Γ.run '' Icc u v = G.F '' {z ∈ EndBox.frame | z.im = 0}

/-- After a point beyond the line `re = α` the curve `c` has no point before the line `re = β`. -/
def Tame (G : EndBox) (β α : ℝ) (c : Curve) : Prop := ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
  c.run s ∈ G.F '' {z ∈ EndBox.frame | α < z.re} → c.run t ∉ G.F '' {z ∈ EndBox.frame | z.re < β}

/-- `X` passes the box `G` once, near its axis, and its exterior part is in `U`. The crossing does not come back near `v` or
from the line `w`: otherwise there is no uniform room for the rest of the curve at the two ends of the crossing. -/
structure Pass (G : EndBox) (U : Region) (X : Curve) : Prop where
  ext : G.exterior (G.toV X)
  out : (G.toV X).trace ⊆ U
  mid : (G.crossing X).trace ⊆ G.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}
  inn : G.center (G.fromW X)
  off : Disjoint (G.fromW X).trace G.v
  tameV : Tame G (1 / 4) (3 / 8) (G.crossing X)
  tameW : Tame G (7 / 4) (15 / 8) (G.crossing X)

/-- The points at distance less than `σ` from the trace of `c`. -/
def nbr (σ : ℝ) (c : Curve) : Region := {q | ∃ p ∈ c.trace, sdist p q < σ}

/-- The exterior part of a left curve stays below the window or near the model. -/
def lext (σ a : ℝ) (Γ : Curve) (G : EndBox) : Region := {q | low (-(17 * a / 16)) q} ∪ nbr σ (G.toV Γ)

/-- The zone around the middle of the line `v`. The tip of an exterior part is in its interior, with a fixed margin, and so are all
pockets of a tame crossing with the mouth at the tip. -/
def tipZone (G : EndBox) : Region := interior (G.F '' {z ∈ EndBox.frame | -1 / 4 ≤ z.re ∧ z.re ≤ 7 / 16 ∧ |z.im| ≤ 1})

/-- **The region of the exterior part of a left curve**: `lext` with the zone around the middle of the line `v`. There the
tip of the exterior part can be anywhere, so the second piece is needed for a margin around the tip. -/
def lextS (σ a : ℝ) (Γ : Curve) (G : EndBox) : Region := lext σ a Γ G ∪ tipZone G

/-- The zone around the middle of the line `w`: the same margin for the curve after its first visit of `w`. -/
def topZone (G : EndBox) : Region := interior (G.F '' {z ∈ EndBox.frame | 13 / 8 ≤ z.re ∧ z.re ≤ 19 / 8 ∧ |z.im| ≤ 1})

/-- The region of the record of a left curve after the line `w`. -/
def lrec (σ a : ℝ) (Γ : Curve) (G : EndBox) : Region := {q | high (3 * a) q} ∪ (nbr σ (G.fromW Γ) ∪ topZone G)

/-- The left test. -/
def Short (a σ : ℝ) (γ : End → Curve) (G : End → EndBox) (n : ℕ) : Set Curve :=
  {x | ∀ e, Pass (G e) (lextS σ a (turn e (γ e)) (G e)) (cen n e x) ∧
    ((G e).fromW (cen n e (reading n G x))).trace ⊆ lrec σ a (turn e (γ e)) (G e)}

/-- The region of the exterior part of a right curve. -/
def rext (a θ : ℝ) : Region :=
  {q | low (-(3 * a / 2)) q} ∪ logPoint '' {ζ : ℂ | ζ.re < θ / 64 ∧ |ζ.im - θ| < θ / 8}

/-- The region of the record of a right curve after the line `w`. -/
def rrec (a θ : ℝ) : Region :=
  {q | high (3 * a / 2) q} ∪ logPoint '' {ζ : ℂ | θ / 32 < ζ.re ∧ |ζ.im - θ| < θ / 8}

/-- The right test. -/
def RightT (a θ : ℝ) (n : ℕ) : Set Curve :=
  {y | ∀ e, Pass (rayBox θ) (rext a θ) (cen n e y) ∧
    ((rayBox θ).fromW (cen n e (recR θ n y))).trace ⊆ rrec a θ}

/-- Room for the right curve in both windows. -/
def Roomy (a θ : ℝ) (n : ℕ) (x : Curve) : Prop :=
  ∀ e, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ 3 * θ / 2 → |ζ.re| ≤ 3 * a → logPoint ζ ∉ (cen n e x).trace

/-- **Step 1.** The two conditional laws are finite kernels on the curves for which they are used. -/
def Kern (k : ℝ) (w : Word) : Prop :=
  (∃ κ : Kernel Curve Curve, IsFiniteKernel κ ∧ ∀ x, Lft x → κ x = lawR k w x) ∧
  ∃ κ : Kernel Curve Curve, IsFiniteKernel κ ∧ ∀ y, Rgt y → κ y = lawL k w y

/-- **Step 2.** Every model has a box in each window. -/
def BoxEx : Prop := ∀ a θ : ℝ, 0 < a → 0 < θ → θ < Real.pi / 8 → ∀ γ, ModelIn a θ γ → ∀ e, ∃ G, Fits a θ G (turn e γ)

/-- **Step 3.** The longer left test is contained in the left test, and leaves room; the record is close to the curve. -/
def LeftIn : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (ρ₁ : ℝ) (N : ℕ) (ε : ℕ → ℝ), 0 < ρ₁ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, N ≤ n → (∀ x ∈ LongL a ρ₁ n γ, Lft x → x ∈ Short a σ γ G n ∧ Roomy a θ n x) ∧
        ∀ x ∈ Short a σ γ G n, dist (reading n G x) x ≤ ε n

/-- **Step 4.** The measurable completion of the left record. -/
def LFill : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ N : ℕ, ∀ n, N ≤ n → ∃ fil : Curve → Curve, Measurable fil ∧
      ∀ x ∈ Short a σ γ G n, Lft x → fil (reading n G x) ∈ Short a σ γ G n ∧
        Filled a θ n (fil (reading n G x)) ∧ reading n G (fil (reading n G x)) = reading n G x

/-- **Step 5.** The measurable completion of the right record. -/
def RFill : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∃ N : ℕ, ∀ n, N ≤ n →
  ∃ fil : Curve → Curve, Measurable fil ∧ ∀ y ∈ RightT a θ n, Rgt y →
    fil (recR θ n y) ∈ RightT a θ n ∧ Rgt (fil (recR θ n y)) ∧ recR θ n (fil (recR θ n y)) = recR θ n y

/-- **Step 6.** The law of the right record given two left curves with the same record, the second one with room. -/
def Fwd (k : ℝ) (w : Word) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (M : ℝ≥0∞) (N : ℕ), M ≠ ∞ ∧ ∀ n, N ≤ n →
      ∀ x ∈ Short a σ γ G n, ∀ z ∈ Short a σ γ G n, Lft x → Lft z → Roomy a θ n z → reading n G x = reading n G z →
        ((lawR k w x).restrict (RightT a θ n)).map (recR θ n) ≤
          M • ((lawR k w z).restrict (RightT a θ n)).map (recR θ n)

/-- **Step 7.** The law of the left record given two right curves with the same record. -/
def Bwd (k : ℝ) (w : Word) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 →
  ∀ γ : End → Curve, (∀ e, ModelIn a θ (γ e)) → ∀ G : End → EndBox, (∀ e, Fits a θ (G e) (turn e (γ e))) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (M : ℝ≥0∞) (N : ℕ), M ≠ ∞ ∧ ∀ n, N ≤ n →
      ∀ y ∈ RightT a θ n, ∀ y' ∈ RightT a θ n, Rgt y → Rgt y' → recR θ n y = recR θ n y' →
        ((lawL k w y).restrict (Short a σ γ G n)).map (reading n G) ≤
          M • ((lawL k w y').restrict (Short a σ γ G n)).map (reading n G)

/-- **Step 8.** The right test `RightD` is contained in the present one, and the right curves are right curves. -/
def RightIn (k : ℝ) (w : Word) : Prop := (∀ x, Lft x → ∀ᵐ y ∂lawR k w x, Rgt y) ∧
  ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
    ∀ y ∈ RightD a θ ρ₀ n, Rgt y → y ∈ RightT a θ n

end IGBlueprint.Lib.N14_1FinTrc
