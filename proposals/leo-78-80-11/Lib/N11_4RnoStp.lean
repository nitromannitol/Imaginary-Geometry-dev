import IGBlueprint.Lib.N11_4RnoDefs
import IGBlueprint.Lib.N11_1RepConv

/-! # Node 11.4, `NearOrd`: the parts of `RimStep`

`F s` is the centred map of the stage at the time `s` and `Inv s` its inverse; `[lo s, hi s]` is the image of the path up to `s`, the tip is at `0`.
`StandStep` speaks of one time `s` only: the boundary values of `Inv s`. `FlowStep` and `ShoreStep` speak of one component `O` off the record and
of its chart `Y`, the limit of the maps `(F s - v s) / c s` as `s` increases to `τ`. A point `x` of the chart is SEEN at the time `s` at `q` (`View`) if
the two charts `Y` and `F s` fit together at `x` and `q`, and `O` fills a half ball at `q`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open QuantumZipper (fwdMapInv)

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep (off bm bp Last tail)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

/-- The left and the right end of the image of the path at the time `s`. -/
def lo (a : Stage) (s : ℝ≥0) : ℝ := bm a.toDrive.realDriver s
def hi (a : Stage) (s : ℝ≥0) : ℝ := bp a.toDrive.realDriver s

/-- The inverse of the centred map. -/
def Inv (a : Stage) (s : ℝ≥0) : ℂ → ℂ := fwdMapInv a.toDrive.realDriver s

/-- **The boundary values of the inverse map at the time `s`.** To the left of the tip the time `t q` of the point increases, to the right it
decreases; off `[lo, hi]` the boundary value `V q` is a real point off the path. -/
structure Stand (a : Stage) (s : ℝ≥0) (t : ℝ → ℝ≥0) (V : ℝ → ℝ) : Prop where
  path : ∀ q ∈ Ioo (lo a s) (hi a s), q ≠ 0 → 0 < t q ∧ t q < s ∧ Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 (a.η (t q)))
  ends : ∀ q : ℝ, q = lo a s ∨ q = 0 ∨ q = hi a s → ∃ u ≤ s, Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 (a.η u))
  free : ∀ q ∉ Icc (lo a s) (hi a s), Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 (V q : ℂ)) ∧ ∀ u ≤ s, a.η u ≠ (V q : ℂ)
  incL : StrictMonoOn t (Ioo (lo a s) 0)
  decR : StrictAntiOn t (Ioo 0 (hi a s))
  neg : ∀ q < lo a s, V q < 0
  pos : ∀ q, hi a s < q → 0 < V q
  monoL : StrictMonoOn V (Iio (lo a s))
  monoR : StrictMonoOn V (Ioi (hi a s))
  dens : ∀ x y : ℝ, x < y → Ioo x y ⊆ Ioo (lo a s) 0 ∨ Ioo x y ⊆ Ioo 0 (hi a s) → ∃ u ∈ Ioo x y, 0 < (a.η (t u)).im

/-- (1) The boundary values at one time. -/
def StandStep : Prop := ∀ (w : Word) (a : Stage) (s : ℝ≥0), Fine w a → 0 < s → (s : ℝ≥0∞) < a.life → ∃ t V, Stand a s t V

/-- The point `x` of the chart `Y` is seen at the time `s` at the point `q`. -/
structure View (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (s : ℝ≥0) (x q : ℝ) : Prop where
  back : Tendsto (fun ζ => a.toDrive.centered s (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 (q : ℂ))
  forth : Tendsto (fun ζ => Y (Inv a s ζ)) (𝓝[H] (q : ℂ)) (𝓝 (x : ℂ))
  sub : ∃ r > 0, ∀ ζ ∈ ball (q : ℂ) r ∩ H, Inv a s ζ ∈ O

/-- `x` is seen at a point which is neither the tip nor an end. -/
def Good (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (x : ℝ) : Prop :=
  ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q ∧ q ≠ lo a s ∧ q ≠ 0 ∧ q ≠ hi a s

/-- **The seen points in the course of the time.** -/
structure Flow (a : Stage) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) (v c : ℝ≥0 → ℝ) : Prop where
  keep : ∀ (s s' : ℝ≥0) (x q : ℝ), s ≤ s' → (s' : ℝ≥0∞) < τ → View a O Y s x q → ∃ q', View a O Y s' x q' ∧ (q < lo a s → q' < lo a s') ∧
    (lo a s < q → lo a s' < q') ∧ (q < 0 → q' < 0) ∧ (0 < q → 0 < q') ∧ (q < hi a s → q' < hi a s') ∧ (hi a s < q → hi a s' < q')
  near : ∀ (s : ℝ≥0) (x q : ℝ), (s : ℝ≥0∞) < τ → View a O Y s x q → ∀ ε > 0, ∃ δ > 0, ∀ x', |x' - x| < δ → ∃ q', |q' - q| < ε ∧ View a O Y s x' q'
  hit : ∀ (s : ℝ≥0) (x q : ℝ), (s : ℝ≥0∞) < τ → View a O Y s x q → ∀ ε > 0, ∃ δ > 0, ∀ q', |q' - q| < δ → ∃ x', |x' - x| < ε ∧ View a O Y s x' q'
  ord : ∀ (s : ℝ≥0) (x x' q q' : ℝ), (s : ℝ≥0∞) < τ → View a O Y s x q → View a O Y s x' q' → x < x' → q < q'
  norm : ∀ (x : ℝ) (q : ℝ≥0 → ℝ), (∀ᶠ s in tail τ, View a O Y s x (q s)) → Tendsto (fun s => (q s - v s) / c s) (tail τ) (𝓝 x)
  fin : ∃ E : Finset ℝ, ∀ x ∉ E, Good a O Y τ x

/-- (2) The seen points of a component. All but finitely many points are good. -/
def FlowStep : Prop := ∀ (w : Word) (a : Stage) (T τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ) (v c : ℝ≥0 → ℝ), Fine w a → 0 < T →
  T ≤ a.life → (∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z) → Last a T O τ → IGBlueprint.Lib.N11_1Rep.Frame a O τ Y l v c → Flow a O Y τ v c

/-- **The limits at all points of the chart**, also at infinity. -/
structure Shore (a : Stage) (T : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (τ : ℝ≥0∞) : Prop where
  land : ∀ x : ℝ, ∃ g : Sph, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 g) ∧
    ((∀ r : ℝ, g = realPt r → realPt r ∈ (cutE a T).trace) ∨ ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q)
  top : ∃ g : Sph, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 g)
  miss : ∀ (s : ℝ≥0) (x q r : ℝ) (t : ℝ≥0), (s : ℝ≥0∞) < τ → View a O Y s x q → Tendsto (Inv a s) (𝓝[H] (q : ℂ)) (𝓝 (r : ℂ)) → (∀ u ≤ s, a.η u ≠ (r : ℂ)) →
    (t : ℝ≥0∞) ≤ T → a.η t = (r : ℂ) → (t : ℝ≥0∞) = T ∨ (t : ℝ≥0∞) = τ

/-- (3) The limits at the points which are not seen: there the points tend to the end of the path, or to infinity. -/
def ShoreStep : Prop := StandStep → FlowStep → ∀ (w : Word) (a : Stage) (T τ : ℝ≥0∞) (O : Set ℂ) (Y : ℂ → ℂ) (l : ℂ → ℝ) (v c : ℝ≥0 → ℝ),
  Fine w a → 0 < T → T ≤ a.life → (∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z) → Last a T O τ → IGBlueprint.Lib.N11_1Rep.Frame a O τ Y l v c →
  Shore a T O Y τ

end IGBlueprint.Lib.N11_4Rno
