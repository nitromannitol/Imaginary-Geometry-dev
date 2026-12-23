import IGBlueprint.Lib.N11_1RepAsmC

/-! # Node 11.4, `NearOrd`: the boundary of a component off a record, in the order of the chart

`Rim` describes the boundary of a component `O` of the half-plane off the path of a stage, read in the chart `Y` onto the half-plane.
Off a finite set every boundary point of the chart is a FREE point of the real line, or a point of the path seen from its LEFT or from its
RIGHT side. (A point on a side may lie on the real line: an excursion can touch the opposite ray, even infinitely often. The points of the
side in the open half-plane are dense in it.) From left to right one meets: the free points on the negative ray in their order, the left side in the
order of the time, the right side against the order of the time, the free points on the positive ray in their order. (Each of the four may
be empty: a component which is swallowed on the right has only the right side and an interval of the positive ray.)
On the free part the mean has the heights of the word, on the two sides of the path two constants which depend on `k` only. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep (off Mean)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

/-- The boundary of the component `O` in the chart `Y`. `G x` is the boundary point at `x`, `θ x` its time if it lies on the path; `L` and
`R` are the points on the left and on the right side of the path. -/
structure Rim (k cL cR : ℝ) (w : Word) (a : Stage) (T : ℝ≥0∞) (O : Set ℂ) (m : ℂ → ℝ) (Y : ℂ → ℂ) (b l : ℂ → ℝ) (Bad : Finset ℝ)
    (h : ℝ → ℝ) (G : ℝ → Sph) (θ : ℝ → ℝ≥0) (L R : Set ℝ) : Prop where
  side : IGBlueprint.Lib.N11_1Rep.Side k w (cutE a T) O m Y b l Bad h
  land : ∀ x : ℝ, Tendsto (fun ζ => pt (Function.invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 (G x))
  top : ∃ g : Sph, Tendsto (fun ζ => pt (Function.invFunOn Y O ζ)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 g)
  free : ∀ x ∉ Bad, x ∉ L → x ∉ R → ∃ v : ℝ, G x = realPt v ∧ v ∉ w.marks ∧ realPt v ∉ (cutE a T).trace ∧ h x = w.heights k v
  strand : ∀ x ∉ Bad, x ∈ L ∪ R → 0 < θ x ∧ (θ x : ℝ≥0∞) < T ∧ G x = pt (a.η (θ x)) ∧ (T ≠ ⊤ → a.η T.toNNReal ≠ a.η (θ x))
  dens : ∀ x y : ℝ, x < y → Ioo x y ⊆ L ∨ Ioo x y ⊆ R → ∃ u ∈ Ioo x y, u ∉ Bad ∧ 0 < (a.η (θ u)).im
  valL : ∀ x ∉ Bad, x ∈ L → h x = cL
  valR : ∀ x ∉ Bad, x ∈ R → h x = cR
  bad : ∀ x ∈ Bad, ∀ v : ℝ, G x = realPt v → v ∈ w.marks ∨ realPt v ∈ (cutE a T).trace
  opL : IsOpen L
  opR : IsOpen R
  sep : ∀ x ∈ L, ∀ y ∈ R, x < y
  incL : ∀ x ∉ Bad, ∀ y ∉ Bad, x ∈ L → y ∈ L → x < y → θ x < θ y
  decR : ∀ x ∉ Bad, ∀ y ∉ Bad, x ∈ R → y ∈ R → x < y → θ y < θ x
  mono : ∀ x ∉ Bad, ∀ y ∉ Bad, x ∉ L ∪ R → y ∉ L ∪ R → ∀ u v : ℝ, G x = realPt u → G y = realPt v → x < y → u < v
  neg : ∀ x ∉ Bad, ∀ y ∈ L ∪ R, x ∉ L ∪ R → ∀ v : ℝ, G x = realPt v → v < 0 → x < y
  pos : ∀ x ∉ Bad, ∀ y ∈ L ∪ R, x ∉ L ∪ R → ∀ v : ℝ, G x = realPt v → 0 < v → y < x

/-- **The boundary of the components off a record.** 11.1 only, one chord. -/
def RimStep : Prop := ∀ k : ℝ, ordinary k → ∃ cL cR : ℝ, ∀ (w : Word) (a : Stage) (T : ℝ≥0∞) (m : ℂ → ℝ), w.ready → Fine w a →
  T ≤ a.life → Mean k w a T m → ∀ z₀ ∈ off (cutE a T), ∃ Y b l Bad h G θ L R,
    Rim k cL cR w a T (connectedComponentIn (off (cutE a T)) z₀) m Y b l Bad h G θ L R

end IGBlueprint.Lib.N11_4Rno
