import IGBlueprint.Lib.N78_MxwTxt
import IGBlueprint.Lib.N27_3FinNest
import IGBlueprint.Lib.StrongMarkovWord

/-!
# Node 78.1: four open steps for `ChordStepB`

Let `y` be the line `X` up to the stop. Its **head chart** maps the half plane onto what `y` leaves, with the target at infinity; the rest of `X` is the image of a chord `c` with the
word `headWord S w y`, drawn from the field in this chart. A **tip chart** `F` maps the half plane onto the component at the tip of what `y` AND the three lines leave, with the
target on the edge.

* `HeadStep` (law, one line `X`, no other lines): the head chart, and `c` up to the edge of a nest is a function of the field in the nest and of `y`.
* `VanishStep` (local sets): near a real point where the head chart stays off the lines, the harmonic part of the record and that of `y` alone have the same boundary values.
* `RepStep` (measure): the harmonic part of the record is a locally integrable function.
* `SameStep` (one fixed record, one law `κ` of the field): the flow line in the tip chart and the rest of `X` agree up to the edge. This uses node 4.1 for the pair of charts.

`chordStepB_of` (`Lib/N78_Mxw`): the four steps give `ChordStepB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxw
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf

attribute [-instance] IGBlueprint.curveTopology

/-! ### The chart, the argument and the word after the head -/

/-- The chart of what the head `y` leaves, from the half plane, with the target at infinity. -/
def headChart : Stop → Curve → SphereMap
  | none, _ => id
  | some _, y => StrongMarkov.segChart y

/-- The word of the rest in this chart. -/
def headWord : Stop → Word → Curve → Word
  | none, w, _ => w
  | some _, w, y => StrongMarkov.segWord w y

/-- The argument of the derivative of this chart which vanishes at infinity. -/
def headArg (S : Stop) (y : Curve) : ℂ → ℝ :=
  Classical.epsilon fun a => Lift H (localCoord (headChart S y)) a ∧ Tendsto a (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)

/-- The line goes on after the stop, from a point of the open half plane. -/
def goes : Stop → Curve → Prop
  | none, _ => True
  | some S, c => c ∈ S.live ∧ (S.cut c).finish ∈ half

/-- `f`, `a`, `v` are chart, argument and word after the head `y` of a line with the word `w`. -/
def HeadOK (w : Word) (y : Curve) (f : SphereMap) (a : ℂ → ℝ) (v : Word) : Prop :=
  (y.Simple ∧ y.finish ∈ half ∨ y = Curve.const (pt 0)) ∧ y.start = pt 0 ∧ y.trace ⊆ closure half ∧
    v.ready ∧ Opens w y.finish v ∧ f (pt 0) = y.finish ∧ f pole = pole ∧
    (∃ z₀ ∈ H \ y.finiteTrace, Extended f half (pt '' connectedComponentIn (H \ y.finiteTrace) z₀)) ∧ Lift H (localCoord f) a

/-- The field in the chart `f` with the argument `a`. -/
def inFrame (q : ℝ) (f : SphereMap) (a : ℂ → ℝ) (h : HField) : HField := coordField hWin (localCoord f) a (chi q) h

/-- A line from `z` which stays in the closed half plane and ends on its boundary. -/
def LineOK (z : ℂ) (γ : Ray) : Prop := (Ray.limitPath hWin z γ).trace ⊆ closure half ∧ (Ray.limitPath hWin z γ).finish ∉ half

/-! ### The four steps -/

/-- **Open** (law). The Markov property of one line at a stop, with the field. In the head chart the rest is a chord `c` which is read in every nest from the field in the nest. -/
def HeadStep : Prop := ∀ q : ℝ, flowing q → ∀ w : Word, w.ready → ∀ S : Stop, S.good → ∃ c : HField → Curve,
  (∀ᵐ h ∂w.field q, let X := graphPath q w h
    let y := S.head X
    goes S X → HeadOK w y (headChart S y) (headArg S y) (headWord S w y) ∧
      (c h).start = pt 0 ∧ (c h).trace ⊆ closure half ∧ (c h).map (headChart S y) = S.rest X) ∧
  ∀ N : Nest, N.valid → ∃ Γ : Curve → Fld N.middle.inside → Curve, ∀ᵐ h ∂w.field q, let X := graphPath q w h
    let y := S.head X
    goes S X → atOpening N q (headWord S w y) (Γ y) ∧
      Γ y (restrictField N.middle.inside (inFrame q (headChart S y) (headArg S y) h)) = (c h).through N.inner.edge.trace

/-- **Open** (local sets). Off the three lines the harmonic part `g` of the record has the boundary values of the word after the head: on the sides of the head and on
the wall, in the head chart, also at the marks. -/
def VanishStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    let w := movingWord p j
    let K := three p j σ zm zh Cn
    let R := record p j σ zm zh Cn S
    ∀ᵐ h ∂w.field p.q, S.alive (threeTrace zm zh (K h)) (graphPath p.q w h) →
      let y := (R h).2
      ∀ x r : ℝ, 0 < r → (∀ u ∈ H, ‖u - x‖ < r → localCoord (headChart S y) u ∉ recSet zm zh (R h)) →
        Tendsto (fun u => g (R h) (localCoord (headChart S y) u) - chi p.q * headArg S y u - (headWord S w y).mean p.q u) (𝓝[H] (x : ℂ)) (𝓝 0)

/-- **Open** (measure). The harmonic part of the record is given by a function. (If not, the conditional mean of the field would be one fixed distribution with positive
probability. But the circle means of the field at `zm` have unbounded variance, and given the record they have bounded variance, as `L` starts at `zm`.) -/
def RepStep : Prop := ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H → ∀ Cn : HField → Curve,
  Continued' p j σ zm zh Cn → ∀ S : Stop, S.good → ∀ g, RecValued p j σ zm zh Cn S g →
    ∀ᵐ h ∂(movingWord p j).field p.q, ∀ φ : HTest, regular hWin (g (record p j σ zm zh Cn S h)) φ = ∫ u, g (record p j σ zm zh Cn S h) u * φ u

/-- **Open** (one fixed record). `y` is the head with its chart `f₁`, argument `a₁`, word `w₁`; `k` are the three lines; `f` is a chart at the tip with target on the edge
`E`, with argument `a` and word `v`, and `κ` is a law of the field for which the field in the chart `f` has the law of `v`. If `c` is read in countably many nests from the field in the chart
`f₁`, then the image of `c` and the image of the flow line of `v` agree up to the edge. -/
def SameStep : Prop := ∃ 𝒩 : Set Nest, 𝒩.Countable ∧ (∀ N ∈ 𝒩, N.valid) ∧ ∀ q : ℝ, flowing q →
  ∀ (w w₁ v : Word) (y : Curve) (zm zh : ℂ) (k : Three) (E : Set Sph) (f₁ f : SphereMap) (a₁ a : ℂ → ℝ) (g : ℂ → ℝ),
    -- the picture
    zm ∈ H → zh ∈ H → LineOK zm k.1 → LineOK zh k.2.2 → IsClosed E → GoesOn zm k → EdgeOK zm zh k E → Disjoint y.trace E → HeadOK w y f₁ a₁ w₁ →
    -- the chart at the tip
    v.ready → Opens w y.finish v → f (pt 0) = y.finish → f pole ∈ E →
    (∃ z₀ ∈ H \ recSet zm zh (k, y), Extended f half (pt '' connectedComponentIn (H \ recSet zm zh (k, y)) z₀)) → Lift H (localCoord f) a →
    (∀ u ∈ H, v.mean q u = g (localCoord f u) - chi q * a u) →
    -- the boundary values in the head chart
    (∀ x r : ℝ, 0 < r → (∀ u ∈ H, ‖u - x‖ < r → localCoord f₁ u ∉ recSet zm zh (k, y)) →
      Tendsto (fun u => g (localCoord f₁ u) - chi q * a₁ u - w₁.mean q u) (𝓝[H] (x : ℂ)) (𝓝 0)) →
    -- the field and the chord
    ∀ κ : Measure HField, IsProbabilityMeasure κ → κ.map (inFrame q f a) = v.field q → ∀ c : HField → Curve,
      (∀ᵐ h ∂κ, (c h).start = pt 0 ∧ (c h).trace ⊆ closure half) →
      (∀ N ∈ 𝒩, ∃ G : Fld N.middle.inside → Curve, atOpening N q w₁ G ∧
        ∀ᵐ h ∂κ, G (restrictField N.middle.inside (inFrame q f₁ a₁ h)) = (c h).through N.inner.edge.trace) →
      ∀ᵐ h ∂κ, ((c h).map f₁).through E = ((graphPath q v (inFrame q f a h)).map f).through E

end IGBlueprint.Lib.N78_Mxw
