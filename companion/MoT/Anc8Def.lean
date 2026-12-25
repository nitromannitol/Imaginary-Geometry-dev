import MoT.S08CDef
import MoT.Anc6Def
import MoT.LevRegenDef

/-!
# Words for the numbered statements of Section 8 (text §8, "Which components are observed")

The strip direction is that of the reverse exploration: the *closing* point of a component is at `-∞` and
the *opening* point at `+∞`.
* `LensChart`: a strip chart of the component between two consecutive contacts of the ray with its
  translate; `RayGap`: the gaps of the ray; `cutCoord`: the larger of the two numbers `eq:ends`;
* `ArcChart`: a strip chart of the component cut off by one excursion of the chord; `ArcGap`: the
  excursions of the chord completed by a given time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc8

/-- The points of the open strip. -/
def S : Set ℂ := points quantumStrip

/-- The two ends of the strip and the filter of a boundary point `x + iy`, seen from the open strip. -/
def endNeg : Filter ℂ := comap Complex.re atBot ⊓ 𝓟 S
def endPos : Filter ℂ := comap Complex.re atTop ⊓ 𝓟 S
def edge (x y : ℝ) : Filter ℂ := 𝓝[S] ((x : ℂ) + y * Complex.I)

/-- `x` is a strictly decreasing continuous parametrization of the whole line by the interval `(s, s')`. -/
structure Runs (x : ℝ → ℝ) (s s' : ℝ) : Prop where
  anti : StrictAntiOn x (Ioo s s')
  cont : ContinuousOn x (Ioo s s')
  onto : x '' Ioo s s' = univ

/-! ## The ray and its translate -/

/-- Two **consecutive** contacts `ξ(sᵢ) = ξ(uᵢ) + 2πi`, `i = 0, 1`, of the lift `ξ = -l` of the inward ray
with its translate, in the order of inward time. (In terms of the lift `l` of the outward ray this is
`l(uᵢ) = l(sᵢ) + 2πi`.) -/
structure Consecutive (l : ℝ → ℂ) (s₀ u₀ s₁ u₁ : ℝ) : Prop where
  first : (u₀, s₀) ∈ S08C.contactPairs l
  second : (u₁, s₁) ∈ S08C.contactPairs l
  lt : s₀ < s₁
  none : ∀ x ∈ S08C.contactPairs l, x.2 ∉ Ioo s₀ s₁

/-- **A strip chart of the lifted component between two consecutive contacts**, from the closing point `q`
at `-∞` to the opening point `p` at `+∞`. The lower side `y = 0` is run by `ξ = -l` on `(s₀, s₁)`, the upper
side `y = π` by `ξ + 2πi` on `(u₀, u₁)`; `x₁(s)`, `x₂(u)` are the horizontal coordinates. The chart of the
physical component is `exp ∘ Ψ`. -/
structure LensChart (l : ℝ → ℂ) (s₀ u₀ s₁ u₁ : ℝ) (Ψ : ℂ → ℂ) (x₁ x₂ : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ Ψ S
  inj : InjOn (fun z => Complex.exp (Ψ z)) S
  run₁ : Runs x₁ s₀ s₁
  run₂ : Runs x₂ u₀ u₁
  low : ∀ s ∈ Ioo s₀ s₁, Tendsto Ψ (edge (x₁ s) 0) (𝓝 (-l s))
  up : ∀ u ∈ Ioo u₀ u₁, Tendsto Ψ (edge (x₂ u) π) (𝓝 (-l u + 2 * π * Complex.I))
  neg : Tendsto Ψ endNeg (𝓝 (-l s₁))
  pos : Tendsto Ψ endPos (𝓝 (-l s₀))

/-- `x(min(v, s))`, with the value `-∞` at the closing time `s`. -/
def upTo (x : ℝ → ℝ) (s v : ℝ) : EReal := if v < s then (x v : EReal) else ⊥

/-- The larger of the two coordinates `eq:ends` at the inward time `v`: `m(t)` of the text, `t = -v`. -/
def cutCoord (x₁ x₂ : ℝ → ℝ) (s₁ u₁ v : ℝ) : ℝ := (max (upTo x₁ s₁ v) (upTo x₂ u₁ v)).toReal

/-- The collisions of the ray: the inward times with angular gap `0` or `2π`. -/
def collisions (a : PlaneRay) : Set ℝ := {v | a.X v = 0 ∨ a.X v = 2 * π}

/-- **The components after `S₀`**, where `S₀` is the first collision at or after the reverse time zero. Each
is given by its gap `(v₀, v₁)` between two collisions. In inward time "after `S₀`" is `v₁ ≤ -S₀`, and this is
the same as `v₁ ≤ 0`, because `v₁` is a collision. -/
def RayGap (a : PlaneRay) : Type :=
  {g : ℝ × ℝ // g.1 < g.2 ∧ g.1 ∈ collisions a ∧ g.2 ∈ collisions a ∧
    (∀ v ∈ Ioo g.1 g.2, v ∉ collisions a) ∧ g.2 ≤ 0}

/-- Reverse order: the component closed last (in inward time) comes first. -/
def RayGap.before {a : PlaneRay} (g g' : RayGap a) : Prop := g'.1.2 < g.1.2

/-- `f` is the field of the component of the gap, in a lens chart, read on `ℍ` with the closing point at `0`
and the opening point at `∞`. -/
def RayGap.IsField (γ : ℝ) {a : PlaneRay} (h : PlaneField) (g : RayGap a) (f : HField) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ (∀ t, Complex.exp (l t) = a.η t) ∧
    ∃ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ ∧ max s₀ u₀ = g.1.1 ∧ max s₁ u₁ = g.1.2 ∧
      ∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧
        f = Anc6.ofStrip γ (chg γ quantumStrip (fun z => Complex.exp (Ψ z)) h)

/-! ## The chord and the real line -/

/-- The contact times of the chord with the real line: the zeros of the gap `V - W` of the driver. -/
def zeros (a : Stage) : Set ℝ≥0 := {t | a.V .right 0 t = a.W t}

/-- The excursions `(v₀, v₁)` of the chord completed by the time `T`. -/
def ArcGap (a : Stage) (T : ℝ≥0) : Type := {g : ℝ≥0 × ℝ≥0 // Lev.IsGap (zeros a) g.1 g.2 ∧ g.2 ≤ T}

/-- Reverse order: the component closed last comes first. -/
def ArcGap.before {a : Stage} {T : ℝ≥0} (g g' : ArcGap a T) : Prop := g'.1.1 < g.1.1

/-- The real end points `p = η(v₀)` (opening) and `q = η(v₁)` (closing) of the excursion. -/
def ArcGap.p {a : Stage} {T : ℝ≥0} (g : ArcGap a T) : ℝ := (a.η g.1.1).re
def ArcGap.q {a : Stage} {T : ℝ≥0} (g : ArcGap a T) : ℝ := (a.η g.1.2).re

/-- **A strip chart of the component cut off by the excursion**, the Jordan domain in `ℍ` between the arc
`η[v₀, v₁]` and the interval `[p, q]`; `q` is at `-∞` and `p` at `+∞`. The lower side is run by the arc, with
the coordinate `x(v)`; the upper side is the real interval, and `y(x) ∈ (p, q)` is the point at `x + πi`. -/
structure ArcChart {a : Stage} {T : ℝ≥0} (g : ArcGap a T) (F : ℂ → ℂ) (x y : ℝ → ℝ) : Prop where
  conf : Conf F quantumStrip hWin
  run : Runs x g.1.1 g.1.2
  low : ∀ v : ℝ≥0, v ∈ Ioo g.1.1 g.1.2 → Tendsto F (edge (x v) 0) (𝓝 (a.η v))
  anti : StrictAnti y
  cont : Continuous y
  onto : range y = Ioo g.p g.q
  up : ∀ r : ℝ, Tendsto F (edge r π) (𝓝 (y r))
  neg : Tendsto F endNeg (𝓝 (g.q : ℂ))
  pos : Tendsto F endPos (𝓝 (g.p : ℂ))

/-- The field of the component in the chart `F`, read on `ℍ` with `q` at `0` and `p` at `∞`; the real interval
is the left bank. -/
def chartField (γ : ℝ) (h : HField) (F : ℂ → ℂ) : HField :=
  Anc6.ofStrip γ (chg γ quantumStrip F h)

/-- The field with the constant which makes its average against `ρ` zero, in the chart `f`:
`h - (f^* h, ρ)`. This is "transporting the normalization" exactly. -/
def pinIn (γ : ℝ) {U V : Window} (f : ℂ → ℂ) (ρ : Test V) (h : Fld U) : Fld U :=
  shift h (-(chg γ V f h ρ))

end MoT.Anc8
