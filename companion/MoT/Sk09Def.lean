import MoT.Anc5Def
import MoT.S08GDef
import MoT.S08DDef
import MoT.SrfOpen

/-!
# Words for the pieces of Section 9 (text §9, "Taking the cone limit", `paper/parts/12-inward.tex`)

The inward ray is `s ↦ 1 / a.η s`, `a : PlaneRay` the library ray. Strip charts have the end `-∞` at `0` (closing) and `+∞` at `∞` (opening).

* the two experiments: `circleRay` (the field `h¹`, pinned on the unit circle) and `coneRay` (the cone), each with an independent ray;
* case `w ≥ k/2`: `slitField`, the field of the slit plane read on `ℍ`; `slitOne`, the same in the chart in which the unit half-disk has area one;
* case `w < k/2`: `SlitGap`, all gaps of the ray (`Anc8.RayGap`: those after `S₀` only), `gapField`; `nthBig`, the list `𝓛_ε` of the plan;
* `CutFuture`: what Lemma 6.2 gives at one cut; `ConeCoupling`: the coupling of `h¹ - b` with the cone;
* `SlitReads`, `GapReads`: the readings are Borel and do not depend on the choice of the charts; `GoodBeads`: lists determine the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7 Anc8

/-! ## The two experiments -/

/-- The field `h¹ = G - α₀ log|z|`, `G` pinned by its unit circle average, and an independent ray `SLE_k(w-2)`. -/
def circleRay (γ w : ℝ) : Measure (PlaneField × PlaneRay) :=
  (modelC (Q γ - w / (2 * γ))).prod (wpLaw (γ ^ 2) (w - 2) 0)

/-- The cone of weight `w` and an independent ray `SLE_k(w-2)`. -/
def coneRay (γ w : ℝ) : Measure (PlaneField × PlaneRay) := (coneField γ w).prod (wpLaw (γ ^ 2) (w - 2) 0)

/-- The inward ray `1 / a.η` as a curve, read backwards, from `0` to `∞`: the curve of `zipperOrientedLaw`. -/
def inwardCurve (a : PlaneRay) : Curve := (a.path.map invert).rev

/-! ## No collisions, `w ≥ k/2` -/

/-- A strip chart of the slit plane (`S08G.SlitChart`); it is unique up to horizontal translation. -/
def slitMap (a : PlaneRay) : ℂ → ℂ := Classical.epsilon (S08G.SlitChart a)

/-- The field of the slit plane, read on `ℍ` with `0 ↦ 0`, `∞ ↦ ∞`. -/
def slitField (γ : ℝ) (a : PlaneRay) (h : PlaneField) : HField := ofStrip γ (chg γ quantumStrip (slitMap a) h)

/-- The same "in its area-one chart". -/
def slitOne (γ : ℝ) (a : PlaneRay) (h : PlaneField) : HField := unitChart γ .area (slitField γ a h)

/-- **What Lemma 6.2 gives at one cut**, for the field `H` in the strip chart with the cut at `x = 0`: `𝒪` are the observations; the modes at
the cut are known, the rest of the field on `x > 0` (`fresh`, drift `d`) is an independent mixed field; area as in 3.1, no area on vertical
sections, finite area to the left of `x = 1`. -/
structure CutFuture (γ d : ℝ) {Ω : Type} (𝒪 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → Fld quantumStrip) : Prop where
  prob : IsProbabilityMeasure P
  le : 𝒪 ≤ mΩ
  meas : AEMeasurable H P
  modes : ∀ᵐ ω ∂P, GoodModes (H ω)
  known : ∀ n, ∃ a : Ω → ℝ, Measurable[𝒪] a ∧ (fun ω => mode n (H ω) 0) =ᵐ[P] a
  law : HasLawOn P (fun ω => fresh d (H ω)) mixField
  indep : Indep 𝒪 (MeasurableSpace.comap (fun ω => fresh d (H ω)) inferInstance) P
  area : ∀ᵐ ω ∂P, AreaReadings γ (H ω)
  sect : ∀ᵐ ω ∂P, ∀ x : ℝ, qArea γ (H ω) {z | z.re = x} = 0
  left : ∀ᵐ ω ∂P, qArea γ (H ω) {z | z.re ≤ 1} < ⊤

/-- **The reading `slitOne` is good**: it is a Borel function of ray and field, for all additive constants on one event, and does not depend
on the choice of the chart. -/
structure SlitReads (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PlaneRay) (h : Ω → PlaneField) : Prop where
  read : ∃ F : PlaneRay × PlaneField → HField, Measurable F ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ, slitOne γ (a ω) (shift (h ω) t) = F (a ω, shift (h ω) t)
  chart : ∀ᵐ ω ∂P, (∃ ψ, S08G.SlitChart (a ω) ψ) ∧ ∀ ψ, S08G.SlitChart (a ω) ψ → ∀ t : ℝ,
    unitChart γ .area (ofStrip γ (chg γ quantumStrip ψ (shift (h ω) t))) = slitOne γ (a ω) (shift (h ω) t)
  bead : ∀ᵐ ω ∂P, Bead.of γ (slitOne γ (a ω) (h ω)) = Bead.of γ (slitField γ (a ω) (h ω))

/-! ## Collisions, `w < k/2` -/

/-- **All components of the slit plane**: the gaps `(v₀, v₁)` between two collisions of the ray, in inward time. -/
def SlitGap (a : PlaneRay) : Type := {g : ℝ × ℝ // S08D.TimeGap (collisions a) g.1 g.2}

/-- The order from `0` to `∞`: the component closed last comes first. -/
def SlitGap.before {a : PlaneRay} (g g' : SlitGap a) : Prop := g'.1.2 < g.1.2

/-- `f` is the field of the component of the gap in a lens chart, read on `ℍ`: word for word `Anc8.RayGap.IsField`. -/
def SlitGap.IsField (γ : ℝ) {a : PlaneRay} (h : PlaneField) (g : SlitGap a) (f : HField) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ (∀ t, Complex.exp (l t) = a.η t) ∧
    ∃ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ ∧ max s₀ u₀ = g.1.1 ∧ max s₁ u₁ = g.1.2 ∧
      ∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧
        f = ofStrip γ (chg γ quantumStrip (fun z => Complex.exp (Ψ z)) h)

/-- The gaps after `S₀` are gaps. -/
def _root_.MoT.Anc8.RayGap.toSlit {a : PlaneRay} (g : RayGap a) : SlitGap a :=
  ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩

/-- A choice of the field of each component. -/
def gapField (γ : ℝ) {a : PlaneRay} (h : PlaneField) (g : SlitGap a) : HField := Classical.epsilon (g.IsField γ h)

/-- **The list `𝓛_ε`** of an ordered family of beads: entry `n` is the bead of area `> ε` with exactly `n` earlier beads of area `> ε`, "the entire
field in its half-area chart"; `none` if there is no such bead. -/
def nthBig (γ ε : ℝ) {ι : Type} (before : ι → ι → Prop) (f : ι → HField) (n : ℕ) : Option HField :=
  if H : ∃ i, ENNReal.ofReal ε < qArea γ (f i) univ ∧
      {j | before j i ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.Finite ∧
      {j | before j i ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.ncard = n then
    some (halfChart γ (f H.choose)) else none

/-- The list `𝓛_ε` of the components of the slit plane. -/
def slitBig (γ ε : ℝ) (a : PlaneRay) (h : PlaneField) : ℕ → Option HField :=
  nthBig γ ε SlitGap.before (gapField γ h (a := a))

/-- The entries of a labelled collection, their order and their fields. -/
abbrev Entry (r : RawChain HField) : Type := {i : ℕ // (r i).isSome}
def Entry.before {r : RawChain HField} (i j : Entry r) : Prop := lab r i.1 < lab r j.1
def Entry.field {r : RawChain HField} (i : Entry r) : HField := fieldAt r i.1

/-- The list `𝓛_ε` of a labelled collection. -/
def rawBig (γ ε : ℝ) (r : RawChain HField) : ℕ → Option HField := nthBig γ ε (Entry.before (r := r)) Entry.field

/-- **An ordered family of beads which its lists determine**: a strict total order; the areas are positive and finite, with the rules of 3.1 and
one half-area chart; only finitely many beads of area `> ε` come before a given one. -/
structure GoodBeads (γ : ℝ) {ι : Type} (before : ι → ι → Prop) (f : ι → HField) : Prop where
  irrefl : ∀ i, ¬ before i i
  trans : ∀ i j k, before i j → before j k → before i k
  total : ∀ i j, before i j ∨ i = j ∨ before j i
  read : ∀ i, AreaReadings γ (f i)
  pos : ∀ i, 0 < qArea γ (f i) univ ∧ qArea γ (f i) univ < ⊤
  half : ∀ i, ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ (f i) x = qArea γ (f i) univ / 2
  finite : ∀ ε : ℝ, 0 < ε → ∀ i, {j | before j i ∧ ENNReal.ofReal ε < qArea γ (f j) univ}.Finite

/-- **The readings of the components are good**: the lists are Borel functions of ray and field, for all additive constants on one event; each
component has a field, and its bead does not depend on the chart. -/
structure GapReads (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PlaneRay) (h : Ω → PlaneField) : Prop where
  read : ∀ ε : ℝ, 0 < ε → ∃ F : PlaneRay × PlaneField → ℕ → Option HField, Measurable F ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ, slitBig γ ε (a ω) (shift (h ω) t) = F (a ω, shift (h ω) t)
  chart : ∀ᵐ ω ∂P, ∀ g : SlitGap (a ω), g.IsField γ (h ω) (gapField γ (h ω) g) ∧
    ∀ f, g.IsField γ (h ω) f → Bead.of γ f = Bead.of γ (gapField γ (h ω) g)

/-! ## The coupling with the cone -/

/-- The part `|z| > e^{-D}` of the plane. -/
def outside (D : ℝ) : Window := win {z | Real.exp (-D) < ‖z‖}

/-- **The coupling of `h¹ - b` with the cone**, for all `b > 0` on one space. `hs` is the cone field, `h1 b` is a copy of `h¹`; in the chart
`z ↦ e^{D_b} z` the field `h1 b - b` is identical to `hs` on `|z| > e^{-D_b}`; `D_b → ∞`, and the areas of the ball `|z| ≤ e^{-D_b}` for both
fields tend to zero in probability. The curve is not in it: it is added as an independent factor. -/
structure ConeCoupling (γ w : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hs : Ω → PlaneField)
    (h1 : ℝ → Ω → PlaneField) (D : ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  cone : HasLawOn P hs (coneField γ w)
  circle : ∀ b, 0 < b → HasLawOn P (h1 b) (modelC (Q γ - w / (2 * γ)))
  time : ∀ b, 0 < b → AEMeasurable (D b) P
  pos : ∀ b, 0 < b → ∀ᵐ ω ∂P, 0 < D b ω
  far : ∀ᵐ ω ∂P, Tendsto (fun b => D b ω) atTop atTop
  agree : ∀ b, 0 < b → ∀ᵐ ω ∂P, restrictField (outside (D b ω)) (rescale γ (Real.exp (D b ω)) (-b) (h1 b ω)) =
    restrictField (outside (D b ω)) (hs ω)
  smallCone : ∀ ε : ℝ, 0 < ε → Tendsto (fun b => P {ω | ENNReal.ofReal ε ≤
    planeArea γ (hs ω) (Metric.closedBall 0 (Real.exp (-D b ω)))}) atTop (𝓝 0)
  smallCircle : ∀ ε : ℝ, 0 < ε → Tendsto (fun b => P {ω | ENNReal.ofReal ε ≤
    planeArea γ (rescale γ (Real.exp (D b ω)) (-b) (h1 b ω)) (Metric.closedBall 0 (Real.exp (-D b ω)))}) atTop (𝓝 0)

end MoT.Sk09
