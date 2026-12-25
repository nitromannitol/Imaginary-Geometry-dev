import MoT.S03F1Def
import MoT.SrfFan
import MoT.SrfCut

/-!
# Words for the numbered statements of Section 11 (text §11, "Two matched boundary roots")

* the model fields `G - θ log|z|`, with `G` pinned on the unit (semi)circle;
* gauges, the zoom at a root, the charts in which a gauge is one;
* `Matches`: the text's "a cut matches" (§13, first paragraph), used from 11.6 on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Model fields and windows -/

/-- `G - θ log|z|` on `ℍ`: `G` free with free boundary, pinned on the unit semicircle. -/
def modelH (θ : ℝ) : Measure HField :=
  (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map fun G =>
    G + regular hWin fun z => -θ * Real.log ‖z‖

/-- `G - θ log|z|` on `ℂ`: `G` the whole-plane field pinned on the unit circle. -/
def modelC (θ : ℝ) : Measure PlaneField :=
  (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)).map fun G =>
    G + regular ⊤ fun z => -θ * Real.log ‖z‖

/-- The part of `U` at distance less than `r` from `0`. -/
def ballWin (U : Window) (r : ℝ) : Window := win (Metric.ball 0 r ∩ points U)

/-- The field on radius `r` about the root `0`. -/
def near {U : Window} (r : ℝ) (h : Fld U) : Fld (ballWin U r) := restrictField (ballWin U r) h

/-- The field on `ℍ` seen from the real point `x`: the root is moved to `0`. -/
def atRoot (γ x : ℝ) (h : HField) : HField := chg γ hWin (fun z => z + x) h

/-! ## Gauges and zooms -/

/-- What is made equal to one: the length of the bank `s` next to the root, or the area of the half-disk
about the root. -/
inductive Gauge
  | len (s : Side)
  | area

/-- How the gauge grows when `b` is added to the field: `e^{γ b/2}` for length, `e^{γ b}` for area. -/
def Gauge.rate (γ : ℝ) : Gauge → ℝ
  | .len _ => γ / 2
  | .area => γ

/-- The size of the part at distance at most `a` from the root `0`, read from the field on the open set
`D` alone (`D = univ`: from the whole field). -/
def Gauge.size (γ : ℝ) (g : Gauge) (D : Set ℂ) (h : HField) (a : ℝ) : ℝ≥0∞ :=
  match g with
  | .len s => qLenOn γ {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ D} h {x | 0 < s.sign * x ∧ s.sign * x ≤ a}
  | .area => qArea γ (restrictField (win (D ∩ H)) h) (Metric.ball 0 a)

/-- The area of the disk of radius `a` about the root, for a field on the plane, read on `D ∖ {0}`. -/
def discSize (γ : ℝ) (D : Set ℂ) (h : PlaneField) (a : ℝ) : ℝ≥0∞ :=
  qArea γ (restrictField (win (D \ {0})) h) (Metric.ball 0 a)

/-- The first `a` in `(0, r)` at which the size `m` is attained; `1` if there is none (the "default" of
the text). -/
def scaleOf (A : ℝ → ℝ≥0∞) (r : ℝ≥0∞) (m : ℝ≥0∞) : ℝ :=
  if {a : ℝ | 0 < a ∧ ENNReal.ofReal a < r ∧ A a = m}.Nonempty then
    sInf {a : ℝ | 0 < a ∧ ENNReal.ofReal a < r ∧ A a = m} else 1

/-- Add `b` to the field and use the chart `u ↦ ε u`: `h(ε u) + Q log ε + b`. -/
def rescale (γ ε b : ℝ) {U : Window} (h : Fld U) : Fld U := shift (chg γ U (mulChart ε) h) b

/-- `ε` for the height `b`: the size within `ε` of the root is `e^{-γb/2}` (length) or `e^{-γb}` (area)
before `b` is added. Everything is read from the field on radius `r`. -/
def zoomScale (γ : ℝ) (g : Gauge) (r b : ℝ) (h : HField) : ℝ :=
  scaleOf (g.size γ (Metric.ball 0 r) h) (ENNReal.ofReal r) (ENNReal.ofReal (Real.exp (-g.rate γ * b)))

/-- **The zoom at the root `0`** (text §11.1, "length zoom"): add `b`, and dilate so that the gauge is
one. The gauge is read from the field on radius `r`. -/
def zoom (γ : ℝ) (g : Gauge) (r b : ℝ) (h : HField) : HField := rescale γ (zoomScale γ g r b h) b h

/-- The zoom at the root `0` of a field on the plane, with the area of the disk as gauge. -/
def zoomC (γ r b : ℝ) (h : PlaneField) : PlaneField :=
  rescale γ (scaleOf (discSize γ (Metric.ball 0 r) h) (ENNReal.ofReal r)
    (ENNReal.ofReal (Real.exp (-γ * b)))) b h

/-- The chart in which the gauge is one: for the gauge `len .left` the "unit left chart",
`ν([-1,0]) = 1`. -/
def unitChart (γ : ℝ) (g : Gauge) (h : HField) : HField :=
  rescale γ (scaleOf (g.size γ univ h) ⊤ 1) 0 h

def unitChartC (γ : ℝ) (h : PlaneField) : PlaneField :=
  rescale γ (scaleOf (discSize γ univ h) ⊤ 1) 0 h

/-- The thick wedge of weight `W` in the chart in which the gauge `g` is one. -/
def unitWedge (γ W : ℝ) (g : Gauge) : Measure HField := (thickField γ W).map (unitChart γ g)

/-- The cone of weight `W` in the chart in which the unit disk has area one. -/
def unitCone (γ W : ℝ) : Measure PlaneField := (coneField γ W).map (unitChartC γ)

/-- The uniform law on `[N, 2N]`: the text's height `b_N` (formula `eq:uniform`). -/
def heightLaw (N : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Icc N (2 * N))

/-! ## A cut that matches (text §13, first paragraph) -/

/-- The two lists of the pieces on the left and on the right of the curve, in all beads. -/
def IsCut (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  ∀ s, (d s).Of γ half (walls (sideOf s)) r

/-- The real points under the outer bank points at the distances `B` in the chart `F`. -/
def outerImage (F : SphereMap) (s : Side) (B : Set ℝ) : Set ℝ :=
  {v | ∃ x ∈ B, F (realPt (s.sign * x)) = realPt v}

/-- **"A cut matches"**: "the exterior lengths are the actual restrictions and the two inner lengths agree
all along the seam, with common finite initial lengths ... We also require nullity of contacts for both
measures involved, diffuse full support, and actual restriction of fields and areas with no area lost."
The restriction of the fields is in `CutData.Of`. The inner lengths of a contact are zero by the
definition of `bankPos`, which adds the lengths of the open banks of the pieces only. -/
structure Matches (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  /-- the two inner lengths agree along the seam; initial lengths are finite -/
  seam : Matched γ (d .left) .right (d .right) .left
  /-- the outer length of a piece is the ambient length -/
  outer : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
      bankLen γ g s B = qLen γ h (outerImage ((d s).piece m).F s B)
  /-- contacts of the curve with the real line have no length; the length exists as a limit, so that this is
  not the default value `0` -/
  contact : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧ qLen γ h (c 0).realTrace = 0
  /-- the area of a piece is the ambient area -/
  area : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ H, MeasurableSet B → qArea γ g B = qArea γ h (localCoord ((d s).piece m).F '' B)
  /-- no area is lost on the curve; the area exists as a limit, so that this is not the default value `0` -/
  lost : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0
  /-- lengths have no atoms and full support -/
  diffuse : ∀ s m l' g, (d s).out m = some (l', g) → ∀ t, diffuseSupport (Ioi 0) (bankLen γ g t)

/-- Almost surely the lists of pieces exist, and the cut matches, whatever lists are taken. -/
def CutMatches (γ : ℝ) (P : Measure (RawChain (Dec hWin 1))) : Prop :=
  ∀ᵐ r ∂P, (∃ d, IsCut γ r d) ∧ ∀ d, IsCut γ r d → Matches γ r d

end MoT.Anc
