import IGBlueprint.Lib.N11_4SdaDefs
import IGBlueprint.Lib.N11_4SdpSet
import IGBlueprint.Lib.N11_4RgdFam
import IGBlueprint.Lib.N11_4StrokesUp

/-! # Node 11.4, the walk side: `GoodStepW` cut into parts (words)

A walk is the picture of a pass along a wall `w` in a chart `φ` (`BedOf`): the pass beside the middle `x`, or beside the first walk `y`. The pass is drawn in strokes.
`Runs k t w c`: the cursor `c` is reached by whole strokes and connectors; every stroke stops at its first point of `dead t c.w`, where the word is `≤ -2`.
`Under … P c z b d`: the path `P` ends at the gate of the far box; it is the path of `c`, followed by `z`, a part of the next stroke with the path back `b`, and after it
the domain is `d`. The parts:

* `EnvStep` (measure): the walk is such a pass, for almost every environment; wall and chart are Borel functions of what is seen.
* `SeeStep` (measure): almost every walk lies in the pocket and has no interval of the wall near the boxed end.
* `OffStep` (geometry): in the tube of the far box the wall never stops the pass, and the gate does not meet the wall.
* `DetStep` (paths): the path up to the gate determines cursor and path back.
* `CodeStep` (measure): the graph of the domain after the gate is analytic.
* `LawStep` (measure): the Markov property at the gate, for one pass.

`N11_4SdgTop` proves `GoodStepW` from them. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N7_3Fin (St Fit)
open IGBlueprint.Lib.N11_4Strokes (upLaw)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open Strand (Based Tied)

variable {A : Scheme}

/-! ### A pass and the gate -/

/-- A chart in which a pass is seen. -/
structure Cht (φ : SphereMap) : Prop where
  inj : InjOn φ (closure half)
  ext : ∃ V : Region, Extended φ half V ∧ V ⊆ half

/-- The points of the wall at which a stroke stops. -/
def dead (t : Side) (w : Word) : Set Sph := {p | ∃ r : ℝ, 0 < r ∧ w.cum t r ≤ -2 ∧ p = realPt (t.sign * r)}

/-- The cursor after a whole stroke. -/
def nextC (k : ℝ) (c : Cursor) (a : Stage) : Cursor :=
  ⟨c.chart ∘ a.zipChart a.life.toNNReal, a.reword c.w a.life.toNNReal, a.active k c.h a.life.toNNReal, c.past.join (a.path.map c.chart), false⟩

/-- The cursors which a pass along the wall `w` can reach. -/
inductive Runs (k : ℝ) (t : Side) (w : Wall) : Cursor → Prop
  | zero (h : HField) : Runs k t w (Cursor.beginPass k t w h)
  | act (c : Cursor) (a : Stage) : Runs k t w c → c.w.ready → a ∈ N8_1Fin.Reg → Fit t c.w a → a.life < ⊤ →
      a.path.finish ∈ dead t c.w → a.path.trace ∩ dead t c.w ⊆ {a.path.finish} → Runs k t w (nextC k c a)
  | conn (c : Cursor) : Runs k t w c → ¬c.w.ready → c.w.sites t ∩ t.ray ≠ ∅ → Runs k t w (c.connect k t)

/-- The gate of the far box, seen in the strip. -/
def gt (Φ : Strand A) : Set Sph := {q | dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) q ∈ Φ.F₁.F.box.v}

/-- The path `P` ends at the gate within the stroke which begins at `c`. -/
structure Under (t : Side) (w : Wall) (φ : SphereMap) (Φ : Strand A) (P : Curve) (c : Cursor) (z b : Curve) (d : ChordData) : Prop where
  runs : Runs Φ.k t w c
  back : N11_4Rgd.Back (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) (zoomEnd Φ.J₁.e (ht Φ) z) b
  live : Disjoint b.trace (dead t c.w)
  off : Disjoint b.trace t.opp.physicalRay
  stroke : Stroke Φ φ c P d z b

/-! ### The pass of a walk -/

/-- The side of the wall in the chart. -/
def sd (Φ : Strand A) : Side := if Φ.i then Φ.s else Φ.s.opp

/-- Wall and chart of the walk beside `x` (and `y`). -/
structure BedOf (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) : Prop where
  valid : w.valid
  cht : Cht φ
  zero : φ (pt 0) = Φ.a.turn (pt 0)
  up : Φ.i = true → w = Φ.u.inSide (incident x Φ.s.sign) ∧ φ = pch Φ.s x
  down : Φ.i = false → ∃ (a : Curve) (v : Wall), Beside Φ.s Φ.u x y a v ∧ w = v.flip ∧ φ = pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange

/-- **Part 1.** `G` holds almost every pair of a middle and a first walk; there the walk is the picture of a pass, with a wall and a chart which are
Borel functions of what is seen. -/
def EnvStep : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → Φ.p.valid → Φ.p.one = none → Geo Φ → 40 * Φ.L < Φ.D →
  ∃ (G : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap) (f : View × Sph → Sph), Ana G ∧ Measurable w ∧ Measurable f ∧
    (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G ∧ Φ.run x y = (upLaw Φ.k (sd Φ) (w (Φ.view x y))).map fun c => c.map (φ (Φ.view x y))) ∧
    ∀ x y, (x, y) ∈ G → x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) →
      BedOf Φ x y (w (Φ.view x y)) (φ (Φ.view x y)) ∧ EqOn (φ (Φ.view x y)) (fun p => f (Φ.view x y, p)) (closure half)

/-! ### Almost every walk -/

/-- The path contains no interval of the wall near the far end, as far as the wall has no jumps. -/
def Bare (Φ : Strand A) (P : Curve) : Prop := ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → N11_4Sdj.ThinAt Φ.b (ht Φ - R) P

/-- The clauses `first` and `walk` of `PlacedW`, and `Bare`. -/
structure Seen (Φ : Strand A) (x y : Curve) (u : Curve × Curve) (m : Curve) : Prop where
  first : Φ.i = false → Disjoint y.trace x.openTrace ∧ y.trace ⊆ closure (onSphere (incident x Φ.s.sign).dom)
  walk : ∃ c : Curve, c.Simple ∧ halfChord (if Φ.i then c else c.rev) ∧ Disjoint c.trace x.openTrace ∧
    c.trace ⊆ closure (onSphere (incident x Φ.s.sign).dom) ∧ Φ.Mid y c ∧ Φ.front c = u ∧ Φ.arc c = m
  bare : Bare Φ (way u m)

/-- **Part 2.** The event `Mid` is analytic, and almost every walk in it is in an analytic set of points of `Seen`. -/
def SeeStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), ordinary Φ.k → Φ.p.valid → Φ.p.one = none → Geo Φ → 40 * Φ.L < Φ.D →
  Based Φ.p Φ.L A Φ.b Φ.J₁ → Φ.OK Dm → Boxed Φ.i Φ.b Φ.u →
  ∃ T : Set ((View × (Curve × Curve)) × Curve), Ana T ∧
    (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Ana {c | Φ.Mid y c} ∧ ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → ((Φ.view x y, Φ.front c), Φ.arc c) ∈ T) ∧
    ∀ x y u m, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → ((Φ.view x y, u), m) ∈ T → Seen Φ x y u m

/-! ### The tube -/

/-- In the tube of the far box the pass is not stopped, and the gate does not meet the wall of the pass. -/
structure Off (Φ : Strand A) (t : Side) (w : Wall) (φ : SphereMap) : Prop where
  tube : ∀ r : ℝ, 0 < r → w.val r ≤ 0 → ∀ i, i < Φ.F₁.F.outer.n →
    dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) (φ (realPt (t.sign * r))) ∉ Φ.F₁.F.outer.patch i
  gate : ∀ r : ℝ, 0 < r → φ (realPt (t.sign * r)) ∉ gt Φ

/-- **Part 3.** -/
def OffStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (Dm : ℝ), Φ.p.valid → Geo Φ → Based Φ.p Φ.L A Φ.b Φ.J₁ → Φ.OK Dm → Boxed Φ.i Φ.b Φ.u →
  ∀ x y w φ, x ∈ Φ.mids false → Before Φ y → BedOf Φ x y w φ → Off Φ (sd Φ) w φ

/-! ### One pass -/

/-- **Part 4.** The path up to the gate determines the stroke. -/
def DetStep : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → ∀ (t : Side) (w : Wall) (φ : SphereMap), w.valid → Cht φ →
  ∀ P c z b d c' z' b' d', Under t w φ Φ P c z b d → Under t w φ Φ P c' z' b' d' → EqOn c.chart c'.chart (closure half) ∧ c.w = c'.w ∧ b = b'

/-- **Part 5.** Word and chart of the domain after the gate have an analytic graph, over a Borel family of passes. -/
def CodeStep : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → ∀ (t : Side) (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (V : Set Y)
  (w : Y → Wall) (φ : Y → SphereMap) (f : Y × Sph → Sph), Ana V → Measurable w → Measurable f →
  (∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) →
  Ana {q : (Y × Curve) × (Word × N3_2.BankMap) | q.1.1 ∈ V ∧ ∃ c z b d, Under t (w q.1.1) (φ q.1.1) Φ q.1.2 c z b d ∧ q.2.1 = d.w ∧ q.2.2 = N8_1Fin.bk d.f}

/-- The walks which come to the gate. -/
def Hit (Φ : Strand A) : Set Curve := {c | (c.through (gt Φ)).finish ∈ gt Φ}

/-- The walks which go on from the gate in the tube. -/
def Fol (Φ : Strand A) : Set Curve := {c | Φ.F₁.F.outer.follows (zoomEnd Φ.J₁.e (ht Φ) (c.after (c.through (gt Φ))))}

/-- **Part 6.** At the gate of the far box a stroke is under way, and given the path the rest in the tube has the law of the domain `d`. -/
def LawStep : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → ∀ (t : Side) (w : Wall) (φ : SphereMap), w.valid → Cht φ → φ (pt 0) ∉ half →
  Φ.F₁.F.outer.valid → Φ.F₁.F.box.valid → Φ.F₁.F.box.v ⊆ half → Off Φ t w φ →
  let μ : Measure Curve := (upLaw Φ.k t w).map fun c => c.map φ
  (∀ᵐ c ∂μ, c ∈ Hit Φ → ∃ c' z b d, Under t w φ Φ (c.through (gt Φ)) c' z b d) ∧
  ∀ K : Kernel Curve Curve, IsFiniteKernel K → (∀ P c z b d, Under t w φ Φ P c z b d → K P = awl Φ d) →
    (μ.restrict (Hit Φ ∩ Fol Φ)).map (fun c => (c.through (gt Φ), c.after (c.through (gt Φ)))) =
      ((μ.restrict (Hit Φ)).map fun c => c.through (gt Φ)) ⊗ₘ (K.map (zoomEnd Φ.J₁.e (-(ht Φ))))

end IGBlueprint.Lib.N11_4Sdg
