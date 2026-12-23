import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N7_3FinWallB
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N47_3FinCrv


/-! ## Block Q: a growth cut is determined by (cut, line, level) (igc-c3)

Above this line: `board2/x2/Joint3.lean` (f8b9fec27be3), data sections (same definitions; the part already in `S77OrderedData` left out, `∂ R` spaced). `Driven` is the clause of
`board2/s4/QLinesRoot.lean`. Open pieces: `modulus_falls`, `tip_one`, `force_one`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow

open IGBlueprint

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

end IGBlueprint.QGrow

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

/-! ### Pieces -/

end IGBlueprint.Root79Transport

namespace IGBlueprint

end IGBlueprint

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

/-! ### The named parts of `CrossCarries` -/

/-! ### Conditional laws (copied from the root of `Transport`) -/

/-! ### The root -/

end IGBlueprint.Root79Transport


/-! ## `SecondRemainder` (locality of line 2), root: what is owed about the line of path 2 after line 1 has been grown -/

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- The situation of `SecondRemainder`: `P` holds for a typical grown cut `J`, field, growth arc and reading map at which line 1
of both cuts lands in its receiver. -/
def AtGrown (p : PairParameters) (P : ∀ I J : AnnularCut, Fld I.window → (ℂ → ℂ) → Prop) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J →
          ∀ Φ, Reads I (A.part 0 T) J Φ →
            Lands p I h false → Lands p J (restrictField J.window h) false → P I J h Φ

/-- Where line 1 lands in its receiver, the ordering of a stopped line 1 and a landed line 2 needs nothing new: line 1 itself
is the continuation. -/
theorem orderedBefore_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (ho : OrderedReceived p) :
    ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A G : Curve,
      I.lineBefore p h false A → I.graphAt p h true G → Lands p I h false → ∃ B : Curve, A.Prefix B ∧ I.ordered (B, G) := by
  intro I good
  filter_upwards [(hL I good.1 good.2.1).2.2.1, ho I good] with h pre o
  rintro A G hA hG ⟨G0, g0, r0⟩
  exact ⟨G0, pre false A G0 hA g0, o G0 G g0 hG (Or.inl r0)⟩

/-- `H` is what is left of the line `G` of `I`, with every property of a landing line of path 2 of `J` which speaks of the
curve alone -/
def IsTail (I J : AnnularCut) (Φ : ℂ → ℂ) (G H : Curve) : Prop :=
  Continues I J Φ G H ∧ H.Simple ∧ H.start = J.start true ∧ H.finish ∈ J.oneEdge ∧ H.firstTime J.oneEdge = 1 ∧
    H.trace ⊆ J.strip ∪ J.base ∪ J.oneEdge

/-- the interior clause of `follows`, word for word -/
def InteriorClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
    ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      let V := win (Metric.ball c δ)
      let O := win (Metric.ball c η)
      let U := win (Metric.ball c ε)
      z ∈ points V ∧ onSphere U ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.localRay p s V O U z h)

/-- the edge clause of `follows`, word for word -/
def EdgeClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
    ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
        (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

theorem follows_iff (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :
    I.follows p h s A ↔ InteriorClause p I h s A ∧ EdgeClause p I h s A := Iff.rfl

/-! ### The named parts -/

/-- (1) Geometry: the rest of line 2 of `I` is a curve of the strip of `J` from the force mark of `J` to the outer edge, and
the reading map takes its landing point to that of the line of `I`. -/
def TailShape (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∃ H, IsTail I J Φ G H

/-- (2) In the strip of `J` the rest follows rays of the field of `J`. -/
def TailInterior (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H →
    InteriorClause p J (restrictField J.window h) true H

/-- (3) Where the rest touches the inner edge of `J`, which contains line 1, it follows the edge lines of `J`. -/
def TailContacts (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ G, I.graphAt p h true G → ∀ H, IsTail I J Φ G H →
    EdgeClause p J (restrictField J.window h) true H

/-- (4) If line 2 of `J` lands, so does line 2 of `I`. -/
def GraphBack (p : PairParameters) : Prop :=
  AtGrown p fun I J h _ => ∀ H, J.graphAt p (restrictField J.window h) true H → ∃ G, I.graphAt p h true G

theorem secondRemainder_of (p : PairParameters)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hT : TailShape p) (hI : TailInterior p) (hC : TailContacts p) (hB : GraphBack p) : SecondRemainder p := by
  intro I good s hs K hK
  filter_upwards [hT I good s hs K hK, hI I good s hs K hK, hC I good s hs K hK, hB I good s hs K hK]
    with J t i c b
  intro hm hs' hlaw hsep
  have uniq : ∀ᵐ h ∂K J, ∀ A B, J.graphAt p (restrictField J.window h) true A →
      J.graphAt p (restrictField J.window h) true B → A = B := by
    have base := (hL J hm hsep).2.2.2.2.1
    rw [← hlaw.2] at base
    filter_upwards [ae_of_ae_map hlaw.1 base] with h u A B using u true A B
  filter_upwards [uniq, t hm hs' hlaw hsep, i hm hs' hlaw hsep, c hm hs' hlaw hsep, b hm hs' hlaw hsep]
    with h u t i c b
  intro A T hA hg Φ hΦ l0 l1
  have fwd : ∀ G, I.graphAt p h true G →
      ∃ H, J.graphAt p (restrictField J.window h) true H ∧ Continues I J Φ G H := by
    intro G hG
    obtain ⟨H, hH⟩ := t A T hA hg Φ hΦ l0 l1 G hG
    exact ⟨H, ⟨hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2,
      i A T hA hg Φ hΦ l0 l1 G hG H hH, c A T hA hg Φ hΦ l0 l1 G hG H hH⟩, hH.1⟩
  refine ⟨fwd, fun H hH => ?_⟩
  obtain ⟨G, hG⟩ := b A T hA hg Φ hΦ l0 l1 H hH
  obtain ⟨H', hH', hc⟩ := fwd G hG
  exact ⟨G, hG, u H' H hH' hH ▸ hc⟩

end IGBlueprint.Root79Line2

