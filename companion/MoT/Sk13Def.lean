import MoT.Anc13Def
import MoT.S13C0Def
import MoT.SrfOpen
import MoT.AncLen
import MoT.Anc11Def

/-!
# Statements of Sections 12 and 13, words

The proof of Section 13 is arranged on ordered chains, with two rays at a time:
* `fan3 γ x y z ρ`: a chain of law `ρ` and weight `x + y + z`, in each bead the two rays at the positions `x`, `x + y` of an independent fan.
  Its sectors `0, 1, 2` are the text's pieces `A, B, C`; `sector 0 (keep 1 r)` is `U`, `sector 1 (keep 0 r)` is `V`.
* `RegChain γ r`: a labelled chain whose fields can be read (area, length, all charts at once) and whose prefixes are finite.
* `SeamOK`, `SeamAt`: the lengths of the two sectors along their common ray agree.
* `inner`: the beads of one side of a ray, each with the part of the other ray which runs in it.
* `Cut γ x y`: the assertion of Theorem 13.3 for the weights `x`, `y`, for every representation; `LeftLaw γ x y`: only the law of the left part.
Already there and used: `auxLaw`, `Represents`, `cutAux`, `decorate`, `keep`, `flip`, `ThinChain`, `beadInterval` (Anc13Def), `CutMatches`, `Matches`,
`IsCut` (Anc11Def), `Labelled`, `GoodWalls` (S13C0Def), `AreaReadings`, `LengthReadings` (SrfOpen), `prefixLen` (AncLen).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc

/-- The two sides of a cut, in order from left to right. -/
abbrev sides (γ : ℝ) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) × Chain (Bead γ) := (sector γ 0 r, sector γ 1 r)

/-- The ambient chain without the curve, and the two sides. -/
abbrev withSides (γ : ℝ) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) :=
  (plainBeads γ (forget r), sides γ r)

/-- A chain of law `ρ` and weight `x + y + z` with the two rays at the positions `x` and `x + y` of an independent fan in each bead. -/
def fan3 (γ x y z : ℝ) (ρ : Measure (RawChain HField)) : Measure (RawChain (Dec hWin 2)) := decorate ρ (fanLaw γ ![x, y, z])

/-- **A regular chain**: different labels; in every bead area and length exist and follow all additions and all charts (on one event); initial
areas and lengths of a bead, and the sums over the earlier beads, are finite. All wedges and all `P_w` are such chains; the notion does not
depend on the labels and charts (`n13_R`). -/
structure RegChain (γ : ℝ) (r : RawChain HField) : Prop where
  labels : S13C0.Labelled r
  area : ∀ i l h, r i = some (l, h) → AreaReadings γ h ∧ ∀ x, qArea γ h (Metric.ball 0 x) < ⊤
  length : ∀ i l h, r i = some (l, h) → LengthReadings γ h ∧ ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤
  prefix_area : ∀ i, (r i).isSome →
    (∑' j, if (r j).isSome ∧ lab r j < lab r i then qArea γ (fieldAt r j) univ else 0) < ⊤
  prefix_length : ∀ i s, (r i).isSome → prefixLen γ r s i < ⊤

/-- Both banks of the chain have infinite length. -/
def InfBanks (γ : ℝ) (r : RawChain HField) : Prop :=
  ∀ s, (∑' j, if (r j).isSome then bankTotal γ (fieldAt r j) s else 0) = ⊤

/-- **The lengths agree along a ray**: the right bank of the chain `d` and the left bank of the chain `e` are matched, and both lengths are
diffuse with full support. (Contacts are null for both: `bankPos` adds the lengths of the open banks only.) -/
def SeamOK (γ : ℝ) (d e : CutData) : Prop :=
  Matched γ d .right e .left ∧
    (∀ m l g, d.out m = some (l, g) → diffuseSupport (Ioi 0) (bankLen γ g .right)) ∧
    ∀ m l g, e.out m = some (l, g) → diffuseSupport (Ioi 0) (bankLen γ g .left)

/-- The sectors `j` and `j + 1` of a chain with two rays agree along the ray `j`, whatever lists of pieces are taken. -/
def SeamAt (γ : ℝ) (j : Fin 2) (r : RawChain (Dec hWin 2)) : Prop :=
  ∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) → SeamOK γ (d j.castSucc) (d j.succ)

/-- The curve `j` in the bead `i`. -/
def curveAt {n : ℕ} (r : RawChain (Dec hWin n)) (i : ℕ) (j : Fin n) : Curve := ((r i).map fun p => p.2.2 j).getD default

/-- The part of the curve `c` between the two marks of the piece `p`, in the chart of `p` (the same formula as `Pocket.branch`). -/
def Piece.branch (p : Piece) (c : Curve) : Curve := (c.between (p.F (pt 0)) (p.F pole)).map (InverseOn p.F (closure half))

/-- **The chain of the pieces `e`, each with the part of the curve `j` which runs in it.** -/
def inner {n : ℕ} (e : CutData) (r : RawChain (Dec hWin n)) (j : Fin n) : RawChain (Dec hWin 1) :=
  fun m => (e.out m).map fun p => (p.1, p.2, fun _ => Piece.branch (e.piece m) (curveAt r (e.idx m) j))

/-- **`f` is the cut of `inner e r j` which corresponds to the lists `d s` of two sectors of `r`**: the same fields in the same order, and the
chart of a piece is composed of the chart of the bead of `e` and the chart in this bead. -/
structure NestedCut (γ : ℝ) (e : CutData) (q : RawChain (Dec hWin 1)) (d f : Side → CutData) : Prop where
  cut : IsCut γ q f
  out : ∀ s, (f s).out = (d s).out
  idx : ∀ s m, ((d s).out m).isSome → e.idx ((f s).idx m) = (d s).idx m
  chart : ∀ s m, ((d s).out m).isSome →
    EqOn ((d s).piece m).F ((e.piece ((f s).idx m)).F ∘ ((f s).piece m).F) (closure half)

/-- **The clauses of `Matches` which hold for every independent chord**: outer lengths and areas are the ambient ones, contacts have no length,
the curve has no area. Left out: the agreement of the two inner lengths. -/
structure OuterMatches (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  outer : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g s B = qLen γ h (outerImage ((d s).piece m).F s B)
  contact : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧ qLen γ h (c 0).realTrace = 0
  area : ∀ s m l' g, (d s).out m = some (l', g) → ∀ l h c, r ((d s).idx m) = some (l, h, c) →
    ∀ B ⊆ H, MeasurableSet B → qArea γ g B = qArea γ h (localCoord ((d s).piece m).F '' B)
  lost : ∀ i l h c, r i = some (l, h, c) →
    QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0
  diffuse : ∀ s m l' g, (d s).out m = some (l', g) → diffuseSupport (Ioi 0) (bankLen γ g s)

/-- With the agreement along the seam this is the whole of `Matches`. -/
theorem OuterMatches.matches {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (h : OuterMatches γ r d)
    (hs : SeamOK γ (d .left) (d .right)) : Matches γ r d where
  seam := hs.1
  outer := h.outer
  contact := h.contact
  area := h.area
  lost := h.lost
  diffuse := by
    intro s m l' g hg t
    cases s <;> cases t
    · exact h.diffuse .left m l' g hg
    · exact hs.2.1 m l' g hg
    · exact hs.2.2 m l' g hg
    · exact h.diffuse .right m l' g hg

theorem Matches.seamOK {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (h : Matches γ r d) :
    SeamOK γ (d .left) (d .right) :=
  ⟨h.seam, fun m l g hg => h.diffuse .left m l g hg .right, fun m l g hg => h.diffuse .right m l g hg .left⟩

/-- **The assertion of Theorem 13.3** for the weights `x`, `y`: the two parts have the laws `P_x ⊗ P_y`, and the cut matches; for every
representation of `P_{x+y}`. -/
def Cut (γ x y : ℝ) : Prop :=
  ∀ ρ, Represents γ (x + y) ρ →
    HasLawOn (cutAux γ x y ρ) (sides γ) ((auxLaw γ x).prod (auxLaw γ y)) ∧ CutMatches γ (cutAux γ x y ρ)

/-- Only the law of the left part. -/
def LeftLaw (γ x y : ℝ) : Prop :=
  ∀ ρ, Represents γ (x + y) ρ → HasLawOn (cutAux γ x y ρ) (sector γ 0) (auxLaw γ x)

/-- Clause 2 of 13.3: the lengths of the pieces of the chord in the beads. -/
def ThinSeam (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  (∀ i, (r i).isSome → 0 < seamLen γ d i ∧ seamLen γ d i < ⊤ ∧ seamStart γ r d i < ⊤) ∧
  (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ ∧
  (∀ i j, (r i).isSome → (r j).isSome → i ≠ j → Disjoint (beadInterval γ r d i) (beadInterval γ r d j)) ∧
  volume (Ioi 0 \ ⋃ i ∈ {i | (r i).isSome}, beadInterval γ r d i) = 0

/-- Clause 2 of 13.4: the ambient beads are the components of `O_L ∪ O_R`. -/
def BeadsAreComps (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop :=
  (∀ i j, (r i).isSome → (r j).isSome → beadInterval γ r d i = beadInterval γ r d j → i = j) ∧
  {I | ∃ i, (r i).isSome ∧ I = beadInterval γ r d i} =
    componentsOf (openSeam γ (d .left).out .left ∪ openSeam γ (d .right).out .right)

end MoT.Sk13
