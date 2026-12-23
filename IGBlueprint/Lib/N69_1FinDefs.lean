import IGBlueprint.S69CopiesData
import IGBlueprint.HitPrograms
import IGBlueprint.Lib.N50_1FinDefs
import IGBlueprint.Lib.N47_3FinDefs

/-!
# Node 69.1: the statement
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (pendingTests beforeGenuine commonInterior precedingRead reachCommon)
export IGBlueprint.HitProgram (pending)
export IGBlueprint (radialTarget)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N47_2Fin (Open42_2)
export IGBlueprint.HitProgram (origin)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks)
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (coverGraphs properProduct)
export IGBlueprint.Lib.N50_1Fin (Open66_3)

section Rep

/-- **69.1**. -/
def Statement : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H) (_hD : D.forProfile w u),
    ∀ᵐ g ∂w.field K, ∃ W, reachCommon D K w u g W ∧
      ∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W x

end Rep

/-! ### The programs in one gap -/

section Gap

/-- The rational programs with a last angle, also those whose first test contains the start. -/
def Pool : Set HitProgram := {p | p.rational ∧ p.last.isSome}

/-- The data of a gap with both sides in the half-plane. -/
def wallB (K : ℝ) : Steps := (criticalPair K).outerSteps K

/-- The program `q` in the half-plane with the inward field `h`, the tests read through `F`. -/
def runG (D : HitBook) (K : ℝ) (F : SphereMap) (q : HitProgram) (h : HField) : Outward :=
  q.result D F (dual K) (Outward.initial (dual K) (wallB K) (centeredOut (dual K) h))

/-- Its path. -/
def wayG (D : HitBook) (K : ℝ) (F : SphereMap) (q : HitProgram) (h : HField) : Curve := (runG D K F q h).state.past

/-- The chord of the gap, in outward coordinates. -/
def chordG (K : ℝ) (h : HField) : Curve := (jointGraph ((K,(wallB K).innerWord K),h)).map exchange

/-- What is used about the map of the half-plane onto the image of a gap in the disk. -/
structure Chart (F : SphereMap) : Prop where
  cont : ContinuousOn F (closure half)
  inj : InjOn F half
  maps : MapsTo F half disc
  opn : IsOpen (F '' half)
  off : ∀ x ∈ closure half \ half, F x ∉ F '' half

/-- The program that holds the angle `θ`. -/
def held (θ : ℝ) : HitProgram := ⟨[],some θ⟩

/-- The programs with first angle `3` whose first test is inside the image of the gap. -/
def Fresh (D : HitBook) (F : SphereMap) : Set HitProgram :=
  {p ∈ HitProgram.dictionary D | p = held 3 ∨ ∃ i l, p.tests = ((3 : ℝ),i)::l ∧ pt '' D.tests i ⊆ F '' half}

/-- **What is used about the programs in one gap.** -/
structure GapGood (D : HitBook) (K : ℝ) (F : SphereMap) (h : HField) : Prop where
  done : ∀ q ∈ Pool, (runG D K F q h).state.done = true
  simple : ∀ q ∈ Pool, (wayG D K F q h).Simple
  start : ∀ q ∈ Pool, (wayG D K F q h).start = pt 0
  finish : ∀ q ∈ Pool, (wayG D K F q h).finish = pole
  chord : ∀ q ∈ Pool, (wayG D K F q h).trace ⊆ (chordG K h).trace
  half : (chordG K h).trace ⊆ closure half
  same : ∀ q ∈ Pool, ∀ θ i l, q.tests = (θ,i)::l →
    Disjoint ((wayG D K F (held θ) h).map F).trace (pt '' D.tests i) ∨ Disjoint ((wayG D K F q h).map F).trace (pt '' D.tests i) →
      wayG D K F q h = wayG D K F (held θ) h
  dense : (chordG K h).trace ⊆ closure (⋃ q ∈ Fresh D F, (wayG D K F q h).trace)

/-- **The programs in one gap**, for one map. -/
def GapStep : Prop := Open42_2 → ∀ (D : HitBook) (K : ℝ) (F : SphereMap), D.valid → narrow K → Chart F →
  ∀ᵐ h ∂(criticalPair K).field K, GapGood D K F h

end Gap

/-! ### The gaps before the boundary -/

section Cells

/-- The gap `C` is before the common interior contact `x`, seen from the target. -/
def Before (Z : BankPair) (C : Chamber) (x : Sph) : Prop := C ∈ Z.disks ∧ (Z .left).precedes C.enter x

/-- The cell of a gap which has all properties of `GapGood`. `Q` is a further almost sure property of the field. -/
structure Cell (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (g : HField) (C : Chamber) (d : RoundCell) : Prop where
  valid : d.coverValid K w u (geometricBanks K w u g) C
  draws : tracesGap d K u C (fullLift K w u g) g
  data : d.b = wallB K
  good : GapGood D K (coverDisk u ∘ d.f) (d.coverField K u g)
  typ : Q (d.coverField K u g)

/-- **All gaps at once.** The null set of `GapStep` depends on the map, and the map depends on the banks. -/
def CellStep : Prop := Open66_3 → (∀ (D : HitBook) (K : ℝ) (F : SphereMap), D.valid → narrow K → Chart F →
    ∀ᵐ h ∂(criticalPair K).field K, GapGood D K F h) →
  ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop), D.valid → narrow K → w.branching K → u ∈ H →
    (∀ᵐ h ∂(criticalPair K).field K, Q h) → ∀ᵐ g ∂w.field K, ∀ x ∈ commonInterior (geometricBanks K w u g), ∀ C,
      Before (geometricBanks K w u g) C x → ∃ d, Cell D K w u Q g C d

/-- The path of the angle `θ` from the target, in the disk. -/
def rayD (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (g : HField) : Curve := origin (held θ) K w u g

/-- **The curve `B` in the cover goes from the target to the contact `x`, through all contacts between, and in each gap between along the path of the angle
`θ` of this gap.** -/
structure Threads (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (θ : ℝ) (g : HField) (x : Sph) (B : Curve) : Prop where
  simple : B.Simple
  start : B.start = pt 0
  finish : B.finish = x
  trace : ∀ d : Chamber → RoundCell, (∀ C, Before (geometricBanks K w u g) C x → Cell D K w u Q g C (d C)) →
    B.trace = {z ∈ (geometricBanks K w u g).contacts | (geometricBanks K w u g .left).precedes z x} ∪
      ⋃ C ∈ {C | Before (geometricBanks K w u g) C x},
        ((wayG D K (coverDisk u ∘ (d C).f) (held θ) ((d C).coverField K u g)).map (d C).f).trace

/-- **The path of an intermediate angle from the target starts through the gaps** (comparison with the plane near the target). -/
def GermStep : Prop := ∀ K : ℝ, narrow K → ∃ Q : HField → Prop, (∀ᵐ h ∂(criticalPair K).field K, Q h) ∧
  ∀ (D : HitBook) (w : Word) (u : ℂ), D.valid → w.branching K → u ∈ H → ∀ θ ∈ rationalAngles,
    ∀ᵐ g ∂w.field K, ∃ x ∈ commonInterior (geometricBanks K w u g), ∃ B, Threads D K w u Q θ g x B ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, B.map (coverDisk u) = (rayD K w u θ g).part 0 t

/-- **Contacts tend to the opening** if no bank visits the boundary. -/
def OpenStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let Z := geometricBanks K w u g
  (∀ s, Disjoint (Z s).openTrace (frontier half)) → ∀ t < (1 : ℝ), ∃ r ∈ Ioo t 1, (Z .left).run r ∈ Z.contacts

end Cells

end IGBlueprint.Lib.N69_1Fin
