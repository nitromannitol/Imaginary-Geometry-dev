/-
Root file, not part of the library: it derives `room_convex` from the pieces below; the open ones carry `sorry`.

Open: `branches_miss` (not refereed).
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_4RoomConvex`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N34_4RoomConvex
import IGBlueprint.S32Contour

/-!
# 34.4 `room_convex`: sub-root

One open piece, `branches_miss`: for almost every point `w` of the open side outside a room, the
set which the contour visits both before and after `w` (the two branches of `w`) misses that room.
`room_convex`, in the words of the stub of BandOrderRoot, is derived from it
(Lib/N34_4RoomConvex).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

def BandRooms (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  let V := points (c.openSide z e)
  let b := incidentPair k d e
  BijOn (fun u => Complex.exp u + z) (b.1.gapRegion b.2) V ∧
    (∀ U, IsComp V U →
      ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points (l.window z) = U) ∧
    ∀ l : Lens, l.atWalls k d e →
      IsCompact (closure (points l.dom)) ∧
      ChordChart (l.chartAt z) (onSphere (l.window z))
        (translate z (expPacked l.entry)) (translate z (expPacked l.exit)) ∧
      IsComp V (points (l.window z))

/-- OPEN: the branches of a mark outside the room `l.window z` miss that room. -/
theorem branches_miss (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ᵐ w : ℂ, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
      Disjoint (points (l.window z))
        ((ordinaryContour k (h x)).η '' Iic ((ordinaryContour k (h x)).through w) ∩
          (ordinaryContour k (h x)).η '' Ici ((ordinaryContour k (h x)).through w)) := by
  sorry

/-- Card 04: a room is visited without an excursion into another room. -/
theorem room_convex (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ t ∈ Icc s u,
        ((ordinaryContour k (h x)).outward z e).run t
          ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
        ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  have h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered :=
    fun k hk => IGBlueprint.n32_2 k hk
  refine room_convex_of_miss h32_2 k P z h L R (by linarith) hu hl ?_
    (branches_miss k P z h L R hk hu hp hl hr hg)
  filter_upwards [hg] with x hx e l hle
  exact ((hx e).2.2 l hle).2.2

end IGBlueprint.Lib.N34_4

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  while !st.isEmpty do
    let d := st.back!
    st := st.pop
    if let some ci := env.find? d then
      let mut used := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        used := used ++ v.getUsedConstants
      if used.contains ``sorryAx then out := out.push d
      for u in used do
        if !seen.contains u then
          seen := seen.insert u
          st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open: {out.toList}"

#leftovers IGBlueprint.Lib.N34_4.room_convex
