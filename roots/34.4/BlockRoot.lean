/-
Root file, not part of the library: it derives `block_lift` from the pieces below; the open ones carry `sorry`.

Open: `band_lift`, `room_ends`, `room_convex` (not refereed).
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_4BandLift`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Contour
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N34_4BandLift

/-!
# 34.4 `block_lift`: sub-root

`block_lift` of `BandOrderRoot.lean` is derived from two open pieces and `room_convex`.

* `band_lift` : the outward half contour lifts continuously, in logarithmic contour time, into
  the closure of the band.  For the left side this is `Lift323` of `32.3` with the closed set
  `closure (above ∩ below)`; the right side is its mirror image.  It is not proved upstream.
* `room_ends` : the plane geometry of one room in its band (`RoomEnds` of `Lib/N34_4BandLift`).

The rest is proved: `lift_of_band`, `run_lift` and `ae_atArea` in Lib.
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

def BandOrder (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  ∀ l : Lens, l.atWalls k d e → l.orderedBlock z (c.outward z e)

/-! ## The open pieces -/

/-- Open.  Left side: the words of `Lift323` (`32.3`) for the walls of the flow lines, with the
closure of the gap region as the closed set; right side: the mirrored statement.
Route for the left side: for labels `i`, `j` before `z` the orientation lemma keeps the lift of
`treeJoin L i j` in the sheet `gap(A0, B1)`, and density of the label times together with
closedness gives the closed band. -/
theorem band_lift (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e : Side, ∃ f : ℝ → ℂ, Continuous f ∧
      (∀ t, Complex.exp (f t) + z = (ordinaryContour k (h x)).η
        ((ordinaryContour k (h x)).through z + e.sign * Real.exp t)) ∧
      ∀ t, f t ∈ closure ((incidentPair k (wallData L R x) e).1.gapRegion
        (incidentPair k (wallData L R x) e).2) := by
  sorry

/-- Open.  Deterministic plane geometry of a room in its band: outside the room the band falls
into the part at the entry corner and the part at the exit corner; their closures are disjoint and
meet the closed room only in that corner; the entry part is bounded to the right and the exit part
to the left. -/
theorem room_ends (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∃ c0 c1 : ℂ, l.entry = packed c0 ∧ l.exit = packed c1 ∧
        RoomEnds ((incidentPair k (wallData L R x) e).1.gapRegion
          (incidentPair k (wallData L R x) e).2) (points l.dom) c0 c1 := by
  sorry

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
  sorry

/-! ## The derivation -/

theorem block_lift (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∃ q p : RawCurve, (∀ u, q u ∈ closure l.room) ∧
        (∀ u, p u = translate z (expPacked (q u))) ∧ q 0 = l.entry ∧ q 1 = l.exit ∧
        Curve.ofRaw p = l.block z ((ordinaryContour k (h x)).outward z e) := by
  filter_upwards [hg, band_lift k P z h L R hk hu hp hl hr,
    room_ends k P z h L R hk hu hp hl hr hg, room_convex k P z h L R hk hu hp hl hr hg,
    open_times_dense k P z h L R n32_2 n32_3 hk hu hp hl hr,
    ae_atArea k ⟨by linarith, hu⟩ P z h L (π/2) n32_2 hl] with x hR hF hE hC hD ha
  intro e l hwall
  obtain ⟨hinj, -, hrooms⟩ := hR e
  obtain ⟨hcpt, -, hcomp⟩ := hrooms l hwall
  obtain ⟨f, hfc, hfe, hfm⟩ := hF e
  obtain ⟨F, hFc, hFa, hFG, ha0, ha1⟩ := run_lift ha z e f hfc hfe _ hfm
  obtain ⟨c0, c1, he0, he1, hends⟩ := hE e l hwall
  refine lift_of_band (V := points ((ordinaryContour k (h x)).openSide z e))
    ?_ hinj.injOn hinj.image_eq hcpt hcomp ?_ (hD e) (hC e l hwall) F hFc hFa hFG ha0 ha1
    hends he0 he1
  · obtain ⟨y, hy, hD'⟩ := hwall.1.2.1
    rw [hD']
    exact connectedComponentIn_subset _ _
  · have h1 : pt '' points ((ordinaryContour k (h x)).openSide z e)
        ⊆ ((ordinaryContour k (h x)).side z e).trace :=
      image_subset_iff.2 interior_subset
    refine h1.trans (Eq.subset ?_)
    unfold Contour.outward Side.select
    split_ifs
    · exact (N14_1.trace_rev_eq _).symm
    · rfl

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

#leftovers IGBlueprint.Lib.N34_4.block_lift
