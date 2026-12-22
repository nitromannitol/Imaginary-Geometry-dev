/-
Root file, not part of the library: it derives node 34.4 from the pieces below; the open ones carry `sorry`.

Open: `bandRooms`, `bandOrder`, `markedCode`, `bandNoise` (refereed TRUE).
Open: `bandReading` (first refereed UNSUPPLIED, in a second reading TRUE; no supplier is known for its inputs, held).
`cofinalBanks` (refereed TRUE) is proved from 28.3, 29.5, 29.7, 29.8: `N34_4CofinalBanks`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls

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

def CofinalBanks (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  ∀ t : ℝ, (∃ u < t, b.1.pos u ∈ range b.2.pos) ∧
    (∃ u > t, b.1.pos u ∈ range b.2.pos)

theorem cofinalBanks (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e, CofinalBanks k (wallData L R x) e := by
  sorry

theorem bandRooms (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hc : ∀ᵐ x ∂P, ∀ e, CofinalBanks k (wallData L R x) e) :
    ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e := by
  sorry

def BandOrder (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  ∀ l : Lens, l.atWalls k d e → l.orderedBlock z (c.outward z e)

theorem bandOrder (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e, BandOrder k z (wallData L R x) (ordinaryContour k (h x)) e := by
  sorry

theorem markedCode (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    Recovers J d B := by
  sorry

theorem bandNoise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  sorry

theorem bandReading (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B)
    (hn : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let F := fun x => (l x).unsigned k z (wallSection k L h x)
          Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
            (fun _ => (plainHeights (dual k)).law)) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    let T := fun x => (l x).traversalOf z ((c x).side z .right)
    Recovers J (fun x => (B x,F x)) T := by
  sorry

theorem root_34_4 : type_of% @IGBlueprint.n34_4 := by
  intro Ω inst k P z h L R hk hu hp hl hr
  have hf : flowing k := ⟨lt_trans (by norm_num) hk,hu⟩
  have hw := n32_3 k P z h L R hf hp hl hr
  have hc := cofinalBanks k P z h L R hk hu hp hl hr
  have hg := bandRooms k P z h L R hk hu hp hl hr hc
  have ht := bandOrder k P z h L R hk hu hp hl hr hg
  have ho : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e := by
    filter_upwards [hg,ht] with x H G
    intro e
    obtain ⟨hm,hs,hall⟩ := H e
    refine ⟨hm,hs,?_⟩
    intro l hl'
    obtain ⟨hcompact,hchart,hcomp⟩ := hall l hl'
    exact ⟨hcompact,hchart,hcomp,G e l hl'⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hw.1,ho] with x hx hx'
    exact ⟨hx.1,hx'⟩
  · intro w
    have hb := markedCode k P z h L R hk hu hp hl hr ho w
    have hn := bandNoise k P z h L R hk hu hp hl hr ho hw.2.2.2.2 w hb
    exact ⟨hb,bandReading k P z h L R hk hu hp hl hr ho w hb hn,hn⟩

end IGBlueprint.Lib.N34_4

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N34_4.root_34_4
