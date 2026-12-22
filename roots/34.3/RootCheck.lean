/-
Root file, not part of the library: it derives node 34.3 from the pieces below; the open ones carry `sorry`.

Open: `wideRoom`, `wideNoise` (refereed TRUE).
`wideBlock`, `wideOrder`, `wideRemaining`, `wideCode` (refereed TRUE) are proved: `N34_3_WideBlock`, `N34_3_WideOrder`, `N34_3_WideRemaining`,
`N34_3_WideCode`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_3_WideCode`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N34_3_WideRemaining
import IGBlueprint.Lib.N34_3_WideBlock
import IGBlueprint.Lib.N34_3_WideCode

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem wideRoom (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, WideRoom k z (wallData L R x) (ordinaryContour k (h x)) := by
  sorry

theorem wideNoise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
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

theorem root_34_3 : type_of% @IGBlueprint.n34_3 := by
  intro Ω inst k P z h L R hk hu hp hl hr
  have hf : flowing k := ⟨hk,lt_of_le_of_lt hu (by norm_num)⟩
  have hs := (n32_3 k P z h L R hf hp hl hr).2.2.2.2
  have hroom := wideRoom k P z h L R hk hu hp hl hr
  have hrem := wideRemaining @IGBlueprint.n28_3 k P z h L R hk hu hp hl hr
    (fun w L' R' hl' hr' => wideRoom k P w h L' R' hk hu hp hl' hr')
  have hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z := by
    filter_upwards [hroom,hrem] with x hx hn
    exact wideBlock k z (wallData L R x) _ hx hn
  refine ⟨?_,?_⟩
  · filter_upwards [hroom,hg] with x hx hd
    exact ⟨hx.2.1,hd⟩
  · intro w
    have hb := wideCode k P z h L R hk hu hp hl hr hg w
    exact ⟨hb.1,wideOrder k P z h L R hk hu hp hl hr hg hs w hb,
      wideNoise k P z h L R hk hu hp hl hr hg hs w hb.1⟩

end IGBlueprint.Lib.N34_3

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

#leftovers IGBlueprint.Lib.N34_3.root_34_3
