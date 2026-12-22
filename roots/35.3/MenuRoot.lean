/-
Root file, not part of the library: it derives `menu35` from the pieces below; the open ones carry `sorry`.

Open: `disk_disk35`, `chord_disk35`, `disk_turn35` (not refereed; the first two are the main work).
The reduction to the half-plane is proved: `N35_3MenuOf`, `N35_3Hub`, `N35_3Ends`, `N35_3ChartFree`, `N35_3MenuHalf`, `N35_3MenuAssembly`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N35_3MenuHalf`.
-/
import Lean
import IGBlueprint.Lib.N35_3MenuHalf

/-! Node 35.3, `menu35`: the cut into pieces.

Proved in Lib and used here:
* `menu_of_advance` (N35_3MenuOf): the list of tests follows from the advance property of the pair.
* `advance_of_hub` (N35_3Hub), `menu35_of` (N35_3MenuAssembly): one of the two targets may be taken
  interior, from a countable dense set.
* `advance_map` (N35_3ChartFree), `menu35_of_half` (N35_3MenuHalf): the chart `f` and the region `U`
  are gone; everything is read in the half-plane.
* `edge_of_chord` (N35_3MenuHalf): a real target is the pole for the word `w.retarget K e`.

Open: three statements in the half-plane.
* `disk_disk35`: the branches to two interior targets.
* `chord_disk35`: the branch to the pole and the branch to an interior target. It is stated for a
  legal word, since `w.retarget K e` is legal (`sums35`) but not known to be branching.
* `disk_turn35`: the branch to an interior target does not change when the pole is moved from
  infinity to `e` (rotation of the disk).

Conversely `menu35` gives `disk_disk35`, and `chord_disk35` for branching words, by
`advanceFrom35`. -/

set_option autoImplicit false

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

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

/-- OPEN. The branches to two interior targets go on together while the targets are together. -/
theorem disk_disk35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, Advance35 half (pt v) (pt u)
      (interiorTarget K w v h) (interiorTarget K w u h) := by
  sorry

/-- OPEN. The branch to the pole and the branch to an interior target go on together while the
targets are together. -/
theorem chord_disk35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.legal)
    (hg : FieldGraph K w (graphPath K w)) (u : ℂ) (hu : u ∈ H) (hi : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, Advance35 half pole (pt u) (graphPath K w h) (interiorTarget K w u h) := by
  sorry

/-- OPEN. Moving the pole to `e` is a rotation of the disk around the interior target. -/
theorem disk_turn35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K) (e : ℝ) (he : e ≠ 0)
    (hb : boundaryGraph K w e) (u : ℂ) (hu : u ∈ H) (hi : interiorGraph K w u) :
    ∃ u' ∈ H, targetMap e (pt u') = pt u ∧ interiorGraph K (w.retarget K e) u' ∧
      ∀ᵐ h ∂w.field K, interiorTarget K w u h =
        (interiorTarget K (w.retarget K e) u' (targetField K e h)).map (targetMap e) := by
  sorry

/-- The words of `roots/35.3/HandoverCheck.lean`. -/
theorem menu35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hne : u ≠ v) :
    ∃ M : Menu35, ∀ᵐ h ∂w.field K,
      let a := (targetBranch K w v h).map f
      let b := (targetBranch K w u h).map f
      a.start = b.start ∧ Predict35 M h a ∧ Predict35 M h b ∧
        Covers35 M U (f v) (f u) a b := by
  refine menu35_of_half K w hK hw U x y f hf hg hi hb ?_ ?_ ?_ v u hv hu
  · exact fun v hv u hu huv =>
      disk_disk35 K w hK hw v u hv hu huv (hi v hv).1 (hi u hu).1
  · exact fun u hu => chord_disk35 K w hK hw.1 hg u hu (hi u hu).1
  · intro e he u hu
    obtain ⟨u', hu', hm, hi', ht⟩ := disk_turn35 K w hK hw e he (hb e he) u hu (hi u hu).1
    exact edge_of_chord K (by linarith) w e he (hb e he) u u' hu' hm hi' ht
      (chord_disk35 K _ hK (hb e he).1 (hb e he).2.1 u' hu' hi')

end IGBlueprint.Lib.N35_3

#leftovers IGBlueprint.Lib.N35_3.menu35
#leftovers IGBlueprint.Lib.N35_3.menu35_of_half
