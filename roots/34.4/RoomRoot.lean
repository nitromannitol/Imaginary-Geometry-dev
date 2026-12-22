/-
Root file, not part of the library: it derives `bandRooms` from the pieces below; the open ones carry `sorry`.

Open: `orientation_band`, `lens_exists` (not refereed).
`cellLines`, `lens_facts` are proved: `N34_4RoomLines`, `N34_4LensFacts`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_4RoomDefs`, `N34_4RoomGap`, `N34_4RoomLines`, `N34_4LensFacts`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S28Graph
import IGBlueprint.S29Banks
import IGBlueprint.S29Cones
import IGBlueprint.S31Winding
import IGBlueprint.S32Order
import IGBlueprint.S32Walls
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4RoomGap
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N34_4LensFacts

/-! Sub-root of 34.4 bandRooms. `BandRooms` (words of RootCheck.lean) and `CellLines` are in
`Lib/N34_4RoomDefs`, `CofinalBanks` in `Lib/N34_4CofinalGeom`; `cellLines`, `gap_facts` and
`lens_facts` are proved in `Lib/N34_4RoomLines`, `N34_4RoomGap`, `N34_4LensFacts`. Open here:
`orientation_band` (2 < k < 4, both sides; its paper argument is written above it) and
`lens_exists`. `bandRooms` has the words of
the root check plus the frozen nodes it needs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Open piece (orientation_band).** The past side is the moved `exp` image of the gap
`(A0,B1)` and the future side that of `(B0,A0)`, where `A` is the branch of angle `π/2`, `B` that
of angle `-π/2`, and `... ≤ B0 ≤ A0 ≤ B1 ≤ A1 ≤ ...` are their lifts, `B1 = B0 + 2πi`.

Paper argument (settled; uses no circle, no `CofinalBanks` and no `k > 2`).

1. (`n32_3`, `commonBoundary` at `z`.) The complement of `A ∪ B` is the disjoint union of the two
open sides, so every component of every gap lies in one side.

2. Take a dense list of labels, `z` the label `ζ`, with whole trees `L` (angle `π/2`) and `R`
(angle `-π/2`) on the same space, the given rays at `ζ`. By `n32_2` the contour order of the labels
is `leftOrder`; by `n32_1` (`orderedCells`) `leftOrder = rightOrder`. Put `q_i` = port of `L_i` on
`L_ζ`, `p_i` = port of `R_i` on `R_ζ`. So `i` comes before `ζ` iff `q_i = 0` iff `p_i = 1`, that is
`p_i = 1 - q_i`.

3. Lift by `log(· - z)`, taking the lift `u_i` of the label `i` between `B0` and `B1`, and let
`a_i = 0` if `u_i` is in `gap(A0,B1)` and `a_i = -1` if it is in `gap(B0,A0)`. Thus `u_i` lies
between `A(a_i)` and `A(a_i+1)`, the lifted branch `L_i` from `u_i` joins `A(a_i+q_i)`, and the
lifted `R_i` joins `B(p_i)`. Lift the walk `i - L - j - R - i`: from `u_i` along `L_i` it meets the
lift of `L_j` which ends on the same `A`, namely the one from `u_j + 2πi n` with
`n = (a_i+q_i) - (a_j+q_j)`; from there along `R_j`, which ends on `B(p_j+n)`, it meets the lift of
`R_i` from `u_i + 2πi N` with `p_i + N = p_j + n`. Hence the walk winds `N = n + p_j - p_i` times
around `z`.

4. `n32_1` gives `N = -1` for `i < ζ < j` and `N = 0` for `i < j` on the same side of `ζ`. By step 2,
`p_j - p_i` is `-1` in the first case and `0` in the second. So `n = 0` in all cases: `c = a_i + q_i`
does not depend on `i ≠ ζ` (the order is total). (`n31_6`, `N = q_i - q_j`, gives the same.)
If `c = -1` then every `q_i = 0`, so every label is before `ζ`; if `c = 1` then every label is after
`ζ`. Both contradict `strictDense` (no first and no last label). Hence `c = 0`: `q_i = -a_i`.

5. So a label in `exp(gap(A0,B1)) + z` comes before `z` (left side) and one in
`exp(gap(B0,A0)) + z` comes after `z` (right side). The labels are dense, so every component of a gap
contains one, and by step 1 the whole component lies in that side. The two images are disjoint and
cover the complement of `A ∪ B`, so both inclusions are equalities. -/
theorem orientation_band (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_1 : type_of% @IGBlueprint.n32_1) (h31_6 : type_of% @IGBlueprint.n31_6) (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hc : ∀ᵐ x ∂P, ∀ e, CofinalBanks k (wallData L R x) e) :
    ∀ᵐ x ∂P,
      let p := Seed.flow k 0 0
      let A := sheets p (π/2) (wallData L R x).1
      let B := sheets p (-π/2) (wallData L R x).2
      (fun w => pt (Complex.exp w + z)) '' (A 0).gapRegion (B 1)
          = onSphere ((ordinaryContour k (h x)).openSide z .left) ∧
      (fun w => pt (Complex.exp w + z)) '' (B 0).gapRegion (A 0)
          = onSphere ((ordinaryContour k (h x)).openSide z .right) := by
  sorry

lemma side_bij (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side)
    (hw : CellLines k d e)
    (hs : (fun w => pt (Complex.exp w + z)) ''
        ((incidentPair k d e).1.gapRegion (incidentPair k d e).2) = onSphere (c.openSide z e)) :
    let b := incidentPair k d e
    BijOn (fun u => Complex.exp u + z) (b.1.gapRegion b.2) (points (c.openSide z e)) := by
  intro b
  have himg : (fun u => Complex.exp u + z) '' b.1.gapRegion b.2 = points (c.openSide z e) := by
    refine Set.image_injective.2 (show Function.Injective (pt : ℂ → OnePoint ℂ) from
      OnePoint.coe_injective) ?_
    rw [image_image]
    exact hs
  have hinj : InjOn (fun u => Complex.exp u + z) (b.1.gapRegion b.2) :=
    fun u hu v hv huv => (gap_facts k d e hw).2 hu hv (add_right_cancel huv)
  rw [← himg]
  exact hinj.bijOn_image

/- Piece 3: every component of the gap carries a based lens with the dense mark at scale one. -/
theorem lens_exists (k : ℝ) (d : Walls) (e : Side) (z : ℂ) (hw : CellLines k d e)
    (hc : CofinalBanks k d e) (W : Set ℂ)
    (hW : IsComp ((incidentPair k d e).1.gapRegion (incidentPair k d e).2) W) :
    ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points l.dom = W := by
  sorry

/- `lens_facts` is proved in `Lib/N34_4LensFacts`. -/

/- Assembly. -/

lemma isOpenMap_expAdd (z : ℂ) : IsOpenMap (fun u => Complex.exp u + z) :=
  (Homeomorph.addRight z).isOpenMap.comp Complex.isOpenMap_exp

lemma points_window (l : Lens) (z : ℂ) :
    points (l.window z) = (fun u => Complex.exp u + z) '' points l.dom := by
  have h : (fun x => x + z) '' l.physical = (fun u => Complex.exp u + z) '' points l.dom := by
    unfold Lens.physical
    rw [image_image]
  show interior ((fun x => x + z) '' l.physical) = _
  rw [h]
  exact ((isOpenMap_expAdd z) _ l.dom.isOpen).interior_eq

/-- A map bijective, continuous and open on an open set takes components to components. -/
lemma image_component {G V : Set ℂ} {f : ℂ → ℂ} (hf : Continuous f) (hfo : IsOpenMap f)
    (hG : IsOpen G) (hb : BijOn f G V) {w : ℂ} (hw : w ∈ G) :
    f '' connectedComponentIn G w = connectedComponentIn V (f w) := by
  have hsub : connectedComponentIn G w ⊆ G := connectedComponentIn_subset _ _
  refine Subset.antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hw)) ?_
    exact (image_mono hsub).trans hb.mapsTo.image_subset
  · have hfw : f w ∈ V := hb.mapsTo hw
    set C := connectedComponentIn V (f w) with hC
    set A := f '' connectedComponentIn G w with hA
    set B := f '' (G \ connectedComponentIn G w) with hB
    have hAo : IsOpen A := hfo _ hG.connectedComponentIn
    have hBo : IsOpen B := by
      refine hfo _ (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      have hyG := hy.1
      have h1 : connectedComponentIn G y ∈ 𝓝 y :=
        hG.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyG)
      filter_upwards [h1] with t ht
      refine ⟨connectedComponentIn_subset _ _ ht, fun htw => hy.2 ?_⟩
      have e1 := connectedComponentIn_eq ht
      have e2 := connectedComponentIn_eq htw
      rw [e2, ← e1]
      exact mem_connectedComponentIn hyG
    have hAB : Disjoint A B := by
      refine disjoint_left.2 ?_
      rintro y ⟨a, ha, rfl⟩ ⟨c, hc, hac⟩
      exact hc.2 ((hb.injOn hc.1 (hsub ha) hac) ▸ ha)
    have hCsub : C ⊆ A ∪ B := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := hb.surjOn (connectedComponentIn_subset _ _ hy)
      by_cases h : u ∈ connectedComponentIn G w
      · exact Or.inl (mem_image_of_mem f h)
      · exact Or.inr (mem_image_of_mem f ⟨hu, h⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo hBo hAB hCsub
      ⟨f w, mem_connectedComponentIn hfw, mem_image_of_mem f (mem_connectedComponentIn hw)⟩

theorem bandRooms (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_1 : type_of% @IGBlueprint.n32_1) (h31_6 : type_of% @IGBlueprint.n31_6) (h32_2 : type_of% @IGBlueprint.n32_2)
    (h32_3 : type_of% @IGBlueprint.n32_3)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hc : ∀ᵐ x ∂P, ∀ e, CofinalBanks k (wallData L R x) e) :
    ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e := by
  filter_upwards [cellLines k P z h L R h28_3 (by linarith) hu hp hl hr, hc,
    orientation_band k P z h L R h28_3 h29_5 h29_7 h29_8 h32_1 h31_6 h32_2 h32_3 hk hu hp hl hr hc]
    with x hw hc hO e
  set d := wallData L R x with hd
  set c := ordinaryContour k (h x) with hcc
  have hs : (fun w => pt (Complex.exp w + z)) ''
        ((incidentPair k d e).1.gapRegion (incidentPair k d e).2) = onSphere (c.openSide z e) := by
    cases e
    · exact hO.1
    · exact hO.2
  have hbij := side_bij k z d c e (hw e) hs
  have hG := (gap_facts k d e (hw e)).1
  have hfc : Continuous (fun u => Complex.exp u + z) := Complex.continuous_exp.add continuous_const
  refine ⟨hbij, fun U hU => ?_, fun l hl' => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hU
    obtain ⟨w, hw', rfl⟩ := hbij.surjOn hv
    obtain ⟨l, hal, hsc, hdom⟩ :=
      lens_exists k d e z (hw e) (hc e) _ ⟨w, hw', rfl⟩
    refine ⟨l, hal, hsc, ?_⟩
    rw [points_window, hdom]
    exact image_component hfc (isOpenMap_expAdd z) hG hbij hw'
  · obtain ⟨h1, h2⟩ := lens_facts k d e z (hw e) (hc e) l hl'
    refine ⟨h1, h2, ?_⟩
    obtain ⟨w, hw', hdom⟩ := hl'.1.2.1
    refine ⟨Complex.exp w + z, hbij.mapsTo hw', ?_⟩
    rw [points_window, hdom]
    exact image_component hfc (isOpenMap_expAdd z) hG hbij hw'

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

#leftovers IGBlueprint.Lib.N34_4.bandRooms

#leftovers IGBlueprint.Lib.N34_4.cellLines
