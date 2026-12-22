/-
Root file, not part of the library: it derives `wideNoise` from the pieces below; the open ones carry `sorry`.

Open: `noise_given` (not refereed; derived in NoiseGivenRoot.lean).
`side_read` is proved: `N34_4SideRead`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.S29Cones
import IGBlueprint.S28Graph
import IGBlueprint.S32Contour

/-! Sub-root of `wideNoise` (node 34.3, card 14).

`side_read`: on the event, the left side curve of the contour is a function of the
walls and of the field off the right disk (read through `wallSplit`, the left open
side lying off the closure of the right window). `noise_given`: the lens field of
the right disk is independent of the walls and of the field off the disk, with
plain heights (steps 1 to 7 of card 14: full slit and `n29_8`, then `n4_5`).
`wideNoise_of` adjoins the left side to the condition (step 8). The open nodes
29.7, 29.8 and 28.3 enter `noise_given`, and 32.2 (area times of the contour,
for the disjointness of the two open sides) enters `side_read`, as frozen statements. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- A condition with a fixed law may be replaced by a measurable function of it. -/
theorem given_const_comp {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {J : Measure Ω} {G : Ω → X} {F : Ω → Y}
    {μ : Measure Y} (h : Given J G F (fun _ => μ)) {g : X → Z} (hg : Measurable g)
    {G' : Ω → Z} (hG' : G' =ᵐ[J] g ∘ G) : Given J G' F (fun _ => μ) := by
  obtain ⟨hG, hF, _, hpr, hrect⟩ := h
  have hG'm : AEMeasurable G' J := (hg.comp_aemeasurable hG).congr hG'.symm
  refine ⟨hG'm, hF, aemeasurable_const, ?_, fun A B hA hB => ?_⟩
  · by_cases hJ : J = 0
    · simp [hJ]
    · have : (ae (J.map G)).NeBot := by
        rw [ae_neBot]
        intro h0
        exact hJ (Measure.measure_univ_eq_zero.1 (by
          rw [← preimage_univ (f := G), ← Measure.map_apply_of_aemeasurable hG .univ, h0]
          rfl))
      obtain ⟨_, hμ⟩ := hpr.exists
      exact ae_of_all _ fun _ => hμ
  · have h1 : {x | G' x ∈ A ∧ F x ∈ B} =ᵐ[J] {x | G x ∈ g ⁻¹' A ∧ F x ∈ B} := by
      filter_upwards [hG'] with x hx
      change (G' x ∈ A ∧ F x ∈ B) = (g (G x) ∈ A ∧ F x ∈ B)
      rw [hx]
      rfl
    have h2 : G' ⁻¹' A =ᵐ[J] G ⁻¹' (g ⁻¹' A) := by
      filter_upwards [hG'] with x hx
      change (G' x ∈ A) = (g (G x) ∈ A)
      rw [hx]
      rfl
    rw [measure_congr h1, hrect _ _ (hg hA) hB, Measure.restrict_congr_set h2]

variable {Ω : Type} [MeasurableSpace Ω]

/-- Piece 1: the left side is read from the walls and the field off the disk. -/
theorem side_read (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : type_of% @IGBlueprint.n32_2)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    ∃ f : Walls × Patch → Curve, Measurable f ∧
      (fun x => (c x).side z .left) =ᵐ[J]
        (fun x => f (d x, offDisk (l x) z (wallSection k L h x))) := by
  sorry

/-- Piece 2: the noise of the right disk given the walls and the field off it. -/
theorem noise_given (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, (ordinaryContour k (h x)).singleDisk k (wallData L R x) z)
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
    Given J (fun x => (d x, offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  sorry

/-- `wideNoise` of the root, from the two pieces. -/
theorem wideNoise_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_2 : type_of% @IGBlueprint.n32_2)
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
  intro c d J l F
  have h1 := noise_given k P z h L R h28_3 h29_7 h29_8 hk hu hp hl hr hg w hb
  obtain ⟨f, hf, hae⟩ := side_read k P z h L R h32_2 hk hu hp hl hr hg hs w
  refine given_const_comp h1 (g := fun q => (q.1, f q, q.2))
    (measurable_fst.prodMk (hf.prodMk measurable_snd)) ?_
  filter_upwards [hae] with x hx
  change (d x, (c x).side z .left, _) = (d x, f _, _)
  exact congrArg (fun a => (d x, a, offDisk (l x) z (wallSection k L h x))) hx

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

#leftovers IGBlueprint.Lib.N34_3.wideNoise_of

end
