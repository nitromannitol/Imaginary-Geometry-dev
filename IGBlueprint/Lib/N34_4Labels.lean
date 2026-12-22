import IGBlueprint.S32Order
import IGBlueprint.S32Walls
import IGBlueprint.S32Contour
import IGBlueprint.S28Graph
import IGBlueprint.Lib.N34_3_Orient

/-! First piece of the orientation for `2 < k < 4` (34.4 `orientation_band`): a dense list of labels
with `z` as label `0`, whole trees with the given rays at `z`, and the two ports of a label which is
off the walls, read from the side of the contour on which it lies. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- A finite point of the closed right side is visited in the future. -/
theorem of_mem_side_right {c : Contour} (hc : c.proper) (z : ℂ) {v : ℂ}
    (hv : pt v ∈ (c.side z .right).trace) : ∃ t ≥ c.through z, c.η t = v := by
  rw [side_trace hc z .right] at hv
  rcases sideRun_right c z hv with h | ⟨q, ⟨t, ht, rfl⟩, h⟩
  · exact absurd h (OnePoint.coe_ne_infty v)
  · exact ⟨t, ht, OnePoint.coe_injective h⟩

/-- Whole trees through a dense list of labels, with the given rays at the base point `z`. A label
on the left side has ports `0` (angle `π/2`) and `1` (angle `-π/2`) at the base point, one on the
right side has ports `1` and `0`. -/
theorem label_sides (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h32_1 : type_of% @IGBlueprint.n32_1)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (hflow : flowing k) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hgood : (Seed.flow k 0 0).good) (hperp : (Seed.flow k 0 0).r = period k) :
    ∃ (zz : SeedList) (L' R' : Ω → Tree), zz 0 = z ∧ distinctDense zz ∧
      (∀ x, L' x 0 = L x) ∧ (∀ x, R' x 0 = R x) ∧
      planeSamples k (π/2) P zz h L' ∧ planeSamples k (-π/2) P zz h R' ∧
      ∀ᵐ x ∂P, orderedCells k zz (L' x) (R' x) ∧
        (ordinaryContour k (h x)).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x)) ∧
        ∀ j, j ≠ 0 →
          (pt (zz j) ∈ onSphere ((ordinaryContour k (h x)).openSide z .left) →
            port k (π/2) zz (L' x) j 0 = 0 ∧ port k (-π/2) zz (R' x) j 0 = 1) ∧
          (pt (zz j) ∈ onSphere ((ordinaryContour k (h x)).openSide z .right) →
            port k (π/2) zz (L' x) j 0 = 1 ∧ port k (-π/2) zz (R' x) j 0 = 0) := by
  haveI := hp
  set p := Seed.flow k 0 0 with hpd
  have hfit : (Background.plane (period k)).fits (.flow k 0 0) := hl.1
  have hhl : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  obtain ⟨F, hF⟩ : ∃ F, PlaneVersion p F := (h28_3 k 0 0 hflow (by
    have := N28_4.chi_pos28 hflow
    linarith)).2.2.2.1
  have hsample : ∀ (w : ℂ) (θ : ℝ), ∃ Y : Ω → Ray,
      RaySample (.plane (period k)) p P w θ h Y := by
    intro w θ
    have h1 := exists_sample_at hgood (P := P) (h := h) (by rw [hperp]; exact hhl) hF w θ
    rwa [hperp] at h1
  obtain ⟨zz, hz0, hdd⟩ := exists_seedList z
  choose YL hYL using fun i => hsample (zz i) (π/2)
  choose YR hYR using fun i => hsample (zz i) (-π/2)
  let L' : Ω → ℕ → Ray := fun x i => if i = 0 then L x else YL i x
  let R' : Ω → ℕ → Ray := fun x i => if i = 0 then R x else YR i x
  have hL' : ∀ i, RaySample (.plane (period k)) p P (zz i) (π/2) h (fun x => L' x i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hz0]
      exact hl.2.2
    · have e : (fun x => L' x i) = YL i := funext fun x => if_neg hi
      rw [e]
      exact hYL i
  have hR' : ∀ i, RaySample (.plane (period k)) p P (zz i) (-π/2) h (fun x => R' x i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hz0]
      exact hr.2.2
    · have e : (fun x => R' x i) = YR i := funext fun x => if_neg hi
      rw [e]
      exact hYR i
  have hsl : planeSamples k (π/2) P zz h L' := ⟨hflow, hfit, hp, hhl, hL'⟩
  have hsr : planeSamples k (-π/2) P zz h R' := ⟨hflow, hfit, hp, hhl, hR'⟩
  refine ⟨zz, L', R', hz0, hdd, fun x => if_pos rfl, fun x => if_pos rfl, hsl, hsr, ?_⟩
  have hreal := (h32_2 k hflow).1.2 P zz h L' R' ⟨hdd, hsl, hsr⟩
  have hcells := (h32_1 k P zz h L' R' ⟨hdd, hsl, hsr⟩).1
  have hcb := (h32_3 k P z h L R hflow hp hl hr).1
  filter_upwards [hreal, hcells, hcb] with x hre hoc hcbx
  set c := ordinaryContour k (h x) with hc
  have hcc : c = planeContour k (reduceField (period k) (h x)) := rfl
  rw [← hcc] at hre
  change c.commonBoundary z (planeBranch z (L x)) (planeBranch z (R x)) at hcbx
  obtain ⟨harea, -, huniq, hmark, -⟩ := hre
  have hprop : c.proper := harea.1
  refine ⟨hoc, hcbx, fun j hj => ?_⟩
  have hjz : zz j ≠ z := fun h1 => hj (hdd.2 (h1.trans hz0.symm))
  have hsub : ∀ (v : ℂ) (e : Side), pt v ∈ onSphere (c.openSide z e) →
      pt v ∈ (c.side z e).trace := by
    intro v e ⟨q, hq, hqv⟩
    rw [← hqv]
    exact (interior_subset (s := (c.side z e).finiteTrace) hq : q ∈ (c.side z e).finiteTrace)
  have hmw : c.atMark (zz j) := hmark j
  have hηz : c.η (c.through z) = z := by
    have h1 : c.through z ∈ c.η ⁻¹' ({z} : Set ℂ) := by
      rw [hcbx.1]
      rfl
    exact h1
  have htime : ∀ t, c.η t = zz j → t = c.through (zz j) ∧ t ≠ c.through z := by
    intro t ht
    have h1 : t ∈ c.η ⁻¹' ({zz j} : Set ℂ) := ht
    rw [hmw] at h1
    exact ⟨h1, fun h2 => hjz (by rw [← ht, h2, hηz])⟩
  obtain ⟨-, T, -, -, hT, hTz⟩ := huniq.1
  have hTc : ∀ i, T i = c.through (zz i) := by
    intro i
    have h2 : T i ∈ c.η ⁻¹' ({zz i} : Set ℂ) := hTz i
    rw [hmark i] at h2
    exact h2
  have hstr : strictDense (leftOrder k zz (L' x)) := hoc.1
  have heq : leftOrder k zz (L' x) = rightOrder k zz (R' x) := hoc.2.2.1
  have hrj : rightOrder k zz (R' x) j 0 ↔ leftOrder k zz (L' x) j 0 := by rw [heq]
  constructor
  · intro hw
    obtain ⟨t, ht, htw⟩ := of_mem_side_left hprop z (hsub _ .left hw)
    obtain ⟨htt, htz⟩ := htime t htw
    have hord : leftOrder k zz (L' x) j 0 := by
      refine (hT j 0).2 ?_
      rw [hTc j, hTc 0, hz0, ← htt]
      exact lt_of_le_of_ne ht htz
    exact ⟨hord.2, (hrj.2 hord).2⟩
  · intro hw
    obtain ⟨t, ht, htw⟩ := of_mem_side_right hprop z (hsub _ .right hw)
    obtain ⟨htt, htz⟩ := htime t htw
    have hord : leftOrder k zz (L' x) 0 j := by
      refine (hT 0 j).2 ?_
      rw [hTc j, hTc 0, hz0, ← htt]
      exact lt_of_le_of_ne ht htz.symm
    have hnot : ¬leftOrder k zz (L' x) j 0 := fun h' => hstr.1 0 (hstr.2.1 _ _ _ hord h')
    have h1 : port k (π/2) zz (L' x) j 0 ≠ 0 := fun h' => hnot ⟨hj, h'⟩
    have h2 : port k (-π/2) zz (R' x) j 0 ≠ 1 := fun h' => hnot (hrj.1 ⟨hj, h'⟩)
    exact ⟨by omega, by omega⟩

end IGBlueprint.Lib.N34_4
