import IGBlueprint.Lib.N78_TrlFinObs

/-!
# Node 78.1: the level of the cut is a measurable function of the observation

`rootRadius o` is at least `r` when every disk about 0 of a smaller rational radius lies in the unit disk and misses the two outer lines
(`root_iff`). Hence `rootRadius` and `cutLevel u D` are measurable (`root_meas`, `level_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.E3

/-- The code of the disk of radius `q` about 0. -/
def rootDisk (q : ℚ) : BI := .inl (0, 0, q)

theorem rootDisk_eq (q : ℚ) : bset (rootDisk q) = pt '' ball 0 (q : ℝ) := by
  show pt '' ball (((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) (q : ℝ) = _
  simp

theorem region_disk (o : OuterObservation) {q : ℚ} (hq : 0 < q) :
    ball (0 : ℂ) q ⊆ pt ⁻¹' o.region ↔ bset (rootDisk q) ⊆ off o.paths.1 o.paths.2 := by
  have h0 : pt 0 ∈ bset (rootDisk q) := by
    rw [rootDisk_eq]; exact ⟨0, mem_ball_self (by exact_mod_cast hq), rfl⟩
  rw [← image_subset_iff, ← rootDisk_eq]
  constructor
  · exact fun h => h.trans (connectedComponentIn_subset _ _)
  · exact fun h => (isPreconnected_bset _).subset_connectedComponentIn h0 h

theorem root_iff (o : OuterObservation) {r : ℝ} (hr : 0 < r) :
    r ≤ rootRadius o ↔ r ≤ 1 ∧ ∀ q : ℚ, 0 < q → (q : ℝ) < r → bset (rootDisk q) ⊆ off o.paths.1 o.paths.2 := by
  have hne : ((pt ⁻¹' o.region ∩ ball (0 : ℂ) 1)ᶜ).Nonempty := ⟨1, fun h => by simpa using h.2⟩
  have key : r ≤ rootRadius o ↔ ball (0 : ℂ) r ⊆ pt ⁻¹' o.region ∩ ball 0 1 := by
    rw [rootRadius, le_infDist hne]
    constructor
    · intro h z hz
      by_contra hn
      exact absurd (h hn) (not_le.2 (by rwa [mem_ball, dist_comm] at hz))
    · intro h y hy
      by_contra hn
      exact hy (h (by rw [mem_ball, dist_comm]; exact not_le.1 hn))
  rw [key]
  constructor
  · intro h
    refine ⟨?_, fun q hq hqr => (region_disk o hq).1 fun z hz => (h (ball_subset_ball hqr.le hz)).1⟩
    by_contra hn
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) r := by simpa using not_le.1 hn
    simpa using (h h1).2
  · rintro ⟨h1, h⟩ z hz
    have hz' : ‖z‖ < r := by simpa using hz
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn hz'
    have hq : (0 : ℚ) < q := by exact_mod_cast (norm_nonneg z).trans_lt h2
    exact ⟨(region_disk o hq).2 (h q hq h3) (by simpa using h2), ball_subset_ball h1 hz⟩

theorem root_meas : Measurable rootRadius := by
  have hp : Measurable fun o : OuterObservation => o.paths := measurable_fst.comp (comap_measurable
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)))
  refine measurable_of_Ici fun r => ?_
  rcases le_or_gt r 0 with hr | hr
  · have : rootRadius ⁻¹' Ici r = univ := eq_univ_of_forall fun o => hr.trans infDist_nonneg
    rw [this]; exact .univ
  · have e : rootRadius ⁻¹' Ici r = {_o | r ≤ 1} ∩ ⋂ q : ℚ, {o | 0 < q → (q : ℝ) < r → bset (rootDisk q) ⊆ off o.paths.1 o.paths.2} := by
      ext o
      simp only [mem_preimage, mem_Ici, mem_inter_iff, mem_iInter]
      exact root_iff o hr
    rw [e]
    refine (MeasurableSet.const _).inter (.iInter fun q => ?_)
    by_cases h : 0 < q ∧ (q : ℝ) < r
    · have : {o : OuterObservation | 0 < q → (q : ℝ) < r → bset (rootDisk q) ⊆ off o.paths.1 o.paths.2} =
          {o | Disjoint o.paths.1.trace (bset (rootDisk q))} ∩ {o | Disjoint o.paths.2.trace (bset (rootDisk q))} := by
        ext o
        exact ⟨fun h' => (sub_off_iff _ _ _).1 (h' h.1 h.2), fun h' _ _ => (sub_off_iff _ _ _).2 h'⟩
      rw [this]
      exact (meas_avoid (measurable_fst.comp hp) _).inter (meas_avoid (measurable_snd.comp hp) _)
    · have : {o : OuterObservation | 0 < q → (q : ℝ) < r → bset (rootDisk q) ⊆ off o.paths.1 o.paths.2} = univ :=
        eq_univ_of_forall fun o h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]; exact .univ

/-- **The level of the cut is measurable in the observation.** -/
theorem level_meas (u D : ℝ) : Measurable (cutLevel u D) :=
  Nat.measurable_ceil.comp ((measurable_const.sub (Real.measurable_log.comp root_meas)).add measurable_const)

end IGBlueprint.E3
