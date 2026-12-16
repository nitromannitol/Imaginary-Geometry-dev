import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory

/-! # Node 21.3: the geometric hypotheses of harmonic averaging under admissibility

Items 1a-1c of report 027: the hypotheses of `greenCov_outside_sub` hold for every admissible
plane ray (hence `J`-a.e. under a plane prescription, `PlanePrescription` asks
`∀ᵐ x ∂J, x.1.admissible`).

* `isClosed_trace`: the trace is closed (`η → 0` at `-∞`, `η` continuous on `Iic t`).
* `reciprocalDisk_inv`: `inv t` is the normalized exterior map (`atTip`).
* `far_at_cut`, `far_mono`, `exists_far`: the condition `hfar` holds at the cut `t = s`, persists
  on `[s, t]` once it holds at `t`, and holds on some `[s, s + ε]`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- **The trace is closed.** -/
theorem isClosed_trace (e : PlaneRay) (t : ℝ) (h0 : Tendsto e.η atBot (𝓝 0))
    (hc : ContinuousOn e.η (Iic t)) : IsClosed (e.trace t) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_cases hz0 : z = 0
  · rw [hz0]; exact mem_insert _ _
  set ε := ‖z‖ / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨S, hS⟩ := (atBot_basis.tendsto_iff Metric.nhds_basis_ball).1 h0 ε hεpos
  set S' := min S t
  have hK : IsCompact (e.η '' Icc S' t) :=
    isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Iic_self)
  have hsub : e.trace t ⊆ closedBall 0 ε ∪ e.η '' Icc S' t := by
    rintro y (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl (mem_closedBall_self hεpos.le)
    by_cases huS : u ≤ S'
    · exact Or.inl (ball_subset_closedBall (hS.2 u (huS.trans (min_le_left _ _))))
    · exact Or.inr ⟨u, ⟨(not_le.1 huS).le, hu⟩, rfl⟩
  have hcl := closure_minimal hsub (isClosed_closedBall.union hK.isClosed) hz
  rcases hcl with h | h
  · rw [mem_closedBall, dist_zero_right] at h
    have : 0 < ‖z‖ := norm_pos_iff.2 hz0
    linarith
  · obtain ⟨u, hu, rfl⟩ := h
    exact mem_insert_of_mem _ ⟨u, hu.2, rfl⟩

theorem isClosed_trace_of_admissible {e : PlaneRay} (he : e.admissible) (t : ℝ) :
    IsClosed (e.trace t) :=
  isClosed_trace e t (he.2 t).1.1 (he.2 t).1.2.2.1

/-- **The exterior map at every capacity.** -/
theorem reciprocalDisk_inv {e : PlaneRay} (he : e.admissible) (t : ℝ) :
    reciprocalDisk (e.trace t) t (e.inv t) :=
  ((he.2 t).1.2.2.2 t le_rfl).2.1.1

/-- The far condition of `greenCov_outside_sub` at the cut, later capacity `t`. -/
def Far (e : PlaneRay) (s t δ : ℝ) : Prop :=
  ∀ w ∈ closedBall (0 : ℂ) δ, w ≠ 0 → chart (e.inv s) w ∉ e.trace t

theorem far_mono (e : PlaneRay) {s t t' δ : ℝ} (h : Far e s t δ) (htt : t' ≤ t) :
    Far e s t' δ := fun w hw hw0 hm => h w hw hw0 (trace_mono e htt hm)

theorem far_at_cut {e : PlaneRay} (he : e.admissible) (s : ℝ) {δ : ℝ} (hδ1 : δ < 1) :
    Far e s s δ := by
  intro w hw hw0 hm
  have hs := reciprocalDisk_inv he s
  have hP := mem_puncDisc (closedBall_subset_ball hδ1 hw) hw0
  have h := (isConformalBijection_chart hs).2.mapsTo hP
  exact connectedComponentIn_subset _ _ (mem_planePart.1 h) ⟨_, hm, rfl⟩

/-- The chart image of the punctured closed ball is closed in `ℂ`. -/
theorem isClosed_chart_image {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f)
    {δ : ℝ} (hδ1 : δ < 1) : IsClosed (chart f '' (closedBall 0 δ \ {0})) := by
  have hdisc : pt '' closedBall (0 : ℂ) δ ⊆ closure disc := fun x hx => subset_closure (by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, closedBall_subset_ball hδ1 hy, rfl⟩)
  have hK : IsCompact (f '' (pt '' closedBall (0 : ℂ) δ)) :=
    ((isCompact_closedBall (0 : ℂ) δ).image OnePoint.continuous_coe).image_of_continuousOn
      (hf.1.2.mono hdisc)
  have he : chart f '' (closedBall 0 δ \ {0}) = pt ⁻¹' (f '' (pt '' closedBall (0 : ℂ) δ)) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      have hP := mem_puncDisc (closedBall_subset_ball hδ1 hw) hw0
      exact ⟨pt w, ⟨w, hw, rfl⟩, chart_spec hf hP⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, hwz⟩
      have hw0 : w ≠ 0 := by
        rintro rfl; rw [hf.2.1] at hwz; exact pt_ne_pole z hwz.symm
      have hP := mem_puncDisc (closedBall_subset_ball hδ1 hw) hw0
      refine ⟨w, ⟨hw, hw0⟩, pt_injective ?_⟩
      rw [← chart_spec hf hP, hwz]
  rw [he]
  exact hK.isClosed.preimage OnePoint.continuous_coe

/-- **The far condition holds on an initial interval after the cut.** -/
theorem exists_far {e : PlaneRay} (he : e.admissible) (s : ℝ) {δ : ℝ} (hδ1 : δ < 1) :
    ∃ ε > 0, Far e s (s + ε) δ := by
  set A := chart (e.inv s) '' (closedBall 0 δ \ {0})
  have hA : IsClosed A := isClosed_chart_image (reciprocalDisk_inv he s) hδ1
  have htip : e.η s ∉ A := by
    rintro ⟨w, ⟨hw, hw0⟩, hwz⟩
    exact far_at_cut he s hδ1 w hw hw0 (hwz ▸ mem_insert_of_mem _ ⟨s, le_refl s, rfl⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl _ htip
  have hc : ContinuousWithinAt e.η (Iic (s + 1)) s :=
    (he.2 (s + 1)).1.2.2.1 s (by simp)
  obtain ⟨η₀, hη₀, hcont⟩ := Metric.continuousWithinAt_iff.1 hc r hr
  refine ⟨min η₀ 1 / 2, by positivity, fun w hw hw0 hm => ?_⟩
  rcases hm with hm | ⟨u, hu, hmu⟩
  · exact far_at_cut he s hδ1 w hw hw0 (hm ▸ mem_insert _ _)
  by_cases hus : u ≤ s
  · exact far_at_cut he s hδ1 w hw hw0 (hmu ▸ mem_insert_of_mem _ ⟨u, hus, rfl⟩)
  have hu' : u ∈ Iic (s + 1) := by
    have : u ≤ s + min η₀ 1 / 2 := hu
    simp only [mem_Iic]; linarith [min_le_right η₀ 1]
  have hd : dist u s < η₀ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [not_le.1 hus])]
    have : u ≤ s + min η₀ 1 / 2 := hu
    linarith [min_le_left η₀ 1, min_le_right η₀ 1]
  exact hball (hcont hu' hd) ⟨w, ⟨hw, hw0⟩, hmu.symm⟩

end IGBlueprint.Lib.N21_3
