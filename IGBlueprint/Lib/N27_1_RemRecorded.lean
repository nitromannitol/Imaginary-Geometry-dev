import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N22_1RayMeas

/-! Node 27.1, piece 8.03: the remaining window is recorded at the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

/-- The window left by the closure of the sampled rational values of a ray. -/
def sampledWin (U : Window) (y : ℝ × PlaneRay) : Window :=
  win (points U \ closure (insert 0 (y.2.η '' {s : ℝ | (∃ q : ℚ, (q:ℝ) = s) ∧ s ≤ y.1})))

theorem measurable_sampledWin (U : Window) : Measurable (sampledWin U) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨O, hO, rfl⟩
  have he : sampledWin U ⁻¹' {V : Window | (O \ points V).Nonempty} =
      {y : ℝ × PlaneRay | O ⊆ points U ∧ (0 : ℂ) ∉ O ∧
        ∀ q : ℚ, (q:ℝ) ≤ y.1 → y.2.η q ∉ O}ᶜ := by
    ext y
    have h1 : (O ⊆ points (sampledWin U y)) ↔ (O ⊆ points U ∧ (0 : ℂ) ∉ O ∧
        ∀ q : ℚ, (q:ℝ) ≤ y.1 → y.2.η q ∉ O) := by
      change O ⊆ interior (points U \ _) ↔ _
      rw [hO.subset_interior_iff, subset_sdiff]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        have h' := h.mono_right subset_closure
        rw [disjoint_insert_right] at h'
        refine ⟨h'.1, fun q hq hmem => ?_⟩
        exact disjoint_left.1 h'.2 hmem ⟨q, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
      · rintro ⟨h0, h⟩
        refine Disjoint.closure_right ?_ hO
        rw [disjoint_insert_right]
        refine ⟨h0, disjoint_left.2 ?_⟩
        rintro z hz ⟨s, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
        exact h q hq hz
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, sdiff_nonempty]
    exact not_congr h1
  rw [he]
  refine MeasurableSet.compl ?_
  have hset : {y : ℝ × PlaneRay | O ⊆ points U ∧ (0 : ℂ) ∉ O ∧
        ∀ q : ℚ, (q:ℝ) ≤ y.1 → y.2.η q ∉ O} =
      {_y : ℝ × PlaneRay | O ⊆ points U ∧ (0 : ℂ) ∉ O} ∩
        ⋂ q : ℚ, ({y : ℝ × PlaneRay | (q:ℝ) ≤ y.1}ᶜ ∪ (fun y => y.2.η q) ⁻¹' Oᶜ) := by
    ext y
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage,
      imp_iff_not_or, and_assoc]
  rw [hset]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun q => ?_)
  exact (measurableSet_le measurable_const measurable_fst).compl.union
    (((N24_5.measurable_rayη q).comp measurable_snd) hO.measurableSet.compl)

theorem sampled_closure {e : PlaneRay} {T : ℝ} (hc : ContinuousOn e.η (Iic T))
    (hK : IsClosed (e.trace T)) :
    closure (insert 0 (e.η '' {s : ℝ | (∃ q : ℚ, (q:ℝ) = s) ∧ s ≤ T})) = e.trace T := by
  refine Subset.antisymm (closure_minimal ?_ hK) ?_
  · exact insert_subset_insert (image_mono fun s hs => hs.2)
  · rintro z (rfl | ⟨s, hs, rfl⟩)
    · exact subset_closure (mem_insert _ _)
    have hd : Iio T ⊆ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
    have hs' : s ∈ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : closure (Iio T) ⊆ closure (Iio T ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal hd isClosed_closure
      rw [closure_Iio] at h1
      exact h1 hs
    have hsub : Iio T ∩ range ((↑) : ℚ → ℝ) ⊆ Iic T := fun u hu => mem_Iic.2 (le_of_lt hu.1)
    have h2 := ((hc s hs).mono hsub).mem_closure_image hs'
    refine closure_mono ?_ h2
    rintro w ⟨u, ⟨hu, q, rfl⟩, rfl⟩
    exact mem_insert_of_mem _ ⟨q, ⟨⟨q, rfl⟩, le_of_lt hu⟩, rfl⟩

section
variable {U : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}

theorem remRecorded (ho : AEMeasurable (oldObs τ) J)
    (hr : ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1)) :
    Recorded J (cutG J τ) (remWin τ) := by
  refine recorded_of_oldObs ho (measurable_sampledWin U) ?_
  filter_upwards [hr] with x hx
  set T := τ x.1 with hT
  have hcont : ContinuousOn x.1.η (Iic T) := hx.1.1.2.2.1
  have htr : (x.1.absolute T).trace T = x.1.trace T := by
    rw [N22_1.trace_absolute, min_self]
  have hcont' : ContinuousOn (x.1.absolute T).η (Iic T) := by
    refine hcont.congr fun s hs => ?_
    change x.1.η (min T s) = x.1.η s
    rw [min_eq_right (mem_Iic.1 hs)]
  have h := sampled_closure hcont' (htr ▸ hx.2.1.isClosed)
  change win (points U \ x.1.trace T) = sampledWin U (T, x.1.absolute T)
  unfold sampledWin
  rw [h, htr]
end

end Items
end IGBlueprint.Lib.N27_1.Q025
