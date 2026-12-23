import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N2_3Obs

/-!
# The component of a window at a point, and the rest of the window (node 34.4)

Both are measurable functions of the window. The order of two seeds of a room is read with the room (the component of
the complement of the walls at a marked point) as one part of that complement and everything else as the other part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N4_5ZQ

/-- The component of `U` at `w`. -/
def compAt (w : ℂ) (U : Window) : Window := win (connectedComponentIn (points U) w)

/-- The rest of `U`. -/
def restAt (w : ℂ) (U : Window) : Window := win (points U \ connectedComponentIn (points U) w)

theorem points_compAt (w : ℂ) (U : Window) : points (compAt w U) = connectedComponentIn (points U) w :=
  (U.isOpen.connectedComponentIn).interior_eq

theorem points_restAt (w : ℂ) (U : Window) : points (restAt w U) = points U \ connectedComponentIn (points U) w := by
  refine IsOpen.interior_eq (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  refine mem_of_superset ((U.isOpen.connectedComponentIn).mem_nhds (mem_connectedComponentIn hx.1)) fun y hy => ?_
  refine ⟨connectedComponentIn_subset _ _ hy, fun hyw => hx.2 ?_⟩
  have e : connectedComponentIn (points U) w = connectedComponentIn (points U) x :=
    (connectedComponentIn_eq hyw).trans (connectedComponentIn_eq hy).symm
  rw [e]; exact mem_connectedComponentIn hx.1

/-- Lying in the component at `w` is a measurable event of the window, for a compact set. -/
theorem measurableSet_subset_compAt {K : Set ℂ} (hK : IsCompact K) (w : ℂ) :
    MeasurableSet {U : Window | K ⊆ connectedComponentIn (points U) w} := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have e : {U : Window | K ⊆ connectedComponentIn (points U) w} =
      ⋃ s : Finset (ℚ × ℚ × ℚ),
        {U : Window | K ⊆ Kc s ∧ w ∈ Kc s ∧ IsPreconnected (Kc s) ∧ Kc s ⊆ points U} := by
    ext U
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      have hw := connectedComponentIn_nonempty_iff.1 ⟨y, h hy⟩
      have hUo : IsOpen (points U) := U.isOpen
      obtain ⟨s, hKs, hsU, hsc, hws⟩ := exists_Kc hUo.connectedComponentIn
        isPreconnected_connectedComponentIn (mem_connectedComponentIn hw) hK h
      exact ⟨s, hKs, hws, hsc, hsU.trans (connectedComponentIn_subset _ _)⟩
    · rintro ⟨s, hKs, hws, hsc, hsU⟩
      exact hKs.trans (hsc.subset_connectedComponentIn hws hsU)
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  exact (MeasurableSet.const (K ⊆ Kc s)).inter
    ((MeasurableSet.const (w ∈ Kc s)).inter
      ((MeasurableSet.const (IsPreconnected (Kc s))).inter
        (N2_3.measurableSet_subset_window (isCompact_Kc s))))

/-- An open set is inside `S` when the finite unions of rational balls inside it are. -/
theorem subset_iff_Kc {W S : Set ℂ} (hW : IsOpen W) :
    W ⊆ S ↔ ∀ s : Finset (ℚ × ℚ × ℚ), Kc s ⊆ W → Kc s ⊆ S := by
  refine ⟨fun h s hs => hs.trans h, fun h x hx => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hW x hx
  obtain ⟨s, h1, h2, -, -⟩ := exists_Kc (U := Metric.ball x r) Metric.isOpen_ball
    (convex_ball x r).isPreconnected (Metric.mem_ball_self hr) (K := {x}) isCompact_singleton
    (singleton_subset_iff.2 (Metric.mem_ball_self hr))
  exact h s (h2.trans hb) (h1 rfl)

theorem measurableSet_open_subset {W : Set ℂ} (hW : IsOpen W) (S : Window → Set ℂ)
    (hS : ∀ K : Set ℂ, IsCompact K → MeasurableSet {U : Window | K ⊆ S U}) :
    MeasurableSet {U : Window | W ⊆ S U} := by
  have e : {U : Window | W ⊆ S U} = ⋂ s : Finset (ℚ × ℚ × ℚ), {U : Window | Kc s ⊆ W → Kc s ⊆ S U} := by
    ext U
    simp only [mem_iInter, mem_setOf_eq]
    exact subset_iff_Kc hW
  rw [e]
  refine MeasurableSet.iInter fun s => ?_
  by_cases hs : Kc s ⊆ W
  · simpa [hs] using hS _ (isCompact_Kc s)
  · simp [hs]

/-- A function into windows is measurable when containing an open set is a measurable event. -/
theorem measurable_window_of_subset (f : Window → Window)
    (hf : ∀ W : Set ℂ, IsOpen W → MeasurableSet {U : Window | W ⊆ points (f U)}) : Measurable f := by
  refine measurable_generateFrom ?_
  rintro B ⟨W, hW, rfl⟩
  have e : f ⁻¹' {V : Window | (W \ points V).Nonempty} = {U : Window | W ⊆ points (f U)}ᶜ := by
    ext U
    simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, Set.diff_nonempty]
  rw [e]
  exact (hf W hW).compl

theorem comp_meas (w : ℂ) : Measurable (compAt w) ∧ Measurable (restAt w) := by
  refine ⟨measurable_window_of_subset _ fun W hW => ?_, measurable_window_of_subset _ fun W hW => ?_⟩
  · simp only [points_compAt]
    exact measurableSet_open_subset hW _ fun K hK => measurableSet_subset_compAt hK w
  · simp only [points_restAt]
    -- `W` is inside the window and no rational point of `W` is in the component
    have e : {U : Window | W ⊆ points U \ connectedComponentIn (points U) w} =
        {U : Window | W ⊆ points U} ∩ ⋂ n : ℕ,
          {U : Window | TopologicalSpace.denseSeq ℂ n ∈ W →
            ¬ {TopologicalSpace.denseSeq ℂ n} ⊆ connectedComponentIn (points U) w} := by
      ext U
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, singleton_subset_iff]
      constructor
      · intro h
        exact ⟨fun x hx => (h hx).1, fun n hn => (h hn).2⟩
      · rintro ⟨h1, h2⟩ x hx
        refine ⟨h1 hx, fun hxc => ?_⟩
        have hUo : IsOpen (points U) := U.isOpen
        obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
          (hW.inter hUo.connectedComponentIn) ⟨x, hx, hxc⟩
        exact h2 n hn.1 hn.2
    rw [e]
    refine (measurableSet_open_subset hW _ fun K hK => N2_3.measurableSet_subset_window hK).inter
      (MeasurableSet.iInter fun n => ?_)
    by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ W
    · convert (measurableSet_subset_compAt (K := {TopologicalSpace.denseSeq ℂ n}) isCompact_singleton w).compl using 1
      ext U
      simp [hn]
    · simp [hn]

end IGBlueprint.Lib.N34_4
