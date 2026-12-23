import IGBlueprint.Lib.N28_2P3Ret
import IGBlueprint.Lib.N24_3FinStop

/-!
# Node 28.2, piece P3: the first return is a stop

`meas_self`: the meeting of a ray with its own past during a compact time interval is measurable. `ret_stop`: the first
time after `q'` at which the ray is on its trace at `q` or off the window, cut at the exit time, is an exit stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N22_1Fin

/-- The trace is approached along rational times. -/
theorem infDist_trace {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) (q : ℝ) (w : ℂ) (c : ℝ) :
    infDist w (e.trace q) < c ↔ ∃ u : ℚ, dist w (e.η (min u q)) < c := by
  rw [infDist_lt_iff (show (e.trace q).Nonempty from ⟨0, mem_insert _ _⟩)]
  constructor
  · intro h
    have h1 : ∃ u : ℝ, dist w (e.η (min u q)) < c := by
      obtain ⟨y, rfl | ⟨u, hu, rfl⟩, hy⟩ := h
      · have h2 : Tendsto (fun u => dist w (e.η u)) atBot (𝓝 (dist w 0)) := tendsto_const_nhds.dist h0
        obtain ⟨u, hu, hu'⟩ := ((h2.eventually (gt_mem_nhds hy)).and (eventually_le_atBot q)).exists
        exact ⟨u, by rwa [min_eq_left hu']⟩
      · exact ⟨u, by rwa [min_eq_left (mem_Iic.1 hu)]⟩
    have ho : IsOpen {u : ℝ | dist w (e.η (min u q)) < c} :=
      isOpen_lt (continuous_const.dist (hc.comp (continuous_id.min continuous_const))) continuous_const
    obtain ⟨u, hu⟩ := Rat.denseRange_cast.exists_mem_open ho h1
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, mem_insert_of_mem _ ⟨_, mem_Iic.2 (min_le_right _ _), rfl⟩, hu⟩

/-- **Meeting the own past** during `[a, b]` is a measurable event. -/
theorem meas_self (q a b : ℝ) : ∃ M : Set PlaneRay, MeasurableSet M ∧ ∀ e : PlaneRay, Continuous e.η →
    Tendsto e.η atBot (𝓝 0) → (e ∈ M ↔ ∃ t ∈ Icc a b, e.η t ∈ e.trace q) := by
  refine ⟨⋂ m : ℕ, ⋃ t ∈ times a b, ⋃ u : ℚ, {e : PlaneRay | dist (e.η t) (e.η (min u q)) < 1 / (m + 1)},
    MeasurableSet.iInter fun m => MeasurableSet.biUnion (countable_times a b) fun t _ => MeasurableSet.iUnion fun u =>
      measurableSet_lt ((measurable_rayη t).dist (measurable_rayη _)) measurable_const, fun e hc h0 => ?_⟩
  have h1 := hits_iff (N21_3.isClosed_trace e q h0 hc.continuousOn) ⟨0, mem_insert _ _⟩ hc a b
  refine Iff.trans ?_ h1.symm
  simp only [mem_iInter, mem_iUnion, exists_prop, infDist_trace hc h0]
  exact Iff.rfl

variable {U V : Window} {p : Seed}

theorem retS_ne {e : PlaneRay} (h : Adm p V e) (q q' : ℚ) : (retS V q q' e).Nonempty := by
  refine ⟨max q' (e.exitTime V), le_max_left _ _, Or.inr fun h1 => h.leaves.1 ?_⟩
  have h2 := (h.eq_min (max q' (e.exitTime V))).2.2
  rw [min_eq_left (le_max_right _ _)] at h2
  rw [← h2]; exact h1

theorem retS_iff {e : PlaneRay} (h : Adm p V e) (q q' : ℚ) (s : ℝ) : sInf (retS V q q' e) ≤ s ↔
    (∃ t ∈ Icc (q' : ℝ) s, e.η t ∈ e.trace q) ∨ e ∈ hits (points V)ᶜ q' s := by
  have hcl : IsClosed (retS V q q' e) := isClosed_Ici.inter
    (((N21_3.isClosed_trace e q h.tendsto h.continuous_η.continuousOn).preimage h.continuous_η).union
      (V.isOpen.isClosed_compl.preimage h.continuous_η))
  have hbd : BddBelow (retS V q q' e) := ⟨q', fun t ht => ht.1⟩
  constructor
  · intro h1
    have h2 := hcl.csInf_mem (retS_ne h q q') hbd
    exact h2.2.imp (fun h3 => ⟨_, ⟨h2.1, h1⟩, h3⟩) fun h3 => ⟨_, ⟨h2.1, h1⟩, h3⟩
  · rintro (⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩)
    · exact (csInf_le hbd ⟨ht.1, Or.inl ht'⟩).trans ht.2
    · exact (csInf_le hbd ⟨ht.1, Or.inr ht'⟩).trans ht.2

/-- The meeting with the past is read from the history. -/
theorem self_absolute (e : PlaneRay) (q : ℝ) {s t : ℝ} (ht : t ≤ s) :
    (e.absolute s).η t ∈ (e.absolute s).trace q ↔ e.η t ∈ e.trace q := by
  have h1 : (e.absolute s).η t = e.η t := congrArg e.η (min_eq_right ht)
  rw [h1]
  constructor
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨min s u, mem_Iic.2 ((min_le_right _ _).trans (mem_Iic.1 hu)), h⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl h
    · rcases le_total u s with h2 | h2
      · exact Or.inr ⟨u, hu, (congrArg e.η (min_eq_right h2)).trans h⟩
      · exact Or.inr ⟨t, ht.trans (h2.trans hu), h1⟩

/-- **The first return is a stop.** -/
theorem ret_stop {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ x ∂J, Adm p V x.1) (q q' : ℚ) : exitStop V J (ret V q q') := by
  have hg := N24_3Fin.ae_good hJ
  have key : ∀ s : ℝ, ∃ C : Set PlaneRay, MeasurableSet C ∧
      ∀ᵐ e ∂J.map Prod.fst, e ∈ Good ∧ (ret V q q' e ≤ s ↔ e.absolute s ∈ C) := fun s => by
    obtain ⟨M, hM, hMe⟩ := meas_self q q' s
    refine ⟨N24_3Fin.leftSet V ∪ ((Good ∩ M) ∪ (Good ∩ hits (points V)ᶜ q' s)), (N24_3Fin.leftSet_meas V).union
      ((measurableSet_good.inter hM).union (measurableSet_good_hits V.isOpen.isClosed_compl _ _)), ae_map_fst hg
        (p := fun e => e ∈ Good ∧ (ret V q q' e ≤ s ↔ e.absolute s ∈
          N24_3Fin.leftSet V ∪ ((Good ∩ M) ∪ (Good ∩ hits (points V)ᶜ q' s)))) ?_⟩
    filter_upwards [hJ] with x hx
    have hga := good_absolute hx.good s
    have h0 : Tendsto (x.1.absolute s).η atBot (𝓝 0) := by
      refine hx.tendsto.congr' ?_
      filter_upwards [eventually_le_atBot s] with u hu
      exact (congrArg x.1.η (min_eq_right hu)).symm
    refine ⟨hx.good, ?_⟩
    show min (sInf (retS V q q' x.1)) (x.1.exitTime V) ≤ s ↔ _
    rw [min_le_iff, or_comm]
    refine or_congr ?_ ?_
    · rw [N24_3Fin.left_known hx.leaves s]
      exact ⟨fun h => ⟨hga, h⟩, fun h => h.2⟩
    · rw [retS_iff hx]
      refine or_congr ?_ ?_
      · refine Iff.trans ?_ (and_iff_right hga).symm
        rw [hMe _ hga.2.1 h0]
        exact exists_congr fun t => and_congr_right fun ht => (self_absolute x.1 q ht.2).symm
      · refine Iff.trans ?_ (and_iff_right hga).symm
        refine exists_congr fun t => and_congr_right fun ht => ?_
        have h1 : (x.1.absolute s).η t = x.1.η t := congrArg x.1.η (min_eq_right ht.2)
        rw [h1]
  refine ⟨⟨NullMeasurable.aemeasurable ?_, fun s => known_iff.2 ?_⟩, Eventually.of_forall fun x => min_le_right _ _⟩
  · refine @measurable_of_Iic ℝ (NullMeasurableSpace PlaneRay (J.map Prod.fst)) _ _ _ _ _ _ _ _ fun s => ?_
    obtain ⟨C, hC, h⟩ := key s
    refine NullMeasurableSet.congr ((measurable_onGood (f := fun e => e.absolute s) (measurable_absolute s) hC).nullMeasurableSet) ?_
    filter_upwards [h] with e he
    refine propext ?_
    show onGood (fun e => e.absolute s) e ∈ C ↔ ret V q q' e ≤ s
    rw [onGood_eq he.1]; exact he.2.symm
  · obtain ⟨C, hC, h⟩ := key s
    exact ⟨C, hC, h.mono fun e he => he.2⟩

end IGBlueprint.Lib.N28_2P3
