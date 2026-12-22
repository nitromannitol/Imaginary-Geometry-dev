import IGBlueprint.Lib.N27_4_HullDense

/-! Separation of the two active slits is an observable event (Node 27.4, card 145). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurableSet_activePair {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Stage}
    (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ x, InnerStage (a x)) (hB : ∀ x, InnerStage (b x)) (u v : ℚ) :
    MeasurableSet {x | ActiveCapSep (a x) (b x) u v} := by
  have ca : ∀ x, Continuous (a x).η := fun x => N2_5.continuous_eta_of_generated (hA x).1
  have cb : ∀ x, Continuous (b x).η := fun x => N2_5.continuous_eta_of_generated (hB x).1
  have ma : ∀ r, Measurable fun x => (a x).η r := fun r =>
    (PathMeasurable.measurable_eta_at r).comp ha
  have mb : ∀ r, Measurable fun x => (b x).η r := fun r =>
    (PathMeasurable.measurable_eta_at r).comp hb
  obtain ⟨d1, d2, d3, d4⟩ := jointSet_data ha hb hA hB (u : ℝ).toNNReal (v : ℝ).toNNReal
  have hhit : ∀ (η : Ω → ℝ≥0 → ℂ) (z : Ω → ℂ) (r : ℝ≥0), (∀ x, Continuous (η x)) →
      (∀ q, Measurable fun x => η x q) → Measurable z →
      MeasurableSet {x | z x ∉ η x '' Icc 0 r} := by
    intro η z r hc hm hz
    have h1 := (measurableSet_path_hits (η := fun x q => η x q - z x) (T := fun _ => r)
      (fun x => (hc x).sub continuous_const) (fun q => (hm q).sub hz) measurable_const
      (isCompact_singleton (x := (0 : ℂ)))).compl
    have e : {x | z x ∉ η x '' Icc 0 r} =
        {x | ((fun q => η x q - z x) '' Icc 0 r ∩ {0}).Nonempty}ᶜ := by
      ext x
      change (¬ z x ∈ η x '' Icc 0 r) ↔ ¬ ((fun q => η x q - z x) '' Icc 0 r ∩ {0}).Nonempty
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨q, hq, h⟩
        exact ⟨0, ⟨q, hq, sub_eq_zero.2 h⟩, rfl⟩
      · rintro ⟨w, ⟨q, hq, h⟩, h0⟩
        exact ⟨q, hq, sub_eq_zero.1 (h.trans h0)⟩
    rw [e]
    exact h1
  have hcl : ∀ z : Ω → ℂ, Measurable z → MeasurableSet {x | z x ∈
      closure (InteractingSLE.activeDomain (a x).η (u : ℝ).toNNReal (b x).η (v : ℝ).toNNReal)} := by
    intro z hz
    have e : {x | z x ∈ closure
        (InteractingSLE.activeDomain (a x).η (u : ℝ).toNNReal (b x).η (v : ℝ).toNNReal)} =
        {x | ∀ m : ℕ, ∃ i : ℕ, ‖denseHPt i - z x‖ < 1 / ((m : ℝ) + 1) ∧
          hullMap (jointSet (a x) (b x) (u : ℝ).toNNReal (v : ℝ).toNNReal) (denseHPt i) ≠ 0} := by
      ext x
      have h1 : InteractingSLE.activeDomain (a x).η (u : ℝ).toNNReal (b x).η (v : ℝ).toNNReal =
          H \ fillH (jointSet (a x) (b x) (u : ℝ).toNNReal (v : ℝ).toNNReal) :=
        InteractingSLE.Supp7.activeDomain_eq_H_diff_fillH (d2 x).isClosed
      change z x ∈ closure
        (InteractingSLE.activeDomain (a x).η (u : ℝ).toNNReal (b x).η (v : ℝ).toNNReal) ↔ _
      rw [h1]
      exact hull_dense (d4 x) (z x)
    rw [e]
    refine mset_forall fun m => mset_exists fun i => mset_and ?_ ?_
    · exact measurableSet_lt (measurable_const.sub hz).norm measurable_const
    · exact measurable_hullMap d1 d2 d3 (denseHPt i) (measurableSet_singleton 0).compl
  have hza := ma (u : ℝ).toNNReal
  have hzb := mb (v : ℝ).toNNReal
  have p1 : MeasurableSet {x : Ω | (a x).η (u : ℝ).toNNReal ∈ H} :=
    hza N1_1.isOpen_H.measurableSet
  have p2 : MeasurableSet {x : Ω | (b x).η (v : ℝ).toNNReal ∈ H} :=
    hzb N1_1.isOpen_H.measurableSet
  exact mset_and (MeasurableSet.const (0 < (u : ℝ))) (mset_and (MeasurableSet.const (0 < (v : ℝ)))
    (mset_and p1 (mset_and p2 (mset_and (hhit _ _ _ cb mb hza) (mset_and (hhit _ _ _ ca ma hzb)
      (mset_and (hcl _ hza) (hcl _ hzb)))))))

end IGBlueprint.Lib.N27_4
