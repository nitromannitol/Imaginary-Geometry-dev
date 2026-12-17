import IGBlueprint.Lib.N15_1Grow
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 15.1 (A): strict growth of the chord, almost surely

* `GrowsQ`: a countable form of `GrowsOff` (rational times and a quantitative separation), equal to
  `GrowsOff` for a closed nonempty `E` (`growsQ_of_growsOff`, `growsOff_of_growsQ`), hence a
  measurable event of curves.
* `ae_chordal_of_runs`: a measurable curve event that holds for the path on every run holds
  almost surely for the chordal law.
* `ae_growsOff`: `GrowsOff realClosure` almost surely for the chordal law of a ready word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- A countable form of strict growth. -/
def GrowsQ (E : Set Sph) (c : Curve) : Prop :=
  ∀ q₁ q₂ : ℚ, 0 ≤ (q₁ : ℝ) → (q₁ : ℝ) < q₂ → (q₂ : ℝ) < 1 →
    ∃ s : ℚ, (q₁ : ℝ) ≤ s ∧ (s : ℝ) ≤ q₂ ∧ ∃ n : ℕ,
      (∀ t : ℚ, 0 ≤ (t : ℝ) → (t : ℝ) ≤ q₁ → 1 / ((n : ℝ) + 1) ≤ dist (c.run s) (c.run t)) ∧
      1 / ((n : ℝ) + 1) ≤ Metric.infDist (c.run s) E

theorem measurableSet_growsQ (E : Set Sph) : MeasurableSet {c : Curve | GrowsQ E c} := by
  have hd : ∀ (n : ℕ) (s t : ℝ), Measurable fun c : Curve =>
      1 / ((n : ℝ) + 1) ≤ dist (c.run s) (c.run t) := fun n s t =>
    measurableSet_setOf.1 (measurableSet_le measurable_const
      ((N1_1.measurable_run s).dist (N1_1.measurable_run t)))
  have hi : ∀ (n : ℕ) (s : ℝ), Measurable fun c : Curve =>
      1 / ((n : ℝ) + 1) ≤ Metric.infDist (c.run s) E := fun n s =>
    measurableSet_setOf.1 (measurableSet_le measurable_const
      ((Metric.continuous_infDist_pt E).measurable.comp (N1_1.measurable_run s)))
  refine measurableSet_setOf.2 ?_
  unfold GrowsQ
  refine Measurable.forall fun q₁ : ℚ => Measurable.forall fun q₂ : ℚ => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
  refine Measurable.exists fun s : ℚ => measurable_const.and (measurable_const.and
    (Measurable.exists fun n : ℕ => (Measurable.forall fun t : ℚ => measurable_const.imp
      (measurable_const.imp (hd n (s : ℝ) (t : ℝ)))).and (hi n (s : ℝ))))

theorem growsQ_of_growsOff {E : Set Sph} (hE : IsClosed E) (hne : E.Nonempty) {c : Curve}
    (h : GrowsOff E c) : GrowsQ E c := by
  intro q₁ q₂ h0 h12 h2
  have hcI := N1_2.continuousOn_run c
  have hC0 : IsClosed (c.run '' Icc 0 (q₁ : ℝ) ∪ E) :=
    ((isCompact_Icc.image_of_continuousOn
      (hcI.mono (Icc_subset_Icc le_rfl (h12.le.trans h2.le)))).isClosed).union hE
  have hO : IsOpen (Ioo (q₁ : ℝ) q₂ ∩ c.run ⁻¹' (c.run '' Icc 0 (q₁ : ℝ) ∪ E)ᶜ) :=
    (hcI.mono (fun x hx => ⟨h0.trans hx.1.le, (hx.2.trans h2).le⟩)).isOpen_inter_preimage
      isOpen_Ioo hC0.isOpen_compl
  have hOne : (Ioo (q₁ : ℝ) q₂ ∩ c.run ⁻¹' (c.run '' Icc 0 (q₁ : ℝ) ∪ E)ᶜ).Nonempty := by
    by_contra hemp
    have hm : ∀ t ∈ Ioo (q₁ : ℝ) q₂, c.run t ∈ c.run '' Icc 0 (q₁ : ℝ) ∪ E := fun t ht => by
      by_contra hn
      exact hemp ⟨t, ht, hn⟩
    apply h q₁ (((q₁ : ℝ) + q₂) / 2) h0 (by linarith) (by linarith)
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with hlt | heq
    · exact hm t ⟨hlt, by linarith [ht.2]⟩
    · exact Or.inl ⟨q₁, ⟨h0, le_rfl⟩, by rw [heq]⟩
  obtain ⟨s, hs⟩ := Rat.denseRange_cast.exists_mem_open hO hOne
  have hCne : (c.run '' Icc 0 (q₁ : ℝ) ∪ E).Nonempty := hne.mono subset_union_right
  have hpos : 0 < Metric.infDist (c.run s) (c.run '' Icc 0 (q₁ : ℝ) ∪ E) :=
    (hC0.notMem_iff_infDist_pos hCne).1 hs.2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨s, hs.1.1.le, hs.1.2.le, n, fun t ht0 ht1 => ?_, ?_⟩
  · exact hn.le.trans (Metric.infDist_le_dist_of_mem (Or.inl ⟨t, ⟨ht0, ht1⟩, rfl⟩))
  · exact hn.le.trans (Metric.infDist_le_infDist_of_subset subset_union_right hne)

theorem growsOff_of_growsQ {E : Set Sph} {c : Curve} (h : GrowsQ E c) : GrowsOff E c := by
  intro a b ha hab hb hsub
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn hab
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn hq₁b
  obtain ⟨s, hs1, hs2, n, hd, hi⟩ := h q₁ q₂ (ha.trans hq₁a.le) hq₂a (hq₂b.trans hb)
  have hmem := hsub ⟨(s : ℝ), ⟨hq₁a.le.trans hs1, hs2.trans hq₂b.le⟩, rfl⟩
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rcases hmem with ⟨t', ht', hte⟩ | hE
  · have ht'I : t' ∈ I := ⟨ht'.1, by linarith [ht'.2]⟩
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.continuousWithinAt_iff.1 (N1_2.continuousOn_run c t' ht'I) _ hn
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn
      (show t' < min (q₁ : ℝ) (t' + δ) from lt_min (ht'.2.trans_lt hq₁a) (by linarith))
    have htq : (t : ℝ) < q₁ := ht2.trans_le (min_le_left _ _)
    have htδ : (t : ℝ) < t' + δ := ht2.trans_le (min_le_right _ _)
    have htI : (t : ℝ) ∈ I := ⟨ht'.1.trans ht1.le, by linarith⟩
    have hdist := hδ' htI (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    have hge := hd t (ht'.1.trans ht1.le) htq.le
    rw [← hte, dist_comm] at hge
    linarith
  · rw [Metric.infDist_zero_of_mem hE] at hi
    linarith

/-- A measurable curve event that holds for the path on every run holds for the chordal law. -/
theorem ae_chordal_of_runs {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {P : Curve → Prop}
    (hP : MeasurableSet {c | P c})
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      ∀ᵐ ω ∂e.law, P (X ω).path) :
    ∀ᵐ c ∂chordal K w, P c := by
  obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have e1 : stageLaw K w = e.law.map X := hmap.symm
  have hpath : AEMeasurable Stage.path (e.law.map X) := by
    rw [← e1]; exact PathMeasurable.aemeasurable_path hK hw
  show ∀ᵐ c ∂(stageLaw K w).map Stage.path, P c
  rw [e1, AEMeasurable.map_map_of_aemeasurable hpath hX,
    ae_map_iff (hpath.comp_aemeasurable hX) hP]
  exact h e X hR

/-- **Strict growth of the chord, almost surely.** -/
theorem ae_growsOff (K : ℝ) (hK : 0 < K) (w : Word) (hw : w.ready) :
    ∀ᵐ c ∂chordal K w, GrowsOff realClosure c := by
  have hne : realClosure.Nonempty := ⟨realPt 0, subset_closure ⟨0, rfl⟩⟩
  have hmeas : MeasurableSet {c : Curve | GrowsOff realClosure c} := by
    have he : {c : Curve | GrowsOff realClosure c} = {c | GrowsQ realClosure c} := by
      ext c
      exact ⟨growsQ_of_growsOff isClosed_closure hne, growsOff_of_growsQ⟩
    rw [he]
    exact measurableSet_growsQ _
  exact ae_chordal_of_runs hK hw.1 hmeas fun e X hR => runs_growsOff hw e X hR

end IGBlueprint.Lib.N15_1
