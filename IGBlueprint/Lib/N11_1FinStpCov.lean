import IGBlueprint.Lib.N11_1FinStpBase
import IGBlueprint.Lib.N4_6Transfer

/-! # Node 11.1, `Step`: covering is a measurable event

`coverMeas`: the times in `Covers` are reduced to the dense sequence `tq`. The launch of the second curve is
read through a Borel map `G` which is continuous on the image of the common domain (`exists_change`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N4_6 (tq)

/-- The dense times below `S`. -/
def tc (S : ℝ≥0) (n : ℕ) : ℝ≥0 := min (tq n) S

theorem tc_le (S : ℝ≥0) (n : ℕ) : tc S n ≤ S := min_le_right _ _

/-- A closed condition on `[0, S]` is a condition at the dense times. -/
theorem forall_tc {S : ℝ≥0} {A : Set ℝ≥0} (hA : ∀ u ≤ S, u ∈ closure (A ∩ Iic S) → u ∈ A) :
    (∀ u ≤ S, u ∈ A) ↔ ∀ n, tc S n ∈ A := by
  refine ⟨fun h n => h _ (tc_le S n), fun h u hu => hA u hu ?_⟩
  have h1 : u ∈ closure (range tq) := TopologicalSpace.denseRange_denseSeq ℝ≥0 u
  have h2 := map_mem_closure (f := fun v : ℝ≥0 => min v S) (continuous_id.min continuous_const) h1
    (t := A ∩ Iic S) (by
      rintro _ ⟨n, rfl⟩
      exact ⟨h n, tc_le S n⟩)
  rwa [min_eq_left hu] at h2

theorem exists_tq {x y : ℝ≥0∞} (h : x < y) : ∃ i, x < (tq i : ℝ≥0∞) ∧ (tq i : ℝ≥0∞) < y := by
  obtain ⟨p, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  obtain ⟨q, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  obtain ⟨_, ⟨i, rfl⟩, h5, h6⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (ENNReal.coe_lt_coe.1 h3)
  exact ⟨i, h1.trans (ENNReal.coe_lt_coe.2 h5), (ENNReal.coe_lt_coe.2 h6).trans h4⟩

/-- The distance to a trace, at the dense times. -/
theorem infEDist_tc {f : ℝ≥0 → ℂ} (hf : Continuous f) (r : ℝ≥0) (z : ℂ) :
    infEDist z (f '' Icc 0 r) = ⨅ n, edist z (f (tc r n)) := by
  refine le_antisymm (le_iInf fun n => infEDist_le_edist_of_mem ⟨_, ⟨zero_le, tc_le r n⟩, rfl⟩) ?_
  refine le_infEDist.2 ?_
  rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
  have hc : IsClosed {u : ℝ≥0 | ⨅ n, edist z (f (tc r n)) ≤ edist z (f u)} :=
    isClosed_le continuous_const (continuous_const.edist hf)
  exact (forall_tc fun v _ hv => hc.closure_subset (closure_mono inter_subset_left hv)).2
    (fun n => iInf_le (fun n => edist z (f (tc r n))) n) u hu

/-- A curve stays in an open set up to `S`. -/
theorem stays_iff {f : ℝ≥0 → ℂ} (hf : Continuous f) {O : Set ℂ} (hO : IsOpen O) (S : ℝ≥0) :
    (∀ u ≤ S, f u ∈ O) ↔ 0 < ⨅ n, infEDist (f (tc S n)) Oᶜ := by
  have hg : Continuous fun u => infEDist (f u) Oᶜ := continuous_infEDist.comp hf
  have hz : ∀ z, 0 < infEDist z Oᶜ → z ∈ O := fun z h => by
    by_contra hn
    exact h.ne' (infEDist_zero_of_mem hn)
  constructor
  · intro h
    obtain ⟨u, hu, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_isMinOn ⟨0, le_rfl, zero_le⟩
      hg.continuousOn
    refine lt_of_lt_of_le ?_ (le_iInf fun n => hm ⟨zero_le, tc_le S n⟩)
    refine infEDist_pos_iff_notMem_closure.2 ?_
    rw [hO.isClosed_compl.closure_eq]
    exact fun hn => hn (h u hu.2)
  · intro h u hu
    have hc : IsClosed {u : ℝ≥0 | ⨅ n, infEDist (f (tc S n)) Oᶜ ≤ infEDist (f u) Oᶜ} :=
      isClosed_le continuous_const hg
    exact hz _ (h.trans_le ((forall_tc fun v _ hv => hc.closure_subset (closure_mono inter_subset_left hv)).2
      (fun n => iInf_le (fun n => infEDist (f (tc S n)) Oᶜ) n) u hu))

variable {k : ℝ} {s : Twin}

/-- The change of coordinates between the two launches as a Borel map of the plane. -/
theorem exists_change (h : s.Ok k) (t : Bool) {O : Set ℂ} (hO : IsOpen O)
    (hO' : ∀ z : ℂ, 0 ≤ z.im → (z ∈ O ↔ z ∈ s.E t '' s.dom)) :
    ∃ G : ℂ → ℂ, Measurable G ∧ ContinuousOn G (O ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ s.dom, G (s.E t z) = s.E (!t) z := by
  classical
  set A : Set ℂ := O ∩ {z | 0 ≤ z.im} with hA
  have hAm : MeasurableSet A :=
    hO.measurableSet.inter (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hAe : ∀ z ∈ A, z ∈ s.E t '' s.dom := fun z hz => (hO' z hz.2).1 hz.1
  choose! i hid hie using hAe
  have hi : ∀ z ∈ s.dom, i (s.E t z) = z := fun z hz => by
    have h1 : s.E t z ∈ A := ⟨(hO' _ (E_im_nonneg h hz)).2 ⟨z, hz, rfl⟩, E_im_nonneg h hz⟩
    exact injE h (hid _ h1) hz (hie _ h1)
  -- the inverse is continuous
  have hic : ContinuousOn i A := by
    intro y hy
    obtain ⟨K, hK, hKd, U, hU, hUK⟩ := local_cover (t := t) h (hid y hy)
    rw [hie y hy] at hU
    have hm : MapsTo i (A ∩ U) K := fun z hz => by
      obtain ⟨u, hu, hue⟩ := hUK ⟨hz.2, hz.1.2⟩
      rw [← hue, hi u (hKd hu)]
      exact hu
    have h2 : ContinuousOn i (A ∩ U) :=
      cont_lift hK ((contE (t := t) h).mono hKd) ((injE h).mono hKd) hm
        (continuousOn_id.congr fun z hz => hie z hz.1)
    exact (h2 y ⟨hy, mem_of_mem_nhds hU⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU))
  have hGc : ContinuousOn (fun z => s.E (!t) (i z)) A := (contE (t := !t) h).comp hic fun z hz => hid z hz
  refine ⟨A.piecewise (fun z => s.E (!t) (i z)) 0, ?_, hGc.congr fun z hz => piecewise_eq_of_mem _ _ _ hz, ?_⟩
  · exact hGc.measurable_piecewise continuousOn_const hAm
  · intro z hz
    have h1 : s.E t z ∈ A := ⟨(hO' _ (E_im_nonneg h hz)).2 ⟨z, hz, rfl⟩, E_im_nonneg h hz⟩
    rw [piecewise_eq_of_mem _ _ _ h1, hi z hz]

/-- The covering event at the dense times. -/
def coverSet (O : Set ℂ) (G : ℂ → ℂ) : Set (Stage × Stage) :=
  {p | ∀ i, (tq i : ℝ≥0∞) < p.1.life → 0 < ⨅ n, infEDist (p.1.η (tc (tq i) n)) Oᶜ →
    ∃ j, (tq j : ℝ≥0∞) < p.2.life ∧ ∀ n, ⨅ m, edist (G (p.1.η (tc (tq i) n))) (p.2.η (tc (tq j) m)) = 0}

theorem coverSet_meas (O : Set ℂ) {G : ℂ → ℂ} (hG : Measurable G) : MeasurableSet (coverSet O G) := by
  obtain ⟨-, -, hl, -, he, -⟩ := N4_6.measurable_stage_parts
  have e1 : ∀ u, Measurable fun p : Stage × Stage => p.1.η u := fun u =>
    ((measurable_pi_apply u).comp he).comp measurable_fst
  have e2 : ∀ u, Measurable fun p : Stage × Stage => p.2.η u := fun u =>
    ((measurable_pi_apply u).comp he).comp measurable_snd
  have l1 : Measurable fun p : Stage × Stage => p.1.life := hl.comp measurable_fst
  have l2 : Measurable fun p : Stage × Stage => p.2.life := hl.comp measurable_snd
  have h1 : ∀ i, MeasurableSet {p : Stage × Stage | (tq i : ℝ≥0∞) < p.1.life} := fun i =>
    measurableSet_lt measurable_const l1
  have h2 : ∀ i, MeasurableSet {p : Stage × Stage | (tq i : ℝ≥0∞) < p.2.life} := fun i =>
    measurableSet_lt measurable_const l2
  have h3 : ∀ i, MeasurableSet {p : Stage × Stage | 0 < ⨅ n, infEDist (p.1.η (tc (tq i) n)) Oᶜ} := fun i =>
    measurableSet_lt measurable_const (Measurable.iInf fun n => measurable_infEDist.comp (e1 _))
  have h4 : ∀ i j n, MeasurableSet {p : Stage × Stage |
      ⨅ m, edist (G (p.1.η (tc (tq i) n))) (p.2.η (tc (tq j) m)) = 0} := fun i j n =>
    (Measurable.iInf fun m => (hG.comp (e1 _)).edist (e2 _)) (measurableSet_singleton 0)
  exact measurableSet_setOfPred.2 (Measurable.forall fun i => (measurableSet_setOfPred.1 (h1 i)).imp
    ((measurableSet_setOfPred.1 (h3 i)).imp (Measurable.exists fun j => (measurableSet_setOfPred.1 (h2 j)).and
      (Measurable.forall fun n => measurableSet_setOfPred.1 (h4 i j n)))))

/-- **(E)** Covering is a measurable event of the two stages. -/
theorem coverMeas : CoverMeas := by
  intro k s h t
  obtain ⟨O, hO, hO'⟩ := exists_open h t
  obtain ⟨G, hG, hGc, hGe⟩ := exists_change h t hO hO'
  refine ⟨coverSet O G, coverSet_meas O hG, fun a b ha hb him => ?_⟩
  have hin : ∀ S : ℝ≥0, a.track S ⊆ s.E t '' s.dom ↔ ∀ u ≤ S, a.η u ∈ O := fun S => by
    refine ⟨fun hh u hu => (hO' _ (him u)).2 (hh ⟨u, ⟨zero_le, hu⟩, rfl⟩), ?_⟩
    rintro hh _ ⟨u, ⟨-, hu⟩, rfl⟩
    exact (hO' _ (him u)).1 (hh u hu)
  -- covering up to `S` by the trace up to `r`
  have hcov : ∀ S r : ℝ≥0, (∀ u ≤ S, a.η u ∈ O) →
      ((∀ u ≤ S, ∃ z ∈ s.dom, s.E t z = a.η u ∧ s.E (!t) z ∈ b.track r) ↔
        ∀ n, ⨅ m, edist (G (a.η (tc S n))) (b.η (tc r m)) = 0) := by
    intro S r hS
    have hcl : IsClosed (b.track r) := (isCompact_Icc.image hb).isClosed
    have h1 : (∀ u ≤ S, ∃ z ∈ s.dom, s.E t z = a.η u ∧ s.E (!t) z ∈ b.track r) ↔
        ∀ u ≤ S, u ∈ {u | G (a.η u) ∈ b.track r} := by
      refine forall₂_congr fun u hu => ⟨?_, fun hh => ?_⟩
      · rintro ⟨z, hz, h2, h3⟩
        change G (a.η u) ∈ b.track r
        rwa [← h2, hGe z hz]
      · obtain ⟨z, hz, h2⟩ := (hO' _ (him u)).1 (hS u hu)
        refine ⟨z, hz, h2, ?_⟩
        rw [← hGe z hz, h2]
        exact hh
    rw [h1, forall_tc]
    · refine forall_congr' fun n => ?_
      rw [← infEDist_tc hb]
      exact mem_iff_infEDist_zero_of_closed hcl
    · intro u hu hcu
      have h2 : ContinuousOn (fun u => G (a.η u)) (Iic S) :=
        hGc.comp ha.continuousOn fun v hv => ⟨hS v hv, him v⟩
      have h3 : ContinuousWithinAt (fun u => G (a.η u)) ({u | G (a.η u) ∈ b.track r} ∩ Iic S) u :=
        (h2 u hu).mono inter_subset_right
      have h4 := h3.mem_closure hcu (t := b.track r) fun v hv => hv.1
      rwa [hcl.closure_eq] at h4
  constructor
  · intro hD S hS ht
    have hS1 := (hin S).1 ht
    -- a later dense time
    have h1 : a.η ⁻¹' O ∈ 𝓝 S := (hO.preimage ha).mem_nhds (hS1 S le_rfl)
    obtain ⟨c, hc, hc'⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨S + 1, lt_add_one S⟩
    obtain ⟨i, h2, h3⟩ := exists_tq (lt_min hS (ENNReal.coe_lt_coe.2 hc))
    have h2' : S < tq i := ENNReal.coe_lt_coe.1 h2
    have h3' : tq i < c := ENNReal.coe_lt_coe.1 (h3.trans_le (min_le_right _ _))
    have h4 : ∀ u ≤ tq i, a.η u ∈ O := fun u hu => by
      rcases le_total u S with h5 | h5
      · exact hS1 u h5
      · exact hc' ⟨h5, hu.trans_lt h3'⟩
    obtain ⟨j, h5, h6⟩ := hD i (h3.trans_le (min_le_left _ _)) ((stays_iff ha hO _).1 h4)
    exact ⟨tq j, h5, fun u hu => (hcov _ _ h4).2 h6 u (hu.trans h2'.le)⟩
  · intro hC i hi hi'
    have h4 := (stays_iff ha hO _).2 hi'
    obtain ⟨r, hr, h5⟩ := hC (tq i) hi ((hin _).2 h4)
    obtain ⟨j, h6, h7⟩ := exists_tq hr
    refine ⟨j, h7, (hcov _ _ h4).1 fun u hu => ?_⟩
    obtain ⟨z, hz, h8, h9⟩ := h5 u hu
    exact ⟨z, hz, h8, image_mono (Icc_subset_Icc_right (ENNReal.coe_lt_coe.1 h6).le) h9⟩

end IGBlueprint.Lib.N11_1FinStpDefs
