import IGBlueprint.Lib.N33_2_StoppedEvent
import IGBlueprint.Lib.N33_2_CompactWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 01: the stopped past reads the survivor at the stop. -/

namespace IGBlueprint.Lib.N33_2

theorem known_iUnion {Ω ι : Type} [Countable ι] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {A : ι → Set Ω} (h : ∀ i, Known P m (A i)) :
    Known P m (⋃ i, A i) := by
  choose B hB hae using h
  refine ⟨⋃ i, B i, MeasurableSet.iUnion hB, (ae_all_iff.2 hae).mono fun x hx => ?_⟩
  simp only [mem_iUnion]
  exact exists_congr hx

theorem known_inter {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {A B : Set Ω} (hA : Known P m A) (hB : Known P m B) :
    Known P m (A ∩ B) := by
  obtain ⟨A', hA', hAe⟩ := hA
  obtain ⟨B', hB', hBe⟩ := hB
  refine ⟨A' ∩ B', hA'.inter hB', ?_⟩
  filter_upwards [hAe, hBe] with x h1 h2
  exact and_congr h1 h2

theorem known_ae {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {A E : Set Ω} (hE : Known P m E) (h : ∀ᵐ x ∂P, x ∈ A ↔ x ∈ E) :
    Known P m A := by
  obtain ⟨B, hB, hEB⟩ := hE
  exact ⟨B, hB, (h.and hEB).mono fun x hx => hx.1.trans hx.2⟩

theorem Survivor {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    Recorded P hs.measurableSpace (e.atTime S) := by
  obtain ⟨-, -, hrec, -, hkeep, f, hfm, hfa⟩ := he.1
  let ρ : ℚ → ℝ≥0 := fun q => Real.toNNReal (q:ℝ)
  choose g hgm hg using fun q : ℚ => hkeep (ρ q)
  have hinc : ∀ K : Set ℂ, IsCompact K →
      Known P hs.measurableSpace {x | K ⊆ points (e.atTime S x)} := by
    intro K hK
    obtain ⟨G, hG⟩ : ∃ G : ℚ → Set Y, G = fun q =>
        {y | K ⊆ points (f (ρ q, y)).2.1 ∧ (ρ q : ℝ≥0∞) < (f (ρ q, y)).2.2.1} := ⟨_, rfl⟩
    have hGm : ∀ q, MeasurableSet (G q) := by
      intro q
      have hfq : Measurable fun y : Y => f (ρ q, y) := hfm.comp measurable_prodMk_left
      rw [hG]
      exact ((CompactWindow K hK).preimage
        (measurable_fst.comp (measurable_snd.comp hfq))).inter
        (measurableSet_lt measurable_const
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hfq))))
    -- the fixed-time survivor event, read from the record at its own time
    have hH : ∀ q, ∀ᵐ x ∂P, e.record (ρ q) x ∈ G q ↔
        (ρ q : ℝ≥0∞) < e.T x ∧ K ⊆ points (e.survivor (ρ q) x) := by
      intro q
      filter_upwards [hfa] with x h1
      have h2 := h1 (ρ q)
      have hW : (f (ρ q, e.record (ρ q) x)).2.1 = e.survivor (ρ q) x := by rw [h2]
      have hT : (f (ρ q, e.record (ρ q) x)).2.2.1 = Visits.revealed (e.T x) (ρ q) := by rw [h2]
      have hrv : (ρ q : ℝ≥0∞) < Visits.revealed (e.T x) (ρ q) ↔ (ρ q : ℝ≥0∞) < e.T x := by
        unfold Visits.revealed
        split_ifs with h
        · exact Iff.rfl
        · exact ⟨fun _ => not_le.1 h, fun _ => ENNReal.coe_lt_top⟩
      rw [hG]
      simp only [mem_setOf_eq]
      rw [hW, hT, hrv, and_comm]
    have hmk : ∀ q, (e.record (ρ q)) =ᵐ[P] (hrec (ρ q)).mk _ := fun q => (hrec (ρ q)).ae_eq_mk
    obtain ⟨D, hD⟩ : ∃ D : Set Ω, D = ⋃ q : ℚ, {x | S x < (ρ q : ℝ≥0∞)} ∩
        (hrec (ρ q)).mk _ ⁻¹' G q := ⟨_, rfl⟩
    have hSq : ∀ q, MeasurableSet[F (ρ q)] {x | S x < (ρ q : ℝ≥0∞)} :=
      fun q => hs.measurableSet_lt (ρ q)
    have hDm : MeasurableSet D := by
      rw [hD]
      exact MeasurableSet.iUnion fun q => (F.le _ _ (hSq q)).inter
        ((hGm q).preimage (hrec (ρ q)).measurable_mk)
    -- the event is the countable union over rational visit times below any later time
    have hcrit : ∀ᵐ x ∂P, ∀ u : ℝ≥0, S x < (u : ℝ≥0∞) →
        (K ⊆ points (e.atTime S x) ↔ ∃ q : ℚ, ρ q < u ∧ S x < (ρ q : ℝ≥0∞) ∧
          e.record (ρ q) x ∈ G q) := by
      filter_upwards [he.2, hl, ae_all_iff.2 hH] with x hx hlt hHx u hu
      have hSfin : S x ≠ ⊤ := ne_top_of_lt hlt
      have hsS : ((S x).toNNReal : ℝ≥0∞) = S x := ENNReal.coe_toNNReal hSfin
      have hsT : ((S x).toNNReal : ℝ≥0∞) < e.T x := by rwa [hsS]
      constructor
      · intro hKs
        obtain ⟨t, hst, htT, hKt⟩ := (hx.2 _ hsT).2.2.1 K hKs hK
        have hStu : S x < min (t : ℝ≥0∞) (u : ℝ≥0∞) := by
          refine lt_min ?_ hu
          rw [← hsS]; exact ENNReal.coe_lt_coe.2 hst
        obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hStu
        have hqt : ρ q < t := ENNReal.coe_lt_coe.1 (lt_of_lt_of_le h2 (min_le_left _ _))
        have hqu : ρ q < u := ENNReal.coe_lt_coe.1 (lt_of_lt_of_le h2 (min_le_right _ _))
        have hqT : (ρ q : ℝ≥0∞) < e.T x := lt_trans (ENNReal.coe_lt_coe.2 hqt) htT
        exact ⟨q, hqu, h1, (hHx q).2 ⟨hqT, hKt.trans ((hx.2 t htT).2.1 _ hqt.le)⟩⟩
      · rintro ⟨q, -, h1, h2⟩
        obtain ⟨hqT, hKq⟩ := (hHx q).1 h2
        have hle : (S x).toNNReal ≤ ρ q :=
          ENNReal.coe_le_coe.1 (by rw [hsS]; exact h1.le)
        exact hKq.trans ((hx.2 _ hqT).2.1 _ hle)
    have hDE : ∀ᵐ x ∂P, x ∈ D ↔ K ⊆ points (e.atTime S x) := by
      filter_upwards [hcrit, hl, ae_all_iff.2 hmk] with x hx hlt hmkx
      have hfin : S x ≠ ⊤ := ne_top_of_lt hlt
      have hu : S x < (((S x).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin]
        exact ENNReal.lt_add_right hfin (by simp)
      have hall : K ⊆ points (e.atTime S x) ↔ ∃ q : ℚ, S x < (ρ q : ℝ≥0∞) ∧
          e.record (ρ q) x ∈ G q := by
        constructor
        · intro h
          obtain ⟨q, -, h1, h2⟩ := (hx _ hu).1 h
          exact ⟨q, h1, h2⟩
        · rintro ⟨q, h1, h2⟩
          have hu' : S x < ((ρ q + 1 : ℝ≥0) : ℝ≥0∞) :=
            lt_of_lt_of_le h1 (ENNReal.coe_le_coe.2 (by simp))
          exact (hx _ hu').2 ⟨q, by simp, h1, h2⟩
      rw [hall, hD, mem_iUnion]
      refine exists_congr fun q => ?_
      rw [mem_inter_iff, mem_preimage, ← hmkx q]
      exact Iff.rfl
    have hStop : MeasurableSet[hs.measurableSpace] D := by
      refine StoppedEvent U P e he F hf S hs hl D hDm fun t => ?_
      have hSt : MeasurableSet[F t] {x | S x ≤ (t : ℝ≥0∞)} := hs t
      refine (hf t _).2 ⟨hDm.inter (F.le _ _ hSt), fun u htu => ?_⟩
      have h1 : Known P (observed (e.record u)) {x | S x ≤ (t : ℝ≥0∞)} :=
        ((hf t _).1 hSt).2 u htu
      have h2 : Known P (observed (e.record u)) (⋃ q : {q : ℚ // ρ q < u},
          {x | S x < (ρ q.1 : ℝ≥0∞)} ∩ {x | e.record (ρ q.1) x ∈ G q.1}) := by
        refine known_iUnion fun q => known_inter (((hf _ _).1 (hSq q.1)).2 u q.2) ?_
        refine known_ae (E := e.record u ⁻¹' ((fun y => g q.1 (u,y)) ⁻¹' G q.1))
          ⟨_, ⟨_, (hGm q.1).preimage ((hgm q.1).comp measurable_prodMk_left), rfl⟩,
            .of_forall fun _ => Iff.rfl⟩ ?_
        filter_upwards [hg q.1] with x hx
        change e.record (ρ q.1) x ∈ G q.1 ↔ g q.1 (u, e.record u x) ∈ G q.1
        rw [hx u q.2.le]
      refine known_ae (known_inter h2 h1) ?_
      filter_upwards [hDE, hcrit] with x hD' hx
      refine and_congr_left fun hSx => ?_
      have hu : S x < (u : ℝ≥0∞) := lt_of_le_of_lt hSx (ENNReal.coe_lt_coe.2 htu)
      rw [hD', hx u hu, mem_iUnion]
      constructor
      · rintro ⟨q, hq, h3, h4⟩
        exact ⟨⟨q, hq⟩, h3, h4⟩
      · rintro ⟨⟨q, hq⟩, h3, h4⟩
        exact ⟨q, hq, h3, h4⟩
    exact ⟨D, hStop, hDE.mono fun x hx => hx.symm⟩
  choose B hBm hBae using fun i : N2_3.DiskIdx =>
    hinc (N2_3.dCBall i) (isCompact_closedBall _ _)
  let W : Ω → Window := fun x => N2_3.wdec fun i => decide (x ∈ B i)
  have hW : Measurable[hs.measurableSpace] W := by
    refine N2_3.measurable_wdec.comp ?_
    refine @measurable_pi_lambda Ω N2_3.DiskIdx (fun _ => Bool) hs.measurableSpace _ _ fun i => ?_
    refine @measurable_to_countable' Bool Ω _ _ hs.measurableSpace _ fun b => ?_
    cases b
    · have : (fun x => decide (x ∈ B i)) ⁻¹' {false} = (B i)ᶜ := by ext x; simp
      rw [this]; exact (hBm i).compl
    · have : (fun x => decide (x ∈ B i)) ⁻¹' {true} = B i := by ext x; simp
      rw [this]; exact hBm i
  have hae : e.atTime S =ᵐ[P] W := by
    filter_upwards [ae_all_iff.2 hBae] with x hx
    refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
    change z ∈ points (e.atTime S x) ↔
      z ∈ ⋃ i, ⋃ (_ : decide (x ∈ B i) = true), N2_3.dBall i
    simp only [mem_iUnion, decide_eq_true_eq, exists_prop]
    constructor
    · intro hz
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (e.atTime S x).isOpen z hz
      obtain ⟨i, hzi, hi⟩ := N2_3.exists_dBall (z := z) hε
      exact ⟨i, (hx i).1 (hi.trans hsub), hzi⟩
    · rintro ⟨i, hi, hz⟩
      exact (hx i).2 hi (Metric.ball_subset_closedBall hz)
  refine ⟨⟨W, hW.mono hs.measurableSpace_le le_rfl, hae⟩, fun B' hB' => ?_⟩
  exact ⟨W ⁻¹' B', hW hB', hae.mono fun x hx => by
    change e.atTime S x ∈ B' ↔ W x ∈ B'
    rw [hx]⟩

end IGBlueprint.Lib.N33_2
