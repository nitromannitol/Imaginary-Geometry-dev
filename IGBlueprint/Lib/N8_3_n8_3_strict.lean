import IGBlueprint.Lib.N8_3Steps
import IGBlueprint.Lib.N8_3UniformRestart
import IGBlueprint.Lib.N8_3S58
import IGBlueprint.Lib.N8_3Slices
import IGBlueprint.Lib.N8_3FarEnd
import IGBlueprint.Lib.N8_3Exact
import IGBlueprint.Lib.N8_3Glue
import IGBlueprint.Lib.N8_3FarAgree
import IGBlueprint.Lib.N8_3FarReady

/-!
# Node 8.3

The coupling of the walks of `w` and of `(v n).lastLeft (L n)` is glued over the walk of `v n`:
8.1 (made exact on completion), then a comparison of the walk of `v n` with the walk with the far
mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3.Root

open IGBlueprint IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_2Up

/-- The old marks of the moving words stay in a bounded set. -/
theorem moving_bounded (w : Word) (v : ℕ → Word) (hm : Moving w v) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, Beyond (v n) A := by
  have hbd : ∀ s i, ∃ M : ℝ, ∀ n, |position (v n) s i| ≤ M := fun s i => by
    obtain ⟨M, hM⟩ := (hm.2.2.2.2 s i).abs.bddAbove_range
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  choose M hM using hbd
  have h0 : ∀ s i, 0 ≤ M s i := fun s i => (abs_nonneg _).trans (hM s i 0)
  set SL := ∑ i ∈ Finset.range w.left.length, M .left i with hSL
  set SR := ∑ i ∈ Finset.range w.right.length, M .right i with hSR
  have hSL0 : 0 ≤ SL := Finset.sum_nonneg fun i _ => h0 _ _
  have hSR0 : 0 ≤ SR := Finset.sum_nonneg fun i _ => h0 _ _
  refine ⟨1 + SL + SR, by linarith, fun n x hx => ?_⟩
  have hlen : ∀ s, ((v n).atSide s).length = (w.atSide s).length := fun s => by
    simpa using congrArg List.length (hm.2.2.1 n s)
  rcases hx with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simp; linarith
  · have hi : i.1 < w.left.length := lt_of_lt_of_eq i.2 (hlen .left)
    have he : position (v n) .left i.1 = (v n).xL i := by
      show (((v n).left).getD i.1 (0, 0)).1 = ((v n).left.get i).1
      rw [List.getD_eq_getElem _ _ i.2, List.get_eq_getElem]
    have h1 := hM .left i.1 n
    rw [he] at h1
    have h2 : M .left i.1 ≤ SL := Finset.single_le_sum (fun j _ => h0 .left j)
      (Finset.mem_range.2 hi)
    linarith
  · have hj : j.1 < w.right.length := lt_of_lt_of_eq j.2 (hlen .right)
    have he : position (v n) .right j.1 = (v n).xR j := by
      show (((v n).right).getD j.1 (0, 0)).1 = ((v n).right.get j).1
      rw [List.getD_eq_getElem _ _ j.2, List.get_eq_getElem]
    have h1 := hM .right j.1 n
    rw [he] at h1
    have h2 : M .right j.1 ≤ SR := Finset.single_le_sum (fun i _ => h0 .right i)
      (Finset.mem_range.2 hj)
    linarith

/-- P4. The walk with the far mark, once at radius `√L`, rarely returns to radius `B`. -/
theorem noReturn (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) (B : ℝ) (hB : Beyond w B) :
    Tendsto (fun n => stageLaw k ((v n).lastLeft (L n)) (returnSet B (Real.sqrt (L n)))) atTop
      (𝓝 0) := by
  set B' := max B 1 with hB'def
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hB' : Beyond w B' := fun x hx => lt_of_lt_of_le (hB x hx) (le_max_left _ _)
  obtain ⟨A, hA0, hA⟩ := moving_bounded w v hm
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨b, lam, hb0, hb1, hl0, hl1, hD⟩ :=
    laterCut k hk w v L hm hd ht hL hb B' hB1 hB' A hA0 hA (ε / 2) hε2
  obtain ⟨C, hC, hS⟩ := s58 B' b lam A hB1 hb0 hb1 hl0 hl1 hA0
  have hE := uniformRestart k hk w v L hm hd ht hL hb B' hB1 hB' b lam A C hb0 hb1 hl0 hl1 hA0 hA
    hC (ε / 2) hε2
  filter_upwards [hD, hE, hL.eventually hS, hL.eventually_gt_atTop 0] with n h1 h2 h3 h4
  have hy : ((v n).lastLeft (L n)).ordered := (farWord_ready w v L hm hb n).1
  have h5 := slices k hk.1 _ hy B' b lam A (L n) (C * Real.sqrt (L n)) h4 (ε / 2) h2
  have h0 : stageLaw k ((v n).lastLeft (L n)) (IGBlueprint.Lib.N4_6Gen.Gen)ᶜ = 0 :=
    ae_iff.1 (IGBlueprint.Lib.N8_2Arc.ae_gen_stageLaw hk.1 hy)
  have hsub : returnSet B (Real.sqrt (L n)) ⊆
      (reachSet (Real.sqrt (L n)) \ ⋃ q : ℚ, testSet B' b lam A (L n) (q : ℝ).toNNReal) ∪
      {a | (∃ q : ℚ, a ∈ testSet B' b lam A (L n) (q : ℝ).toNNReal) ∧
        ∀ q : ℚ, a ∈ testSet B' b lam A (L n) (q : ℝ).toNNReal →
          IGBlueprint.Lib.StrongMarkov.rpathAt ((v n).lastLeft (L n))
              (fun _ => (q : ℝ).toNNReal) a ∈
            nearSet (C * Real.sqrt (L n)) (passR A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)
              (passL A a (q : ℝ).toNNReal - a.W (q : ℝ).toNNReal)} ∪
      (IGBlueprint.Lib.N4_6Gen.Gen)ᶜ := by
    rintro a ⟨t, ht1, ht2, ht3, u, htu, hu⟩
    by_cases hG : a ∈ IGBlueprint.Lib.N4_6Gen.Gen
    swap
    · exact Or.inr hG
    refine Or.inl ?_
    have huB : ‖a.η u‖ ≤ B' := hu.trans (le_max_left _ _)
    by_cases hq : ∃ q : ℚ, a ∈ testSet B' b lam A (L n) (q : ℝ).toNNReal
    · refine Or.inr ⟨hq, fun q hq => ?_⟩
      have hq' := hq
      obtain ⟨-, ⟨s, hsq, hs1, hs2, hs3⟩, -⟩ := hq'
      have hst : s = t := by
        rcases lt_trichotomy s t with h | h | h
        · exact absurd (ht3 s h) (by rw [hs1]; exact lt_irrefl _)
        · exact h
        · exact absurd (hs2 t h) (by rw [ht2]; exact lt_irrefl _)
      have huq : (q : ℝ).toNNReal ≤ u := by
        by_contra hc
        have := hs3 u (hst ▸ htu) (le_of_lt (not_le.1 hc))
        linarith
      exact h3 _ a hG _ u hq huq huB
    · refine Or.inl ⟨⟨t, ht1, ht2, ht3⟩, fun hc => hq ?_⟩
      simpa only [mem_iUnion] using hc
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ (ε / 2 + ε / 2) + 0 := add_le_add ((measure_union_le _ _).trans (add_le_add h1 h5)) h0.le
    _ = ε := by rw [add_zero, ENNReal.add_halves]

theorem n8_3_strict (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n)) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w (fun n => (v n).lastLeft (L n)) J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      ∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2) := by
  obtain ⟨J₁, ε, hJ₁, hε, hP₁⟩ := exact81 k hk w v hw hd
  obtain ⟨J₂, hJ₂, hP₂⟩ := farAgree k hk w v L hw hL hb
  have hfar := farWord_ready w v L hw hb
  have hT := fun n => glueStage k hk.1 w (v n) ((v n).lastLeft (L n)) hw.1.1 (hw.2.1 n).1 (hfar n).1
    (J₁ n) (J₂ n) (hJ₁ n) (hJ₂ n)
  choose T hT12 hT23 using hT
  have m12 : Measurable fun x : Stage × Stage × Stage => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m23 : Measurable fun x : Stage × Stage × Stage => (x.2.1, x.2.2) := measurable_snd
  have m13 : Measurable fun x : Stage × Stage × Stage => (x.1, x.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have m3 : Measurable fun x : Stage × Stage × Stage => x.2.2 := measurable_snd.comp measurable_snd
  set J : ℕ → Measure (Stage × Stage) := fun n => (T n).map fun x => (x.1, x.2.2) with hJdef
  have hfst : ∀ n, (T n).map (fun x => x.1) = stageLaw k w := by
    intro n
    have h : ((T n).map fun x => (x.1, x.2.1)).map Prod.fst = stageLaw k w := by
      rw [hT12 n]; exact (hJ₁ n).1
    rwa [Measure.map_map measurable_fst m12] at h
  have hthd : ∀ n, (T n).map (fun x => x.2.2) = stageLaw k ((v n).lastLeft (L n)) := by
    intro n
    have h : ((T n).map fun x => (x.2.1, x.2.2)).map Prod.snd = stageLaw k ((v n).lastLeft (L n)) := by
      rw [hT23 n]; exact (hJ₂ n).2
    rwa [Measure.map_map measurable_snd m23] at h
  have hJS : JoinedStages k w (fun n => (v n).lastLeft (L n)) J := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [hJdef]; dsimp only
      rw [Measure.map_map measurable_fst m13]; exact hfst n
    · rw [hJdef]; dsimp only
      rw [Measure.map_map measurable_snd m13]; exact hthd n
  have le12 : ∀ n (S : Set (Stage × Stage)), T n ((fun x => (x.1, x.2.1)) ⁻¹' S) ≤ J₁ n S := by
    intro n S
    rw [← hT12 n]; exact Measure.le_map_apply m12.aemeasurable S
  have le23 : ∀ n (S : Set (Stage × Stage)), T n ((fun x => (x.2.1, x.2.2)) ⁻¹' S) ≤ J₂ n S := by
    intro n S
    rw [← hT23 n]; exact Measure.le_map_apply m23.aemeasurable S
  have le1 : ∀ n (S : Set Stage), T n ((fun x => x.1) ⁻¹' S) ≤ stageLaw k w S := by
    intro n S
    rw [← hfst n]; exact Measure.le_map_apply measurable_fst.aemeasurable S
  have le3 : ∀ n (S : Set Stage),
      T n ((fun x => x.2.2) ⁻¹' S) ≤ stageLaw k ((v n).lastLeft (L n)) S := by
    intro n S
    rw [← hthd n]; exact Measure.le_map_apply m3.aemeasurable S
  have hprob := prob_stage hk.1 hw.1.1
  have hGw : ∀ᵐ a ∂stageLaw k w, a ∈ IGBlueprint.Lib.N4_6Gen.Gen :=
    IGBlueprint.Lib.N8_2Arc.ae_gen_stageLaw hk.1 hw.1.1
  have hGc : ∀ n, ∀ᵐ c ∂stageLaw k ((v n).lastLeft (L n)), c ∈ IGBlueprint.Lib.N4_6Gen.Gen :=
    fun n => IGBlueprint.Lib.N8_2Arc.ae_gen_stageLaw hk.1 (hfar n).1
  have nul1 : ∀ n, T n ((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) = 0 := fun n =>
    le_antisymm ((le1 n _).trans (ae_iff.1 hGw).le) (zero_le)
  have nul3 : ∀ n, T n ((fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) = 0 := fun n =>
    le_antisymm ((le3 n _).trans (ae_iff.1 (hGc n)).le) (zero_le)
  have hε1 : ∀ᶠ n in atTop, ε n ≤ 1 := hε.eventually (Iic_mem_nhds one_pos)
  have third : ∀ δ : ℝ≥0∞, 0 < δ → 0 < δ / 3 := fun δ hδ =>
    ENNReal.div_pos hδ.ne' (by simp)
  have half : ∀ δ : ℝ≥0∞, 0 < δ → 0 < δ / 4 := fun δ hδ =>
    ENNReal.div_pos hδ.ne' (by simp)
  have hsq : Tendsto (fun n => Real.sqrt (L n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  refine ⟨J, ε, hJS, hε, ?_, fun B hB => ?_⟩
  · -- stopping walks
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := ((tail_small hGw meas_bigStop anti_bigStop exists_not_bigStop).eventually
      (Iic_mem_nhds (third δ hδ))).exists
    have h1 := ENNReal.tendsto_nhds_zero.1 hP₁ (δ / 3) (third δ hδ)
    have h2 := ENNReal.tendsto_nhds_zero.1 hP₂ (δ / 3) (third δ hδ)
    filter_upwards [h1, h2, hε1, hsq.eventually_ge_atTop (N : ℝ)] with n h1 h2 h3 h4
    obtain ⟨G, hGm, hGs, hGg⟩ := exists_measurable_alignAt w (v n) (ε n)
    set M : Set (Stage × Stage) := G ∪ {p | p.1.life = ⊤} with hM
    have hMm : MeasurableSet M :=
      hGm.union (measurableSet_eq_fun (meas_life.comp measurable_fst) measurable_const)
    have hsub : {p : Stage × Stage | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ⊆ Mᶜ := by
      intro p hp hpM
      apply hp
      intro hl
      rcases hpM with h | h
      · exact (hGs p h).toAlign
      · exact absurd h hl.ne
    refine (measure_mono hsub).trans ?_
    rw [hJdef]; dsimp only
    rw [Measure.map_apply m13 hMm.compl]
    have hcov : (fun x : Stage × Stage × Stage => (x.1, x.2.2)) ⁻¹' Mᶜ ⊆
        ((fun x => (x.1, x.2.1)) ⁻¹' {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
            (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} ∪
          (fun x => (x.2.1, x.2.2)) ⁻¹' {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) ∪
        ((fun x => x.1) ⁻¹' bigStop N ∪ ((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
          (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ)) := by
      rintro ⟨a, b, c⟩ hx
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_setOf_eq, mem_compl_iff, not_or, not_not] at hcon
      obtain ⟨⟨hab, hbc⟩, hbig, ha, hc⟩ := hcon
      apply hx
      rcases eq_or_ne a.life ⊤ with htop | htop
      · exact Or.inr htop
      have hl : a.life < ⊤ := lt_top_iff_ne_top.2 htop
      obtain ⟨haW, hag, haη⟩ := gen_cont ha
      obtain ⟨hcW, hcg, -⟩ := gen_cont hc
      have hR : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ‖a.η t‖ ≤ N := by
        intro t _
        by_contra h
        have hdr : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
          (show Function.Surjective Real.toNNReal from fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp
            Rat.denseRange_cast continuous_real_toNNReal
        obtain ⟨q, hq⟩ := hdr.exists_mem_open (isOpen_lt continuous_const haη.norm)
          ⟨t, not_le.1 h⟩
        exact hbig ⟨hl, q, hq⟩
      have hac := align_step h3 hab.1 (agree_mono hbc (by linarith)) hl hR
      exact Or.inl (hGg a c haW hag hcW hcg hac)
    refine (measure_mono hcov).trans ?_
    refine (measure_union_le _ _).trans ?_
    have hA := (measure_union_le (μ := T n) _ _).trans
      (add_le_add ((le12 n _).trans h1) ((le23 n _).trans h2))
    have hBb : T n ((fun x => x.1) ⁻¹' bigStop N ∪ ((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
        (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ)) ≤ δ / 3 := by
      refine (measure_union_le _ _).trans ?_
      rw [measure_union_null (nul1 n) (nul3 n), add_zero]
      exact (le1 n _).trans hN
    exact (add_le_add hA hBb).trans (le_of_eq (ENNReal.add_thirds δ))
  · -- surviving walks
    have hB0 : 0 < B := by
      have h0 : (0 : ℝ) ∈ w.marks := by
        simp [Word.marks, InteractingSLE.forceJumpSet]
      simpa using hB 0 h0
    have hB1 : Beyond w (B + 1) := fun x hx => (hB x hx).trans (lt_add_one B)
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    obtain ⟨N, hN⟩ := ((tail_small hGw (meas_lateReturn (B + 2)) (anti_lateReturn (B + 2))
      (exists_not_lateReturn (B + 2))).eventually (Iic_mem_nhds (half δ hδ))).exists
    have h3 := ENNReal.tendsto_nhds_zero.1 (noReturn k hk w v L hw hd ht hL hb (B + 1) hB1)
      (δ / 4) (half δ hδ)
    have hE := farEndpoint k hk w v L hw ht hL hb (B + 1) hB1
    set R : ℝ := max ((N : ℝ) + 1) (B + 3) with hRdef
    have h1 := ENNReal.tendsto_nhds_zero.1 hP₁ (δ / 4) (half δ hδ)
    have h2 := ENNReal.tendsto_nhds_zero.1 hP₂ (δ / 4) (half δ hδ)
    filter_upwards [h1, h2, h3, hE, hsq.eventually_ge_atTop (R + 1)] with n h1 h2 h3 h4 h5
    set M : Set (Stage × Stage) := cutSet B (L n) ∪ {p | p.1.life < ⊤} with hM
    have hMm : MeasurableSet M :=
      (meas_cutSet _ _).union (measurableSet_lt (meas_life.comp measurable_fst) measurable_const)
    have hsub : {p : Stage × Stage | ¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)} ⊆ Mᶜ := by
      intro p hp hpM
      apply hp
      intro hl
      rcases hpM with h | h
      · exact commonCut_of_mem h
      · exact absurd hl (ne_of_lt h)
    refine (measure_mono hsub).trans ?_
    rw [hJdef]; dsimp only
    rw [Measure.map_apply m13 hMm.compl]
    set U : Set Stage := returnSet (B + 1) (Real.sqrt (L n)) with hUdef
    set E : Set Stage := {c | c.life < ⊤ → B + 1 < ‖c.η c.life.toNNReal‖ →
      ∃ x : ℝ, c.endPoint = realPt x ∧ x ≤ -(L n)} with hEdef
    have hU : stageLaw k ((v n).lastLeft (L n)) U ≤ δ / 4 := h3
    have nulE : T n ((fun x => x.2.2) ⁻¹' Eᶜ) = 0 :=
      le_antisymm ((le3 n _).trans (ae_iff.1 h4).le) (zero_le)
    have hcov : (fun x : Stage × Stage × Stage => (x.1, x.2.2)) ⁻¹' Mᶜ ⊆
        ((fun x => (x.1, x.2.1)) ⁻¹' {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
            (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} ∪
          (fun x => (x.2.1, x.2.2)) ⁻¹' {p | ¬ AgreeWithin (v n) (2 * Real.sqrt (L n)) p.1 p.2}) ∪
        (((fun x => x.1) ⁻¹' lateReturn (B + 2) N ∪ (fun x => x.2.2) ⁻¹' U) ∪
          (((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
            (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) ∪ (fun x => x.2.2) ⁻¹' Eᶜ)) := by
      rintro ⟨a, b, c⟩ hx
      by_contra hcon
      simp only [mem_union, mem_preimage, mem_setOf_eq, mem_compl_iff, not_or, not_not] at hcon
      obtain ⟨⟨hab, hbc⟩, ⟨hlr, hcU⟩, ⟨ha, hc⟩, hcE⟩ := hcon
      apply hx
      rcases eq_or_ne a.life ⊤ with htop | htop
      swap
      · exact Or.inr (lt_top_iff_ne_top.2 htop)
      obtain ⟨hη, hW⟩ := hab.2 htop
      have hbl : b.life = ⊤ := by
        obtain ⟨e, he, -, -, hlife, -, -⟩ := hab.1
        rw [hlife, htop]
        exact ENNReal.mul_top (pow_ne_zero _ (by exact_mod_cast he.ne'))
      exact Or.inl (cut_step ha hc htop hbl hη hW hbc hB0.le
        (le_max_left _ _) (le_max_right _ _) h5 hlr hcU hcE)
    refine (measure_mono hcov).trans ?_
    refine (measure_union_le _ _).trans ?_
    have hA := (measure_union_le (μ := T n) _ _).trans
      (add_le_add ((le12 n _).trans h1) ((le23 n _).trans h2))
    have hBb : T n (((fun x => x.1) ⁻¹' lateReturn (B + 2) N ∪ (fun x => x.2.2) ⁻¹' U) ∪
        (((fun x => x.1) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ ∪
          (fun x => x.2.2) ⁻¹' IGBlueprint.Lib.N4_6Gen.Genᶜ) ∪ (fun x => x.2.2) ⁻¹' Eᶜ)) ≤
        δ / 4 + δ / 4 := by
      refine (measure_union_le _ _).trans ?_
      rw [measure_union_null (measure_union_null (nul1 n) (nul3 n)) nulE, add_zero]
      exact (measure_union_le _ _).trans (add_le_add ((le1 n _).trans hN) ((le3 n _).trans hU))
    refine (add_le_add hA hBb).trans (le_of_eq ?_)
    rw [show δ / 4 + δ / 4 + (δ / 4 + δ / 4) = 4 * (δ / 4) by ring]
    exact ENNReal.mul_div_cancel (by simp) (by simp)

end IGBlueprint.Lib.N8_3.Root
