import IGBlueprint.Lib.N10_3FinK

/-!
# Node 10.3: the first clause

`clause_one`: for every `ε` there is a compact set of simple chords that has probability more than `1 - ε`
for all words with at most one mark on each side, of weights `l` and `r`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ}

theorem isClosed_sub {S : Set Sph} (hS : IsClosed S) : IsClosed {c : Curve | c.trace ⊆ S} := by
  refine isClosed_of_closure_subset fun c hc => ?_
  show c.trace ⊆ S
  have e : c.trace = range c.rep := by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep c]
    exact N19_2.trace_ofRaw _
  rw [e]
  rintro _ ⟨u, rfl⟩
  rw [← hS.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨b, hb, hbc⟩ := Metric.mem_closure_iff.1 hc ε hε
  obtain ⟨g, hg, hfg⟩ := CurveBorel.exists_close c.rep b ε (by rw [N17_2Chart.ofRaw_rep]; exact hbc)
  refine ⟨g u, hb ?_, (CurveBorel.dist_le_sdist _ _).trans_lt (hfg u)⟩
  rw [← hg, N19_2.trace_ofRaw]
  exact ⟨u, rfl⟩

theorem isClosed_halfChord : IsClosed {c : Curve | halfChord c} :=
  (isClosed_eq N4_3Start.continuous_start continuous_const).inter
    ((isClosed_eq N17_2Ends.continuous_finish continuous_const).inter (isClosed_sub isClosed_closure))

theorem halfChord_ne {c : Curve} (h : halfChord c) : c.start ≠ c.finish := by
  rw [h.1, h.2.1]
  exact OnePoint.coe_ne_infty _

theorem real_lt {μ : Measure Curve} [IsFiniteMeasure μ] {A : Set Curve} {ε : ℝ}
    (h : μ A < ENNReal.ofReal ε) : μ.real A < ε :=
  (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h

/-- **Compact sets of simple chords.** -/
theorem clause_one (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {ε : ℝ} (he : 0 < ε) :
    ∃ K, compactCurves K ∧ (∀ c ∈ K, halfChord c ∧ c.Simple) ∧
      ∀ w : Word, w.single l r → (chordal k w).real Kᶜ < ε := by
  have hε : ENNReal.ofReal ε / 2 ≠ 0 := (ENNReal.half_pos (ENNReal.ofReal_pos.2 he).ne').ne'
  obtain ⟨ε', hε', hsum⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  -- far from the loops
  set O : ℕ → ℕ → Set Curve := fun m j =>
    {c | ENNReal.ofReal (1 / ((j : ℝ) + 1)) < infEDist c (Loop (1 / ((m : ℝ) + 1)))} with hO
  have hOo : ∀ m j, IsOpen (O m j) := fun m j => isOpen_lt continuous_const continuous_infEDist
  have hOm : ∀ m, Monotone (O m) := fun m i j hij c hc =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
          linarith))) hc
  have hOf : ∀ (m : ℕ) (c : Curve), halfChord c → c.Simple → c ∈ ⋃ j, O m j := fun m c h1 h2 => by
    have h3 := not_closure h2 (halfChord_ne h1) (η := 1 / ((m : ℝ) + 1)) (by positivity)
    rw [mem_closure_iff_infEDist_zero] at h3
    have h4 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    obtain ⟨j, hj⟩ := (h4.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h3))).exists
    exact mem_iUnion.2 ⟨j, hj⟩
  have hJ : ∀ m, ∃ j, ∀ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) → (r' = r ∨ r' = 0) → y ∈ Qd → True →
      chordal k (U l' r' y) (O m j)ᶜ < ε' m := fun m =>
    unif hk hl hr (A := fun _ _ => True) (fun _ _ _ => trivial) (hOo m) (hOm m)
      (fun l' r' y h1 h2 h3 _ => (ae_chord hk (legal_U (wt_gt hl h1) (wt_gt hr h2) h3.1 h3.2)).mono
        fun c hc => hOf m c hc.1 hc.2) (ENNReal.coe_pos.2 (hε' m))
  choose J hJ using hJ
  -- finitely many balls
  set d := TopologicalSpace.denseSeq Curve with hd
  set B : ℕ → ℕ → Set Curve := fun m j => ⋃ i ∈ Finset.range j, ball (d i) (1 / ((m : ℝ) + 1)) with hB
  have hBo : ∀ m j, IsOpen (B m j) := fun m j => isOpen_biUnion fun i _ => isOpen_ball
  have hBm : ∀ m, Monotone (B m) := fun m i j hij =>
    biUnion_subset_biUnion_left fun x hx => Finset.mem_range.2 ((Finset.mem_range.1 hx).trans_le hij)
  have hBf : ∀ (m : ℕ) (c : Curve), c ∈ ⋃ j, B m j := fun m c => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 (TopologicalSpace.denseRange_denseSeq Curve c)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact mem_iUnion.2 ⟨i + 1, mem_iUnion₂.2 ⟨i, Finset.self_mem_range_succ i, hi⟩⟩
  have hN : ∀ m, ∃ j, ∀ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) → (r' = r ∨ r' = 0) → y ∈ Qd → True →
      chordal k (U l' r' y) (B m j)ᶜ < ε' m := fun m =>
    unif hk hl hr (A := fun _ _ => True) (fun _ _ _ => trivial) (hBo m) (hBm m)
      (fun l' r' y _ _ _ _ => ae_of_all _ (hBf m)) (ENNReal.coe_pos.2 (hε' m))
  choose N hN using hN
  -- the compact set
  set K : Set Curve := {c | halfChord c} ∩ ⋂ m : ℕ,
    ({c | ENNReal.ofReal (1 / ((J m : ℝ) + 1)) ≤ infEDist c (Loop (1 / ((m : ℝ) + 1)))} ∩
      ⋃ i ∈ Finset.range (N m), closedBall (d i) (1 / ((m : ℝ) + 1))) with hK
  have hKc : IsClosed K := isClosed_halfChord.inter (isClosed_iInter fun m =>
    (isClosed_le continuous_const continuous_infEDist).inter
      ((Finset.range (N m)).finite_toSet.isClosed_biUnion fun i _ => isClosed_closedBall))
  have hKt : TotallyBounded K := Metric.totallyBounded_iff.2 fun δ hδ => by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨d '' (Finset.range (N m) : Set ℕ), (Finset.finite_toSet _).image _, fun c hc => ?_⟩
    obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 (mem_iInter.1 hc.2 m).2
    exact mem_iUnion₂.2 ⟨d i, ⟨i, hi, rfl⟩, (mem_closedBall.1 hci).trans_lt hm⟩
  have hKk : IsCompact K := hKt.isCompact_of_isClosed hKc
  refine ⟨K, ⟨hKc.measurableSet, fun f hf => ?_⟩, fun c hc => ⟨hc.1, ?_⟩, fun w hw => ?_⟩
  · obtain ⟨c, hc, u, hu, hlim⟩ := hKk.tendsto_subseq hf
    exact ⟨c, hc, u, hu, tendsto_iff_dist_tendsto_zero.1 hlim⟩
  · refine simple_of_loops (halfChord_ne hc.1) fun m hm => ?_
    have h1 : ENNReal.ofReal (1 / ((J m : ℝ) + 1)) ≤ infEDist c (Loop (1 / ((m : ℝ) + 1))) :=
      (mem_iInter.1 hc.2 m).1
    rw [infEDist_zero_of_mem hm, le_zero_iff, ENNReal.ofReal_eq_zero] at h1
    have : (0 : ℝ) < 1 / ((J m : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨l', r', y, h1, h2, hy, h3, -⟩ := exists_U hk.1 hw
    rw [h3]
    have hP := prob_U (l := l') (r := r') hk hy.1 hy.2
    refine real_lt ?_
    have hsub : ∀ᵐ c ∂chordal k (U l' r' y), c ∈ Kᶜ →
        c ∈ ⋃ m, ((O m (J m))ᶜ ∪ (B m (N m))ᶜ) := by
      filter_upwards [ae_chord hk (legal_U (wt_gt hl h1) (wt_gt hr h2) hy.1 hy.2)] with c hc hcK
      by_contra hn
      simp only [mem_iUnion, not_exists, mem_union, not_or, mem_compl_iff, not_not] at hn
      refine hcK ⟨hc.1, mem_iInter.2 fun m => ⟨?_, ?_⟩⟩
      · exact (show ENNReal.ofReal _ < infEDist c _ from (hn m).1).le
      obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 (hn m).2
      exact mem_iUnion₂.2 ⟨i, hi, ball_subset_closedBall hci⟩
    calc chordal k (U l' r' y) Kᶜ ≤ chordal k (U l' r' y) (⋃ m, ((O m (J m))ᶜ ∪ (B m (N m))ᶜ)) :=
          measure_mono_ae hsub
      _ ≤ ∑' m, chordal k (U l' r' y) ((O m (J m))ᶜ ∪ (B m (N m))ᶜ) := measure_iUnion_le _
      _ ≤ ∑' m, ((ε' m : ℝ≥0∞) + ε' m) := ENNReal.tsum_le_tsum fun m => (measure_union_le _ _).trans
          (add_le_add (hJ m l' r' y h1 h2 hy trivial).le (hN m l' r' y h1 h2 hy trivial).le)
      _ = ∑' m, (ε' m : ℝ≥0∞) + ∑' m, (ε' m : ℝ≥0∞) := ENNReal.tsum_add
      _ < ENNReal.ofReal ε / 2 + ENNReal.ofReal ε / 2 := ENNReal.add_lt_add hsum hsum
      _ = ENNReal.ofReal ε := ENNReal.add_halves _

end IGBlueprint.Lib.N10_3Fin
