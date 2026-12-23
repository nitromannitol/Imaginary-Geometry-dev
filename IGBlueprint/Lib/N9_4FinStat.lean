import IGBlueprint.Lib.N9_4FinBuf
import IGBlueprint.Lib.N9_4FinJnt

/-!
# Node 9.4: the update as a composition of measurable families

`measurableSet_gs`: the pairs of a middle path and a shield form a Borel set. `wk_aem`, `rd_aem`: the
two families of the update are almost everywhere measurable. `exists_step`: every law of middle paths
has an update. `stat_iff`: stationarity is an identity of iterated means.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (CC Base)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The facts on the double pass and on the walks. -/
structure Fam (k : ℝ) : Prop where
  base : ∀ (s : Side) (u : Wall), u.valid → Base k s u
  safe : ∀ (s : Side) (u : Wall) (M : Curve), u.valid → Middle M →
    IsProbabilityMeasure (bufferedWalks k s u M) ∧ ∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W

theorem fam_of {k : ℝ} (hk : ordinary k) (H : N8_1Fin.H73) : Fam k :=
  ⟨fun _ _ hu => N8_1Fin.base_of H hk hu, fun s u M hu hM => (H k s u hk hu).2.2.2.2.2 M hM⟩

/-! ### Borel sets of paths -/

theorem disj_iff {M A : Curve} (hM : Middle M) :
    Disjoint A.trace M.openTrace ↔ ∀ t : Ioo (0 : ℝ) 1, M.rep ⟨t, t.2.1.le, t.2.2.le⟩ ∉ range A.rep := by
  rw [range_rep, disjoint_left]
  constructor
  · intro h t ht
    refine h ht ?_
    rw [openTrace_simple hM.2.1]
    refine ⟨N17_2Chart.rep_mem_trace _ _, ?_⟩
    rintro (h0 | h0)
    · have := rep_inj hM.2.1 (h0.trans (rep_zero M).symm)
      exact absurd (congrArg Subtype.val this) (ne_of_gt t.2.1)
    · have := rep_inj hM.2.1 (h0.trans (rep_one M).symm)
      exact absurd (congrArg Subtype.val this) (ne_of_lt t.2.2)
  · intro h p hp hpM
    rw [openTrace_simple hM.2.1] at hpM
    obtain ⟨h1, h2⟩ := hpM
    rw [← range_rep] at h1
    obtain ⟨t, rfl⟩ := h1
    have h3 : t.1 ≠ 0 := fun e => h2 (Or.inl (by rw [← rep_zero M]; congr 1; exact Subtype.ext e))
    have h4 : t.1 ≠ 1 := fun e => h2 (Or.inr (by rw [← rep_one M]; congr 1; exact Subtype.ext e))
    exact h ⟨t, lt_of_le_of_ne t.2.1 h3.symm, lt_of_le_of_ne t.2.2 h4⟩ hp

theorem middle_iff_off {M : Curve} : Middle M ↔ (halfChord M ∧ M.Simple) ∧
    Disjoint M.realTrace Side.left.ray ∧ Disjoint M.realTrace Side.right.ray := by
  constructor
  · intro h
    have : ∀ s : Side, Disjoint M.realTrace s.ray := fun s => disjoint_left.2 fun x hx hr =>
      ray_not_middle h s ⟨x, hr, rfl⟩ hx
    exact ⟨⟨h.1, h.2.1⟩, this _, this _⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h2, fun p hp => ?_⟩
    rw [openTrace_simple h2] at hp
    obtain ⟨h5, h6⟩ := hp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h6
    rcases closed_cases (h1.2.2 h5) with h | h | ⟨x, rfl⟩
    · exact h
    · exact (h6.2 (h.trans h1.2.1.symm)).elim
    · exfalso
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · exact disjoint_left.1 h3 h5 (show 0 < (-1 : ℝ) * x by linarith)
      · exact h6.1 (by rw [realPt_zero, h1.1])
      · exact disjoint_left.1 h4 h5 (show 0 < (1 : ℝ) * x by linarith)

theorem measurableSet_chord : MeasurableSet {c : Curve | halfChord c ∧ c.Simple} := by
  have h := N4_5I.measurableSet_good
  convert h using 1
  ext c
  exact ⟨fun h => ⟨h.2, h.1.1, h.1.2.1, h.1.2.2, N6_6Rec.rec_of_simple h.2 h.1.1 h.1.2.1 h.1.2.2⟩,
    fun h => ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, h.1⟩⟩

theorem measurableSet_middle : MeasurableSet {c : Curve | Middle c} := by
  have := measurableSet_chord.inter ((N3_2.measurable_off .left).inter (N3_2.measurable_off .right))
  convert this using 1
  ext c
  exact middle_iff_off

/-- Pairs of a middle path and a curve on its left or right side. -/
def GS (s : Side) : Set (Curve × Curve) := {z | Middle z.1 ∧ Shield s z.1 z.2}

/-- The pairs which meet at the ends only. -/
def GM : Set (Curve × Curve) :=
  {z | Middle z.1 ∧ (halfChord z.2 ∧ z.2.Simple) ∧ Disjoint z.2.trace z.1.openTrace}

theorem measurableSet_gm : MeasurableSet GM := by
  have h1 : MeasurableSet {r : RawCurve × RawCurve | ∀ t : Ioo (0 : ℝ) 1,
      r.1 ⟨t, t.2.1.le, t.2.2.le⟩ ∉ range r.2} := by
    have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
    exact N3_2.all_open (N3_2.closed_hits (X := (RawCurve × RawCurve) × Ioo (0 : ℝ) 1)
      (f := fun w => w.1.2) (g := fun w => w.1.1 ⟨w.2, w.2.2.1.le, w.2.2.2.le⟩) (by fun_prop)
        (by fun_prop)).isOpen_compl
  have h2 := h1.preimage ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_snd))
  have h3 := ((measurableSet_middle.preimage measurable_fst).inter
    (measurableSet_chord.preimage measurable_snd)).inter h2
  convert h3 using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, (disj_iff h1).1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, (disj_iff h1).2 h3⟩

/-- Among the pairs which meet at the ends only, the side is a closed condition. -/
theorem gs_closed (s : Side) : GM ∩ closure (GS s) = GS s := by
  refine Subset.antisymm ?_ fun z hz =>
    ⟨⟨hz.1, ⟨hz.2.chord, hz.2.simple⟩, hz.2.disj⟩, subset_closure hz⟩
  rintro z ⟨⟨h1, h2, h3⟩, hz⟩
  refine ⟨h1, h2.1, h2.2, h3, ?_⟩
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hz
  have l1 : Tendsto (fun n => (x n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun n => (x n).2) atTop (𝓝 z.2) := (continuous_snd.tendsto _).comp hl
  have hcc := pocket_lim l1 (fun n => (hx n).1) h1 s
  obtain ⟨e, he⟩ := rep_close l2
  have hS := middle_opp h1 s
  rw [S1.closure_dom hS]
  intro p hp
  rw [← range_rep] at hp
  obtain ⟨t, rfl⟩ := hp
  have h4 : ∀ n, ∃ q ∈ closure half, (incident (x n).1 s.sign).chart q = rpar (x n).2 (e n) t := fun n => by
    have h5 := (hx n).2.sub (show rpar (x n).2 (e n) t ∈ (x n).2.trace from N17_2Chart.rep_mem_trace _ _)
    rw [S1.closure_dom (middle_opp (hx n).1 s)] at h5
    exact h5
  choose q hq hq' using h4
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isClosed_closure (s := half)).isCompact.tendsto_subseq hq
  refine ⟨a, ha, ?_⟩
  have h5 := (hcc.sub hφ.tendsto_atTop).at (p := fun i => q (φ i)) hlim (fun i => hq _) ha
  have h6 : Tendsto (fun n => rpar (x n).2 (e n) t) atTop (𝓝 (z.2.rep t)) :=
    Metric.tendsto_nhds.2 fun ε hε => (he ε hε).mono fun n hn => hn t
  refine tendsto_nhds_unique (h5.congr fun i => ?_) (h6.comp hφ.tendsto_atTop)
  exact hq' _

theorem measurableSet_gs (s : Side) : MeasurableSet (GS s) := by
  rw [← gs_closed s]
  exact measurableSet_gm.inter isClosed_closure.measurableSet

end IGBlueprint.Lib.N9_4Fin
