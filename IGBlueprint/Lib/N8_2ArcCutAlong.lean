import IGBlueprint.Lib.N8_2ArcCut
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N15_1Markov

/-!
Card 20b of node 8.2: at the cut time the restarted word is ready, and the pass restarted there
keeps the chart and curve invariants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Supp12.DS3Reach
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode)
open IGBlueprint.Lib.N7_3Base (PassWordOK)
open IGBlueprint.Lib.N42_1ChartRead (K)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

attribute [local irreducible] sampleStage N62_4.activeCode

/-- A measurable strengthening of `StepOK`. -/
def StepGood (k : ℝ) (st : CodedCursor × HField) : Prop :=
  st.1.2.2.1 = false → st.1.2.1.ready →
    sampleStage (k, st.1.2.1, st.2) ∈ N4_6Gen.Gen ∧
      ((sampleStage (k, st.1.2.1, st.2)).life ≠ ⊤ → ∀ z : K,
        N42_1StageChartCode.chartCode (sampleStage (k, st.1.2.1, st.2))
          (sampleStage (k, st.1.2.1, st.2)).life.toNNReal z ∈ closure half)

theorem StepGood.stepOK {k : ℝ} {st : CodedCursor × HField} (h : StepGood k st) : StepOK k st :=
  fun h1 h2 => ⟨N4_6Gen.generated_of_mem (h h1 h2).1, (h h1 h2).2⟩

private theorem isClosed_codes_half : IsClosed {F : C(K, Sph) | ∀ z : K, F z ∈ closure half} := by
  have e : {F : C(K, Sph) | ∀ z : K, F z ∈ closure half} =
      ⋂ z : K, (fun F : C(K, Sph) => F z) ⁻¹' closure half := by
    ext F
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
  rw [e]
  exact isClosed_iInter fun z => isClosed_closure.preimage (continuous_eval_const z)

private theorem measurable_endChart :
    Measurable fun a : Stage => N42_1StageChartCode.chartCode a a.life.toNNReal := by
  have ht : Measurable fun a : Stage => a.life.toNNReal :=
    ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
  exact N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)

theorem measurableSet_stepGood_set (k : ℝ) :
    MeasurableSet {st : CodedCursor × HField | StepGood k st} := by
  have hw : Measurable fun st : CodedCursor × HField => st.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hd : Measurable fun st : CodedCursor × HField => st.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have ha : Measurable fun st : CodedCursor × HField => sampleStage (k, st.1.2.1, st.2) :=
    N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (hw.prodMk measurable_snd))
  set A : Set (CodedCursor × HField) := {st | st.1.2.2.1 = false} ∩ {st | st.1.2.1.ready} with hA
  set B : Set (CodedCursor × HField) :=
    (fun st => sampleStage (k, st.1.2.1, st.2)) ⁻¹' N4_6Gen.Gen ∩
      ({st | (sampleStage (k, st.1.2.1, st.2)).life = ⊤} ∪
        (fun st => N42_1StageChartCode.chartCode (sampleStage (k, st.1.2.1, st.2))
          (sampleStage (k, st.1.2.1, st.2)).life.toNNReal) ⁻¹'
            {F : C(K, Sph) | ∀ z : K, F z ∈ closure half}) with hB
  have hAm : MeasurableSet A :=
    (hd (measurableSet_singleton false)).inter (hw N7_3Base.measurableSet_word_ready)
  have hBm : MeasurableSet B := by
    refine (ha N4_6Gen.measurableSet_gen).inter (MeasurableSet.union ?_ ?_)
    · exact (PathMeasurable.measurable_life.comp ha) (measurableSet_singleton ⊤)
    · exact (measurable_endChart.comp ha) isClosed_codes_half.measurableSet
  have e : {st : CodedCursor × HField | StepGood k st} = Aᶜ ∪ B := by
    ext st
    simp only [StepGood, hA, hB, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff,
      mem_preimage, not_and]
    constructor
    · intro h
      by_cases h1 : st.1.2.2.1 = false
      · by_cases h2 : st.1.2.1.ready
        · exact Or.inr ⟨(h h1 h2).1,
            (em ((sampleStage (k, st.1.2.1, st.2)).life = ⊤)).imp id (h h1 h2).2⟩
        · exact Or.inl fun _ => h2
      · exact Or.inl fun h' => absurd h' h1
    · rintro (h | ⟨hg, hc⟩) h1 h2
      · exact absurd h2 (h h1)
      · exact ⟨hg, fun ht => hc.resolve_left ht⟩
  rw [e]
  exact hAm.compl.union hBm

/-- Every active step is good almost surely. -/
theorem ae_stepGood_start {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (F : C(K, Sph)) (q : Curve) :
    ∀ᵐ h ∂w.field k, StepGood k ((F, w, false, q), h) := by
  by_cases hr : w.ready
  swap
  · exact Eventually.of_forall fun _ _ hr' => absurd hr' hr
  have hA := ae_active_gen hk hw hr
    (Φ := fun a => N42_1StageChartCode.chartCode a a.life.toNNReal) measurable_endChart
    (S := {p : C(K, Sph) × Word × HField | ∀ z : K, p.1 z ∈ closure half})
    (measurable_fst isClosed_codes_half.measurableSet) (by
      intro h _ _ hW hW0 _ _ _ hz
      obtain ⟨hz1, hz2, hz3, _⟩ := hz
      refine Eventually.of_forall fun _ z => ?_
      show N42_1StageChartCode.chartCode (sampleStage (k, w, h))
        (sampleStage (k, w, h)).life.toNNReal z ∈ closure half
      rw [N42_1StageChartCode.chartCode_eq hW hW0 _ hz1 hz3 z]
      exact hz2 z.2)
  have hG : ∀ᵐ h ∂w.field k, sampleStage (k, w, h) ∈ N4_6Gen.Gen := by
    have h1 := ae_gen_stageLaw hk.1 hr.1
    rw [← N15_6.coupled_fst hk.1 hr.1] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    rw [← N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hr] at h2
    have hm : Measurable fun h : HField => (sampleStage (k, w, h), h) :=
      (N7_3Base.sampler_sampleStage.1.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
    exact ae_of_ae_map hm.aemeasurable h2
  filter_upwards [hA, hG] with h hh hg _ _
  exact ⟨hg, fun ht => hh.2.2.2 (lt_top_iff_ne_top.2 ht)⟩

/-- Along a pass every state keeps the invariant and is good. -/
theorem ae_inv_stepOK {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (N : ℕ) :
    ∀ᵐ h ∂w.field k, ∀ n ≤ N, Inv ((stepCode k s)^[n] (startCur w, h)).1 ∧
      (stepCode k s)^[n] (startCur w, h) ∈ {st : CodedCursor × HField | StepGood k st} := by
  have h1 : ∀ n, ∀ᵐ h ∂w.field k, Inv ((stepCode k s)^[n] (startCur w, h)).1 ∧
      (stepCode k s)^[n] (startCur w, h) ∈ {st : CodedCursor × HField | StepGood k st} :=
    fun n => ae_iterate_of hk s (measurableSet_stepGood_set k)
      (fun w' hw' F q _ => ae_stepGood_start hk hw' F q)
      (fun F w' q h h0 => absurd h0 (by simp)) n w hw idCode (Curve.const (pt 0)) (inv_initial w)
  filter_upwards [ae_all_iff.2 h1] with h hh n _
  exact hh n

variable {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) {r : ℝ}

/-- The word at the cut time is ready, almost surely. -/
theorem ae_ready_cutState {k : ℝ} (hk : 0 < k) {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ}
    (hw : (mkWord ρL ρR xL xR).ordered) :
    ∀ᵐ a ∂stageLaw k (mkWord ρL ρR xL xR), a ∈ cutOK hnL hnR r →
      (stateWord ρL ρR (cutState hnL hnR r a)).ready := by
  classical
  set w := mkWord ρL ρR xL xR with hwd
  let cs : Stage → St nL nR := fun a => if _h : a ∈ N4_6Gen.Gen then cutState hnL hnR r a else 0
  have hcs : Measurable cs := Measurable.dite (s := N4_6Gen.Gen)
    (measurable_cutState_gen hnL hnR r) measurable_const N4_6Gen.measurableSet_gen
  have hsw : Measurable (stateWord ρL ρR) := by
    refine measurable_comap_iff.2 ?_
    have h1 : Measurable fun x : St nL nR => fun i => (x.2.1 i, ρL i) :=
      measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
    have h2 : Measurable fun x : St nL nR => fun j => (x.2.2 j, ρR j) :=
      measurable_pi_iff.2 fun j =>
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
    exact (N42_1ListCode.measurable_ofFn.comp h1).prodMk (N42_1ListCode.measurable_ofFn.comp h2)
  have hset : MeasurableSet {a : Stage | a ∈ N4_6Gen.Gen ∩ cutOK hnL hnR r →
      (stateWord ρL ρR (cs a)).ready} := by
    have e : {a : Stage | a ∈ N4_6Gen.Gen ∩ cutOK hnL hnR r →
          (stateWord ρL ρR (cs a)).ready} =
        (N4_6Gen.Gen ∩ cutOK hnL hnR r)ᶜ ∪
          (fun a => stateWord ρL ρR (cs a)) ⁻¹' {v : Word | v.ready} :=
      Set.ext fun a => imp_iff_not_or
    rw [e]
    exact (measurableSet_gen_cutOK hnL hnR r).compl.union
      ((hsw.comp hcs) N7_3Base.measurableSet_word_ready)
  have h2 : ∀ᵐ a ∂stageLaw k w, a ∈ N4_6Gen.Gen ∩ cutOK hnL hnR r →
      (stateWord ρL ρR (cs a)).ready := by
    obtain ⟨e, X, hR, hX, hmap⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
    have e1 : stageLaw k w = e.law.map X := hmap.symm
    rw [e1]
    refine (ae_map_iff hX hset).2 ?_
    obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
    filter_upwards [hEv.2.2.2.2.2] with ω hp ha
    have ht : (cutTime hnL hnR r (X ω) : ℝ≥0∞) < (X ω).life := by
      unfold cutTime
      rw [coe_TR]
      exact (min_le_left _ _).trans_lt ha.2
    have h3 := N15_1M.ready_reword_of_path hp ht
    have e2 : stateWord ρL ρR (cs (X ω)) = (X ω).reword w (cutTime hnL hnR r (X ω)) := by
      simp only [cs, dif_pos ha.1]
      show Word.mk _ _ = Word.mk _ _
      congr 1
      · refine List.ext_getElem (by simp [hwd, mkWord]) fun i h1 h2 => ?_
        simp [hwd, mkWord, Word.ρL, Drive.left]
        rfl
      · refine List.ext_getElem (by simp [hwd, mkWord]) fun i h1 h2 => ?_
        simp [hwd, mkWord, Word.ρR, Drive.right]
        rfl
    rw [e2]
    exact h3
  filter_upwards [ae_gen_stageLaw hk hw, h2] with a ha h ha'
  have := h ⟨ha, ha'⟩
  simpa only [cs, dif_pos ha] using this

/-- **Card 20b.** After the cut the word is ready, and along the pass restarted there every state
keeps the invariant and takes a good step. -/
theorem cut_along {k : ℝ} (hk : ordinary k) {s : Side} {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ}
    (hw : (mkWord ρL ρR xL xR).ready)
    (hOK : ∀ (yL : Fin nL → ℝ) (yR : Fin nR → ℝ), (mkWord ρL ρR yL yR).ordered →
      PassWordOK k s (mkWord ρL ρR yL yR))
    (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4) (N : ℕ) :
    ∀ᵐ h ∂(mkWord ρL ρR xL xR).field k,
      let a := sampleStage (k, mkWord ρL ρR xL xR, h)
      let u := stateWord ρL ρR (cutState hnL hnR r a)
      let h' := N62_4.activeCode k a h (cutTime hnL hnR r a)
      a ∈ cutOK hnL hnR r → u.ready ∧ ∀ n ≤ N, Inv ((stepCode k s)^[n] (startCur u, h')).1 ∧
        StepOK k ((stepCode k s)^[n] (startCur u, h')) := by
  set w := mkWord ρL ρR xL xR with hwd
  have hsw : Measurable (stateWord ρL ρR) := by
    refine measurable_comap_iff.2 ?_
    have h1 : Measurable fun x : St nL nR => fun i => (x.2.1 i, ρL i) :=
      measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const
    have h2 : Measurable fun x : St nL nR => fun j => (x.2.2 j, ρR j) :=
      measurable_pi_iff.2 fun j =>
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).prodMk measurable_const
    exact (N42_1ListCode.measurable_ofFn.comp h1).prodMk (N42_1ListCode.measurable_ofFn.comp h2)
  set P : Set (CodedCursor × HField) := ⋂ n ∈ Finset.range (N + 1),
    (stepCode k s)^[n] ⁻¹' ({st | Inv st.1} ∩ {st | StepGood k st}) with hP
  have hPm : MeasurableSet P :=
    Finset.measurableSet_biInter _ fun n _ => ((N7_3Geometry.measurable_stepCode k s).iterate n)
      ((measurable_fst measurableSet_Inv).inter (measurableSet_stepGood_set k))
  have hmP : ∀ st, st ∈ P ↔ ∀ n ≤ N, Inv ((stepCode k s)^[n] st).1 ∧
      StepGood k ((stepCode k s)^[n] st) := fun st => by
    simp only [hP, mem_iInter, Finset.mem_range, Nat.lt_succ_iff, mem_preimage, mem_inter_iff,
      mem_setOf_eq]
  set G : Set (St nL nR × HField) :=
    {p | (stateWord ρL ρR p.1).ready ∧ (startCur (stateWord ρL ρR p.1), p.2) ∉ P} with hG
  have hGm : MeasurableSet G := by
    have h1 : Measurable fun p : St nL nR × HField => stateWord ρL ρR p.1 := hsw.comp measurable_fst
    have h2 : Measurable fun p : St nL nR × HField => (startCur (stateWord ρL ρR p.1), p.2) :=
      (measurable_const.prodMk (h1.prodMk measurable_const)).prodMk measurable_snd
    exact (h1 N7_3Base.measurableSet_word_ready).inter (h2 hPm).compl
  have hzero : ∀ x : St nL nR,
      (stateWord ρL ρR x).field k {h' | (x, h') ∈ G} = 0 := fun x => by
    by_cases hx : (stateWord ρL ρR x).ready
    swap
    · have e : {h' : HField | (x, h') ∈ G} = ∅ :=
        eq_empty_of_forall_notMem fun h' hh => hx hh.1
      rw [e, measure_empty]
    have hok : PassWordOK k s (stateWord ρL ρR x) := hOK _ _ hx.1
    have h1 : ∀ᵐ h' ∂(stateWord ρL ρR x).field k, (startCur (stateWord ρL ρR x), h') ∈ P :=
      (ae_inv_stepOK hk hok N).mono fun h' hh => (hmP _).2 hh
    refine measure_mono_null ?_ (ae_iff.1 h1)
    exact fun h' hh => hh.2
  have hbad := cut_field hk hnL hnR hw hr hr4 G hGm
  rw [← hwd] at hbad
  rw [lintegral_congr fun a => hzero (cutState hnL hnR r a), lintegral_zero] at hbad
  have hready : ∀ᵐ h ∂w.field k, sampleStage (k, w, h) ∈ cutOK hnL hnR r →
      (stateWord ρL ρR (cutState hnL hnR r (sampleStage (k, w, h)))).ready := by
    have h1 := ae_ready_cutState hnL hnR (r := r) hk.1 hw.1
    rw [← hwd, ← N15_6.coupled_fst hk.1 hw.1] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    rw [← N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hw] at h2
    have hm : Measurable fun h : HField => (sampleStage (k, w, h), h) :=
      (N7_3Base.sampler_sampleStage.1.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
    exact ae_of_ae_map hm.aemeasurable h2
  filter_upwards [hready, measure_eq_zero_iff_ae_notMem.1 hbad] with h h1 h2
  intro a u h' ha
  have hur : u.ready := h1 ha
  refine ⟨hur, fun n hn => ?_⟩
  have hmem : (startCur u, h') ∈ P := by
    by_contra hc
    exact h2 ⟨ha, hur, hc⟩
  have h3 := (hmP _).1 hmem n hn
  exact ⟨h3.1, h3.2.stepOK⟩

end IGBlueprint.Lib.N8_2Arc
