import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Lib.N5_3FinMark
import IGBlueprint.Lib.N3_2Extract
import IGBlueprint.Lib.N15_3Up

/-! The pairs of curves of which the second is pasted on one side of the first form a Borel set:
the condition is read in the countably many charts at rational wall marks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ProbabilityTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N3_2 N6_6Region

variable {σ : Side} {c y : Curve} {p q : Pocket}

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The branch of the second curve observed in the chart at a mark of the first. -/
def obsBranch (σ : Side) (r : ℝ) (x : Curve × Curve) : Curve :=
  exists_reader.choose (markChart σ r x.1, x.2)

theorem measurable_markPair (σ : Side) (r : ℝ) :
    Measurable fun x : Curve × Curve => (markChart σ r x.1, x.2) :=
  ((measurable_markChart σ r).comp measurable_fst).prodMk measurable_snd

theorem measurable_obsBranch (σ : Side) (r : ℝ) : Measurable (obsBranch σ r) :=
  exists_reader.choose_spec.1.comp (measurable_markPair σ r)

/-- The Borel form of `Pasted` for a good first curve avoiding the rationals. -/
def Reads (σ : Side) : Set (Curve × Curve) :=
  {x | Good x.1 ∧ Thin σ ∅ x.1 ∧ Good x.2 ∧
    ∀ r : ℚ, 0 < r → ((markChart σ r x.1, x.2), obsBranch σ r x) ∈ readingSet}

theorem measurableSet_goodCurve : MeasurableSet {c : Curve | Good c} := by
  have h : MeasurableSet {c : Curve | halfChord c} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  exact N4_5I.measurableSet_simple.inter h

theorem measurableSet_thin (σ : Side) (F : Set ℝ) : MeasurableSet {c : Curve | Thin σ F c} := by
  unfold Thin
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (N15_3.measurableSet_mem_trace' _).compl

theorem measurableSet_reads (σ : Side) : MeasurableSet (Reads σ) := by
  refine (measurableSet_goodCurve.preimage measurable_fst).inter
    (((measurableSet_thin σ ∅).preimage measurable_fst).inter
      ((measurableSet_goodCurve.preimage measurable_snd).inter ?_))
  have e : {x : Curve × Curve | ∀ r : ℚ, 0 < r →
      ((markChart σ r x.1, x.2), obsBranch σ r x) ∈ readingSet} =
    ⋂ (r : ℚ) (_ : 0 < r), {x | ((markChart σ r x.1, x.2), obsBranch σ r x) ∈ readingSet} := by
      ext; simp
  refine (congrArg MeasurableSet e).mpr ?_
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    measurable_readingSet.preimage ((measurable_markPair σ r).prodMk (measurable_obsBranch σ r))

theorem fill_inj_of {F : BankMap} (hq : q.ofChord c) (hF : EqOn (fillChart F) q.chart (closure half)) :
    Function.Injective F := fun z w he => Subtype.ext (chart_inj hq z.2 w.2 (by
  rw [← hF z.2, ← hF w.2, fill_at _ z.2, fill_at _ w.2]; exact he))

theorem inside_congr {f g : SphereMap} (hfg : EqOn f g (closure half)) {b : Curve}
    (h : Inside y f b) : Inside y g b :=
  ⟨h.simple, h.chord, by rw [← (hfg.mono h.chord.2.2).image_eq]; exact h.image⟩

/-- The observed branch is the branch. -/
theorem obs_eq (hy : Good y) {r : ℝ} (hq : q.ofChord c)
    (hF : EqOn (fillChart (markChart σ r c)) q.chart (closure half)) {b : Curve}
    (hb : Inside y q.chart b) :
    ((markChart σ r c, y), b) ∈ readingSet ∧ obsBranch σ r (c, y) = b := by
  have h : ((markChart σ r c, y), b) ∈ readingSet :=
    ⟨fill_inj_of hq hF, hy.1, inside_congr (fun z hz => (hF hz).symm) hb⟩
  exact ⟨h, (exists_reader.choose_spec.2 _ h).symm⟩

theorem inside_branch (h : Pasted c y σ) (hq : q.ofChord c) (hs : q.side = σ) :
    Inside y q.chart (q.branch y) := by
  have hb := branch_good h hq hs
  refine ⟨hb.1, hb.2, ?_⟩
  rw [branch_run h hq hs]
  rintro _ ⟨t, -, rfl⟩
  exact N9_8.run_mem_trace y t

/-- The pocket at a rational mark. -/
theorem mark_pocket (hc : Good c) (hm : Thin σ ∅ c) {r : ℚ} (hr : 0 < r) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = σ ∧ realPt (σ.sign * r) ∈ q.base ∧
      EqOn (fillChart (markChart σ r c)) q.chart (closure half) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (hm r hr' (by simp))
  obtain ⟨h1, h2⟩ := markChart_spec hc hr' hq
  exact ⟨q, hq.1, h1, hq.2.1, h2⟩

/-- Every pocket contains a rational mark. -/
theorem exists_rat (hp : p.ofChord c) (hs : p.side = σ) :
    ∃ r : ℚ, 0 < r ∧ realPt (σ.sign * r) ∈ p.base := by
  have h12 : reach p 1 < reach p 2 := reach_mono hp (by simp) (by simp) (by norm_num)
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h12
  have hr : (0:ℝ) < r := (abs_nonneg _).trans_lt h1
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    ((reach_cont hp).mono fun t ht => lt_of_lt_of_le one_pos ht.1) ⟨h1.le, h2.le⟩
  have hx := sign_ray p.side (lt_of_lt_of_le one_pos ht.1)
  obtain ⟨e, -, hx'⟩ := coord_base hp hx
  have e' := (ray_eq _ hx').1
  rw [show |p.atReal (p.side.sign * t)| = r from he, hs] at e'
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  rw [← e', hs.symm]
  exact base_coord hp hx

theorem reads_of_pasted (hc : Good c) (hm : Thin σ ∅ c) (h : Pasted c y σ) : (c, y) ∈ Reads σ := by
  refine ⟨hc, hm, good_pasted h, fun r hr => ?_⟩
  obtain ⟨q, hq, hs, -, hF⟩ := mark_pocket hc hm hr
  have := obs_eq (good_pasted h) hq hF (inside_branch h hq hs)
  rw [this.2]
  exact this.1

/-- **The Borel condition implies pasting.** -/
theorem pasted_of_reads (h : (c, y) ∈ Reads σ) : Pasted c y σ := by
  obtain ⟨hc, hm, hy, hr⟩ := h
  have hpiece : ∀ i : Disks σ c, ∃ z, Piece c i z ∧ z.trace ⊆ y.trace := by
    intro i
    obtain ⟨hp, hs, hd⟩ := rep_info i
    obtain ⟨r, h0, hb⟩ := exists_rat hp hs
    have h0' : (0:ℝ) < r := by exact_mod_cast h0
    obtain ⟨q, hq, hqs, hqd, hF⟩ := exists_mark hc hp h0' hb
    obtain ⟨-, -, hi⟩ := hr r h0
    have hi' := inside_congr hF hi
    have hg : Good (obsBranch σ r (c, y)) := ⟨hi'.simple, hi'.chord⟩
    refine ⟨(obsBranch σ r (c, y)).map q.chart, ?_, ?_⟩
    · have := piece_of_good hc hq hqs hg
      rwa [show diskOf hq hqs = i from Subtype.ext (hqd.trans hd)] at this
    · rw [N19_2.trace_map_eq hi'.chord.2.2 (chart_cont hq)]
      exact hi'.image
  choose Y hY hYy using hpiece
  have hin : ∀ x ∈ unitInterval \ contacts σ c, pasteRun hc Y x ∈ y.trace := by
    rintro x ⟨hx, hn⟩
    obtain ⟨p, hp, hs, hu⟩ := interval_exists hc hx hn
    refine hYy (diskOf hp hs) ?_
    rw [in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)
  have hsub : (pastedPath hc hY).trace ⊆ y.trace := by
    rw [pasted_trace]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := gaps_dense finite_empty hc hm hx
    have h2 := ((paste_cont hc hY) x hx).mono (sdiff_subset (t := contacts σ c))
    have h3 : pasteRun hc Y '' (unitInterval \ contacts σ c) ⊆ y.trace := image_subset_iff.2 hin
    exact (N9_8.isClosed_trace y).closure_subset (closure_mono h3 (h2.mem_closure_image h1))
  obtain ⟨h0, h1, -⟩ := pasted_chord hc hY
  have e0 : (pastedPath hc hY).start = y.start := h0.trans hy.2.1.symm
  have e1 : (pastedPath hc hY).finish = y.finish := h1.trans hy.2.2.1.symm
  have f0 : y.firstTime {y.start} = 0 := N14_1.firstTime_start rfl
  have f1 : y.firstTime {y.finish} = 1 := N14_1.firstTime_finish hy.1 rfl
  have hb := N3_2.between_simple hy.1 (pasted_simple hc hY) hsub (by
    rw [e0, e1]
    exact ⟨N9_8.run_mem_trace y 0, N9_8.run_mem_trace y 1, by rw [f0, f1]; exact zero_le_one⟩)
  have e : y = pastedPath hc hY := by
    rw [← hb, e0, e1]
    exact (N14_1.between_chord hy.1 rfl rfl).symm
  rw [e]
  exact pasted hc hY finite_empty hm

/-- Almost sure pasting along the fibers gives almost sure pasting for the joint law. -/
theorem ae_reads {k : ℝ} (hk : ordinary k) {w₁ w₂ : Word} (h1 : w₁.legal) {b : ℝ}
    {κ : ProbabilityTheory.Kernel Curve Curve} [ProbabilityTheory.IsMarkovKernel κ]
    (h : ∀ᵐ c ∂chordal k w₁, HolderLaw k w₂ σ b c (κ c)) :
    ∀ᵐ x ∂(chordal k w₁ ⊗ₘ κ), x ∈ Reads σ := by
  have := StageLaw.isProbabilityMeasure_chordal hk.1 h1.1
  refine (Measure.ae_compProd_iff (p := fun x => x ∈ Reads σ) (measurableSet_reads σ)).2 ?_
  filter_upwards [h, ae_ready hk h1 σ] with c hc hr
  exact hc.2.1.mono fun y hy => reads_of_pasted hr.1 hr.2 hy

end

end IGBlueprint.Lib.N5_3Fin
