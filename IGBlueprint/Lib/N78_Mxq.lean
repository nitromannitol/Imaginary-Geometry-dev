import IGBlueprint.Lib.N78_MufWrd
import IGBlueprint.Lib.N78_1FinHdt
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N64_2FinTai
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N78_MwdTal
import IGBlueprint.Lib.N14_1RecordRead

/-!
# Node 78.1: `cx_split`

The statement of the other group (`78.1/CxSplit.lean`, commit f88381655872), exact words. On success the moving line passes the entry of the terminal chamber
(`N78_2Passes.passes`), so it is its part up to the first visit of the entry joined with the rest. The first visit of a moving point is measurable.
`crossing_ae`: the clauses of the cut hold for almost every trial of the law on success, with no measurability asked of them (`success_reader`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- A nonconstant curve is cut at the first visit of one of its points. -/
theorem cut_at {C : Curve} {z : Sph} (hz : z ∈ C.trace) (hne : C.start ≠ C.finish) :
    C.after (C.through {z}) = C.part (C.firstTime {z}) 1 ∧ C = (C.through {z}).join (C.after (C.through {z})) ∧
      (C.through {z}).finish = z ∧ (C.after (C.through {z})).start = z := by
  obtain ⟨h1, h2, -⟩ := N78_Mwd.firstTime_spec hz
  have h3 : C.after (C.through {z}) = C.part (C.firstTime {z}) 1 := N1_1.after_part C h1 (N1_1.Lc_pos_of_ne hne)
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [h3]; exact (N64_2Fin.join_cut C h1).symm
  · exact (N1_1J.part_finish C 0 _).trans h2
  · rw [h3]; exact (N1_1J.part_start C _ 1).trans h2

/-- The ends of a crossing path are different. -/
theorem crossing_ne {I : AnnularCut} (hI : I.marked) {B : DirectedPair} (h : I.ordered B) (i : Bool) : (pr B i).start ≠ (pr B i).finish := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have h1 : (pr B i).start = I.start i ∧ (pr B i).finish ∈ I.oneEdge := by
    cases i
    · exact ⟨(h.1 false).2.1, (h.1 false).2.2.1⟩
    · exact ⟨(h.1 true).2.1, (h.1 true).2.2.1⟩
  obtain ⟨h2, w, hw, h3⟩ := h1
  intro e
  rw [h2, ← h3] at e
  have h4 := congrArg Complex.re (OnePoint.coe_injective e)
  rw [show w.re = I.modulus from hw] at h4
  cases i <;> simp at h4 <;> linarith

theorem fields : Measurable fun x : OuterTrial => (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _

/-- The cut and its crossing pair, for almost every trial of the law on success. -/
theorem crossing_ae {p : PairParameters} {P J : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (hJ : J = P) {e : Exp} (S : Source p J e)
    {δ : Decor} {u D : ℝ} (htr : AEMeasurable (S.trial δ u D) S.μ) :
    ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.marked ∧ x.data.separated ∧ x.data.crossing x.crossing := by
  have ma : Measurable fun x : OuterTrial => (x.data, x.crossing) := fields.snd.fst.prodMk fields.snd.snd.snd.fst
  obtain ⟨_, _, _, hq⟩ := success_reader S htr (a := fun x => (x.data, x.crossing)) (k := fun _ => ()) ma measurable_const
    (c := (Prod.map encodeCut id : AnnularCut × (Curve × Curve) → CutCode × (Curve × Curve))) code_curve.1 code_curve.2
    (won_ae hp hP hJ S δ u D) fun _ _ _ _ _ => rfl
  exact ae_of_ae_map ma.aemeasurable (hq (fun z _ => z.1.marked ∧ z.1.separated ∧ z.1.crossing z.2) fun t ht => ⟨ht.marked, ht.separated, ht.cross.1⟩)

theorem split_words : (Measurable fun q : Curve × Sph => q.1.through {q.2}) ∧ Measurable fun q : Curve × Sph => q.1.part (q.1.firstTime {q.2}) 1 := by
  have h := N14_1.measurable_firstTime_point
  have h1 : Measurable fun q : Curve × Sph => ((q.1, (0 : ℝ), q.1.firstTime {q.2}) : Curve × ℝ × ℝ) := measurable_fst.prodMk (measurable_const.prodMk h)
  have h2 : Measurable fun q : Curve × Sph => ((q.1, q.1.firstTime {q.2}, (1 : ℝ)) : Curve × ℝ × ℝ) := measurable_fst.prodMk (h.prodMk measurable_const)
  have h3 := CurveMeas.measurable_part.comp h1
  have h4 := CurveMeas.measurable_part.comp h2
  constructor
  · simpa only [Function.comp_def, Curve.through] using h3
  · simpa only [Function.comp_def] using h4

/-- A random nonconstant curve is cut at the first visit of a random point of it. -/
theorem split_meas {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} {C : Ω → Curve} {z : Ω → Sph} (hC : AEMeasurable C σ) (hz : AEMeasurable z σ)
    (h : ∀ᵐ x ∂σ, z x ∈ (C x).trace ∧ (C x).start ≠ (C x).finish) :
    AEMeasurable (fun x => (C x).through {z x}) σ ∧ AEMeasurable (fun x => (C x).after ((C x).through {z x})) σ := by
  have hq : AEMeasurable (fun x => (C x, z x)) σ := hC.prodMk hz
  have m0 := split_words.1.comp_aemeasurable hq
  have m1 := split_words.2.comp_aemeasurable hq
  simp only [Function.comp_def] at m0 m1
  refine ⟨m0, m1.congr ?_⟩
  filter_upwards [h] with x hx
  exact (cut_at hx.1 hx.2).1.symm

theorem meas_pr (i : Bool) : Measurable fun x : OuterTrial => pr x.crossing i := by
  cases i
  · exact fields.snd.snd.snd.fst.fst
  · exact fields.snd.snd.snd.fst.snd

/-- The moving line of a good trial passes the entry and lands. -/
theorem pass_land {p : PairParameters} {j : Bool} {x : OuterTrial} {t : Sph × Measure Curve} (h1 : x.data.marked) (h2 : x.data.separated)
    (h3 : x.data.crossing x.crossing) (h : TermDraw p j (cxW j x) t) :
    t.1 ∈ (cxC j x).trace ∧ (cxC j x).start ≠ (cxC j x).finish ∧ cxC j x ∈ cxLands j (cxW j x) := by
  obtain ⟨D₀, hD, hl, e, -⟩ := h
  refine ⟨?_, crossing_ne h1 h3.1 _, ?_⟩
  · rw [e]
    exact (PassesProof.passes x.data h1 h2 (pr x.crossing j) (cxC j x) (!j) (by cases j <;> exact h3.1) D₀ hD hl).1
  · cases j
    · exact h3.2.2
    · exact h3.2.1

/-- `cx_split` for a measure on trials. -/
theorem split_of {p : PairParameters} {j : Bool} {σ : Measure OuterTrial}
    (hc : ∀ᵐ x ∂σ, x.data.marked ∧ x.data.separated ∧ x.data.crossing x.crossing) (hT : CxTermOK p j σ) : CxSplitOK p j σ := by
  obtain ⟨hz, -, hT⟩ := hT
  have mW : Measurable (cxW j) := fields.snd.fst.prodMk (meas_pr j)
  have mC : Measurable (cxC j) := meas_pr (!j)
  have key : ∀ᵐ x ∂σ, (cxTerm p j (cxW j x)).1 ∈ (cxC j x).trace ∧ (cxC j x).start ≠ (cxC j x).finish ∧ cxC j x ∈ cxLands j (cxW j x) := by
    filter_upwards [hc, ae_of_ae_map mW.aemeasurable hT] with x hx hy
    exact pass_land hx.1 hx.2.1 hx.2.2 hy.1
  obtain ⟨m1, m2⟩ := split_meas mC.aemeasurable (hz.comp_aemeasurable mW.aemeasurable) (key.mono fun x h => ⟨h.1, h.2.1⟩)
  refine ⟨m1, m2, key.mono fun x hx => ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := cut_at hx.1 hx.2.1
  exact ⟨h1, h2, h3, hx.2.2⟩

end IGBlueprint.Lib.N78_Mxq

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N78_Mxq
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`cx_split`.** -/
theorem cx_split (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) :
    CxSplitOK p j (onSuccess (S.R δ u D)) := by
  exact split_of (crossing_ae hp hP hJ S htr) hT

end IGBlueprint.E3
