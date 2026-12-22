import IGBlueprint.Lib.N42_1Fin

/-!
# Node 47.2, the slit: measurability of a run from a random start

`mo_step` and `mild_launch` are `MO.step` and `null_launch` of node 42.1 (same proofs), where the boundary data are not fixed:
only the continuity of the chart and the order of the word are used (`Mild`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N42_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- What the measurability of a step needs from the state. -/
def Mild (c : Outward) : Prop :=
  c.state.done = false → ContinuousOn c.state.chart (closure half) ∧ c.state.w.ordered

theorem mild_of {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward} (h : St k b u c) : Mild c := fun hd =>
  ⟨(h.live hd).1.geo.cont, (h.live hd).1.ord⟩

variable {Ω : Type} [MeasurableSpace Ω] {Q Q' : Measure Ω} {c c' : Ω → Outward} {k : ℝ}
  {u : BoundaryPlan} {i : BoundaryTurn}

theorem mo_flow_fin (hk : flowing k) (h : MO c Q) (hi : i.valid)
    (hs : ∀ᵐ ω ∂Q, Mild (c ω) ∧ (c ω).state.done = false ∧
      StrandOK k ((c ω).state.turn k i.θ) ((c ω).state.strand k i.θ) ∧ ftime (c ω) k i < ⊤) :
    MO (fun ω => (c ω).flow k i) Q := by
  have hd : ∀ᵐ ω ∂Q, (c ω).state.done = false := hs.mono fun _ h => h.2.1
  have hg := hs.mono fun _ h => h.2.2.1
  have ha := aem_strand (k := k) h hd i
  have hv := aem_turn (k := k) h i
  have ht : AEMeasurable (fun ω => (ftime (c ω) k i).toNNReal) Q := (aem_ftime h hd hi).ennreal_toNNReal
  have hT := aem_test hi h.log ha
  have hL := aem_life ha
  have htl : ∀ᵐ ω ∂Q, ((ftime (c ω) k i).toNNReal : ℝ≥0∞) ≤ ((c ω).state.strand k i.θ).life := by
    filter_upwards [hs] with ω h1
    rw [ENNReal.coe_toNNReal h1.2.2.2.ne]
    exact min_le_right _ _
  have ho : ∀ᵐ ω ∂Q, ((c ω).state.turn k i.θ).ordered := by
    filter_upwards [hs] with ω h1
    exact turnW_ordered (h1.1 h1.2.1).2 _
  have hcont : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half) := by
    filter_upwards [hs] with ω h1
    exact (h1.1 h1.2.1).1
  have hpiece : ∀ᵐ ω ∂Q, Geo (((c ω).state.strand k i.θ).zipChart (ftime (c ω) k i).toNNReal)
      (((c ω).state.strand k i.θ).segment (ftime (c ω) k i).toNNReal) := by
    filter_upwards [hg, ho, htl] with ω h1 h2 h3
    exact (h1.reg.pieceAll hk h2 h1.pos h3).geo
  refine MO.congr ?_ (hs.mono fun ω h1 => (N42_1Fin.flow_fin h1.2.2.2).symm)
  refine ⟨?_, aem_bump h.idx hT hL, aemeasurable_const, aemeasurable_const, meas_reword ha hg ht hv, ?_,
    fun p hp => ?_, ?_⟩
  · refine aem_snoc h.log (aem_event ?_ aemeasurable_const (aem_ftime h hd hi) (aem_le hL hT) (aem_le hT hL))
    exact (measurable_some₁ measurable_id).comp_aemeasurable (aem_cut ha hg hi h.log)
  · exact aem_join h.past (aemeasurable_mapCurve hcont h.chart (meas_segment ha hg ht)
      (hpiece.mono fun ω h1 => h1.sub))
  · exact aemeasurable_at isClosed_closure.measurableSet hcont h.chart (meas_zip hk ha hg ho ht htl hp)
      (hpiece.mono fun ω h1 => h1.maps hp)
  · exact meas_active ha hg ht (aem_field h hd)

theorem mo_flow_top (h : MO c Q) (hi : i.valid)
    (hs : ∀ᵐ ω ∂Q, Mild (c ω) ∧ (c ω).state.done = false ∧
      StrandOK k ((c ω).state.turn k i.θ) ((c ω).state.strand k i.θ) ∧ ftime (c ω) k i = ⊤) :
    MO (fun ω => (c ω).flow k i) Q := by
  have hd : ∀ᵐ ω ∂Q, (c ω).state.done = false := hs.mono fun _ h => h.2.1
  have hg := hs.mono fun _ h => h.2.2.1
  have ha := aem_strand (k := k) h hd i
  have hT := aem_test hi h.log ha
  have hL := aem_life ha
  have hcont : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half) := by
    filter_upwards [hs] with ω h1
    exact (h1.1 h1.2.1).1
  refine MO.congr ?_ (hs.mono fun ω h1 => (N42_1Fin.flow_top h1.2.2.2).symm)
  refine ⟨?_, aem_bump h.idx hT hL, aemeasurable_const, aemeasurable_const, h.w, ?_, h.chart, ?_⟩
  · refine aem_snoc h.log (aem_event ?_ aemeasurable_const (aem_ftime h hd hi) (aem_le hL hT) (aem_le hT hL))
    exact (measurable_some₁ measurable_id).comp_aemeasurable (aem_cut ha hg hi h.log)
  · exact aem_join h.past (aemeasurable_mapCurve hcont h.chart (meas_path ha hg)
      (hg.mono fun ω h1 => N4_1.trace_path_subset h1.reg.gen))
  · exact aemeasurable_const

theorem mo_walk_fin (h : MO c Q) (hi : i.valid)
    (hs : ∀ᵐ ω ∂Q, Mild (c ω) ∧ (c ω).state.done = false ∧ wtime (c ω) k i < ⊤) :
    MO (fun ω => (c ω).goAlong k i) Q := by
  have hd : ∀ᵐ ω ∂Q, (c ω).state.done = false := hs.mono fun _ h => h.2.1
  have hv := aem_turn (k := k) h i
  have hy := aem_wend (k := k) hi h
  have hcont : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half) := by
    filter_upwards [hs] with ω h1
    exact (h1.1 h1.2.1).1
  refine MO.congr ?_ (hs.mono fun ω h1 => (N42_1Fin.walk_fin h1.2.2).symm)
  refine ⟨?_, aem_bump h.idx (aem_walk hi h) (aem_vertex h i), aemeasurable_const, aemeasurable_const, ?_, ?_,
    fun p hp => ?_, ?_⟩
  · refine aem_snoc h.log (aem_event aemeasurable_const ?_ (aem_wtime hi h)
      (aem_le (aem_vertex h i) (aem_walk hi h)) (aem_le (aem_walk hi h) (aem_vertex h i)))
    exact (measurable_some₁ measurable_id).comp_aemeasurable (aem_side h i)
  · have h1 : Measurable fun p : Word × ℝ => p.1.atNewRoot k p.2 :=
      measurable_atNewRoot measurable_fst k measurable_snd
    have h2 := h1.comp_aemeasurable (hv.prodMk hy)
    exact h2
  · refine aem_join h.past (aemeasurable_mapCurve hcont h.chart (meas_line hy) (Eventually.of_forall fun ω => ?_))
    rw [linePiece_trace wend_nonneg]
    rintro _ ⟨x, -, rfl⟩
    exact realPt_mem x
  · exact aemeasurable_at isClosed_closure.measurableSet hcont h.chart
      ((measurable_translate_pt p).comp_aemeasurable hy)
      (Eventually.of_forall fun ω => (geo_translate (wend_nonneg (c := c ω) (k := k) (i := i))).maps hp)
  · exact meas_translate hy (aem_field h hd)

theorem mo_walk_top (h : MO c Q) (hi : i.valid)
    (hs : ∀ᵐ ω ∂Q, Mild (c ω) ∧ (c ω).state.done = false ∧ wtime (c ω) k i = ⊤) :
    MO (fun ω => (c ω).goAlong k i) Q := by
  have hcont : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half) := by
    filter_upwards [hs] with ω h1
    exact (h1.1 h1.2.1).1
  refine MO.congr ?_ (hs.mono fun ω h1 => (N42_1Fin.walk_top h1.2.2).symm)
  refine ⟨?_, aem_bump h.idx (aem_walk hi h) (aem_vertex h i), aemeasurable_const, aemeasurable_const, h.w, ?_,
    h.chart, aemeasurable_const⟩
  · refine aem_snoc h.log (aem_event aemeasurable_const ?_ (aem_wtime hi h)
      (aem_le (aem_vertex h i) (aem_walk hi h)) (aem_le (aem_walk hi h) (aem_vertex h i)))
    exact (measurable_some₁ measurable_id).comp_aemeasurable (aem_side h i)
  · have h1 : Measurable fun s : Side => alongRay s := fun _ _ => trivial
    refine aem_join h.past (aemeasurable_mapCurve hcont h.chart (h1.comp_aemeasurable (aem_side h i))
      (Eventually.of_forall fun ω => ?_))
    rw [alongRay_trace]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact realPt_mem x

theorem mo_step (hk : flowing k) (hu : ∀ i ∈ u, i.valid) (h : MO c Q) (hs : ∀ᵐ ω ∂Q, Mild (c ω))
    (hl : ∀ᵐ ω ∂Q, N42_1Fin.Launch k u (c ω)) : MO (fun ω => (c ω).step k u) Q := by
  refine MO.cases (fun ω => ((c ω).state.done, (c ω).index)) fun j => ?_
  have hj := ae_case (h.done.prodMk h.idx) j
  set Q₁ := Q.restrict {ω | ((c ω).state.done, (c ω).index) = j}
  have hac : Q₁ ≪ Q := Measure.restrict_le_self.absolutelyContinuous
  have h₁ := h.mono hac
  have hs₁ := hac.ae_le hs
  have hl₁ := hac.ae_le hl
  by_cases he : j.1 = true ∨ u.length ≤ j.2
  · refine h₁.congr (hj.mono fun ω h2 => (step_ended ?_).symm)
    subst h2
    exact he
  push Not at he
  obtain ⟨hd, hlt⟩ := he
  have hd' : j.1 = false := by simpa using hd
  set i := u[j.2] with hi
  have hiu : i ∈ u := List.getElem_mem hlt
  have hv := hu i hiu
  have hj' : ∀ᵐ ω ∂Q₁, (c ω).state.done = false ∧ ¬ (c ω).ended u ∧ u[(c ω).index]? = some i := by
    filter_upwards [hj] with ω h2
    have h3 : (c ω).state.done = false := (congrArg Prod.fst h2).trans hd'
    have h4 : (c ω).index = j.2 := congrArg Prod.snd h2
    refine ⟨h3, fun h5 => ?_, by rw [h4]; exact List.getElem?_eq_getElem hlt⟩
    rcases h5 with h5 | h5
    · rw [h3] at h5
      exact Bool.false_ne_true h5
    · rw [h4] at h5
      exact absurd h5 (not_le.2 hlt)
  refine MO.cases (fun ω => decide ((c ω).state.turn k i.θ).ready) fun r => ?_
  have hr := ae_case (aem_ready (k := k) h₁ i) r
  set Q₂ := Q₁.restrict {ω | decide ((c ω).state.turn k i.θ).ready = r}
  have hac₂ : Q₂ ≪ Q₁ := Measure.restrict_le_self.absolutelyContinuous
  have h₂ := h₁.mono hac₂
  have hs₂ := hac₂.ae_le hs₁
  have hl₂ := hac₂.ae_le hl₁
  have hj₂ := hac₂.ae_le hj'
  cases r with
  | true =>
    have hg : ∀ᵐ ω ∂Q₂, Good k ((c ω).state.turn k i.θ) ((c ω).state.strand k i.θ) ∧
        (c ω).step k u = (c ω).flow k i := by
      filter_upwards [hr, hl₂, hj₂] with ω h3 h4 h5
      have h6 : (c ω).state.runs k i.θ := ⟨h5.1, of_decide_eq_true h3⟩
      exact ⟨h4 i h5.2.2 h6, step_flow h5.2.1 h5.2.2 h6⟩
    refine MO.congr ?_ (hg.mono fun ω h3 => h3.2.symm)
    have hf := aem_fin (aem_ftime (k := k) h₂ (by filter_upwards [hj₂] with ω h3; exact h3.1) hv)
    refine MO.cases (fun ω => decide (ftime (c ω) k i < ⊤)) fun t => ?_
    have ht := ae_case hf t
    have hac₃ : Q₂.restrict {ω | decide (ftime (c ω) k i < ⊤) = t} ≪ Q₂ :=
      Measure.restrict_le_self.absolutelyContinuous
    cases t with
    | true =>
      refine mo_flow_fin hk (h₂.mono hac₃) hv ?_
      filter_upwards [ht, hac₃.ae_le hs₂, hac₃.ae_le hj₂, hac₃.ae_le hg] with ω h3 h4 h5 h6
      exact ⟨h4, h5.1, h6.1.ok, of_decide_eq_true h3⟩
    | false =>
      refine mo_flow_top (h₂.mono hac₃) hv ?_
      filter_upwards [ht, hac₃.ae_le hs₂, hac₃.ae_le hj₂, hac₃.ae_le hg] with ω h3 h4 h5 h6
      exact ⟨h4, h5.1, h6.1.ok, not_lt_top_iff.1 (of_decide_eq_false h3)⟩
  | false =>
    have hg : ∀ᵐ ω ∂Q₂, (c ω).step k u = (c ω).goAlong k i := by
      filter_upwards [hr, hj₂] with ω h3 h5
      exact step_walk h5.2.1 h5.2.2 fun h6 => of_decide_eq_false h3 h6.2
    refine MO.congr ?_ (hg.mono fun ω h3 => h3.symm)
    have hf := aem_fin (aem_wtime (k := k) hv h₂)
    refine MO.cases (fun ω => decide (wtime (c ω) k i < ⊤)) fun t => ?_
    have ht := ae_case hf t
    have hac₃ : Q₂.restrict {ω | decide (wtime (c ω) k i < ⊤) = t} ≪ Q₂ :=
      Measure.restrict_le_self.absolutelyContinuous
    cases t with
    | true =>
      refine mo_walk_fin (h₂.mono hac₃) hv ?_
      filter_upwards [ht, hac₃.ae_le hs₂, hac₃.ae_le hj₂] with ω h3 h4 h5
      exact ⟨h4, h5.1, of_decide_eq_true h3⟩
    | false =>
      refine mo_walk_top (h₂.mono hac₃) hv ?_
      filter_upwards [ht, hac₃.ae_le hs₂, hac₃.ae_le hj₂] with ω h3 h4 h5
      exact ⟨h4, h5.1, not_lt_top_iff.1 (of_decide_eq_false h3)⟩

theorem mild_launch [StandardBorelSpace Ω] [IsFiniteMeasure Q] (h : MO c Q) (hs : ∀ᵐ ω ∂Q, Mild (c ω)) :
    NullMeasurableSet {ω | N42_1Fin.Launch k u (c ω)} Q := by
  have key : AEMeasurable (fun ω => decide (N42_1Fin.Launch k u (c ω))) Q := by
    refine aem_turns (k := k) (u := u) (x := true) h (Eventually.of_forall fun ω h1 => ?_)
      fun i hi Q' hQ h1 => ?_
    · refine decide_eq_true fun i hidx hr => ?_
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [hr.1] at h1
          exact absurd h1 Bool.false_ne_true
        · rw [List.getElem?_eq_none h1] at hidx
          exact absurd hidx (by simp)
      · exact absurd hr.2 (h1 i hidx)
    · have h2 := h.mono hQ.absolutelyContinuous
      have ha := aem_strand (k := k) h2 (h1.mono fun ω h => h.1) i
      have hv := aem_turn (k := k) h2 i
      have : IsFiniteMeasure Q' := isFiniteMeasure_of_le Q hQ
      refine (aem_decide (nullMeasurableSet_good Q' k hv.measurable_mk ha.measurable_mk)).congr ?_
      filter_upwards [h1, hQ.absolutelyContinuous.ae_le hs, ha.ae_eq_mk, hv.ae_eq_mk] with ω h3 h4 h5 h6
      refine decide_eq_decide.2 ?_
      rw [← h5, ← h6]
      constructor
      · rintro ⟨-, h7⟩ j hj hr
        rw [h3.2.2.1] at hj
        obtain rfl := Option.some_injective _ hj
        exact h7
      · intro h7
        exact ⟨turnW_ordered (h4 h3.1).2 _, h7 i h3.2.2.1 ⟨h3.1, h3.2.2.2⟩⟩
  have h1 := key.nullMeasurableSet_preimage (measurableSet_singleton true)
  have h2 : (fun ω => decide (N42_1Fin.Launch k u (c ω))) ⁻¹' {true} = {ω | N42_1Fin.Launch k u (c ω)} := by
    ext ω
    simp
  rwa [h2] at h1

end IGBlueprint.Lib.N47_2Fin
