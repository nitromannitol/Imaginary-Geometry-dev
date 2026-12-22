import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_CursorFacts
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.Lib.N9_3_Connector

/-! 9.3/32. One pass hits the ball with small probability. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem PassBound {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hu : ∀ᵐ ω ∂P, (F ω).data.valid) (hf : Pass.fresh P k prior F)
    {n : ℕ} {B C a : ℝ} (hb : ∀ᵐ ω ∂P, (F ω).data.bounded n B)
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {v r : ℝ} {x : ℂ} (hv : 0 < v) (hvr : v < r/4)
    {D : Set X} (hD : MeasurableSet D) {f : X → SphereMap} (hm : Measurable f)
    (hchart : ∀ᵐ ω ∂P, prior ω ∈ D → ∃ U : Region,
      Extended (f (prior ω)) half U ∧ U ⊆ half ∧ pt x ∉ U ∧
      Disjoint (pt '' Metric.ball x r) (f (prior ω) '' closure s.physicalRay)) :
    P {ω | prior ω ∈ D ∧
      ((((F ω).arc.map (f (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty)} ≤
      ENNReal.ofReal (((n:ℝ)+1) * C * (v/r)^a) := by
  have hfacts := CursorFacts hk s hFk hFs hu hf
  have h1 := fun j => OneLaunch hk s hFk hFs hu hf hb hC ha hstrip hv hvr hD hm hchart j
  set E : ℕ → Set Ω := fun j =>
    {ω | prior ω ∈ D ∧ ((F ω).cursor j).done = false ∧ ((F ω).cursor j).w.ready ∧
      ((((sampleStage (k,((F ω).cursor j).w,((F ω).cursor j).h)).path.map
        (f (prior ω) ∘ ((F ω).cursor j).chart)).finiteTrace ∩ Metric.ball x v).Nonempty)} with hEd
  have hincl : {ω | prior ω ∈ D ∧
      ((((F ω).arc.map (f (prior ω))).finiteTrace ∩ Metric.ball x v).Nonempty)}
      ≤ᵐ[P] ⋃ j ∈ Finset.range (n+1), E j := by
    filter_upwards [hfacts, hb, hchart] with ω hω hbω hch
    rintro ⟨hD', hit⟩
    by_contra hno
    have hno' : ∀ j, j < n+1 → ω ∉ E j := fun j hj h =>
      hno (mem_biUnion (Finset.mem_range.2 hj) h)
    have hdone : ((F ω).cursor (n+1)).done = true := by
      by_contra h
      have h2 := (hω (n+1)).2.1 (Bool.eq_false_iff.2 h)
      have h3 := hbω.1
      omega
    have hlen : (F ω).length ≤ n+1 := Nat.sInf_le hdone
    obtain ⟨U, hU, _, _, hdisj⟩ := hch hD'
    have hcl : closure s.physicalRay ⊆ closure half :=
      closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact N4_5J.realPt_mem_closure y)
        isClosed_closure
    have havoid : ∀ q ∈ closure s.physicalRay, f (prior ω) q ∉ pt '' Metric.ball x v :=
      fun q hq h => Set.disjoint_left.1 hdisj
        (image_mono (Metric.ball_subset_ball (by linarith)) h) ⟨q, hq, rfl⟩
    have claim : ∀ m, m ≤ (F ω).length → ∀ q ∈ ((F ω).cursor m).past.trace,
        f (prior ω) q ∉ pt '' Metric.ball x v := by
      intro m
      induction m with
      | zero =>
        intro _ q hq
        have e : q = pt 0 := by
          obtain ⟨t, _, rfl⟩ := hq
          show (Curve.const (pt 0)).run t = pt 0
          rw [N7_3Base.curve_const_run]
        rw [e]
        exact havoid _ (pt_zero_mem_closure_ray s)
      | succ m ih =>
        intro hm1 q hq
        have hm' : m < (F ω).length := hm1
        have ih' := ih hm'.le
        have hd : ((F ω).cursor m).done = false := by
          refine Bool.eq_false_iff.2 fun h => ?_
          exact absurd (Nat.sInf_le (show m ∈ {n | ((F ω).cursor n).done = true} from h))
            (not_le.2 hm')
        have hstep : (F ω).cursor (m+1) = ((F ω).cursor m).step (F ω).k (F ω).side :=
          Function.iterate_succ_apply' _ _ _
        rw [hFk ω, hFs ω] at hstep
        rw [hstep] at hq
        have hg := (hω m).1
        by_cases hr : ((F ω).cursor m).w.ready
        swap
        · rcases Connector hg hd hr hq with h | h
          · exact ih' q h
          · exact havoid q h
        have hact := (hω m).2.2 hd hr
        set b := sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h) with hbd
        have hgen : b.generated := hact.1
        have hbin := N7_3Geometry.path_in_closure_half hgen
        obtain ⟨y, α, _, hc, _⟩ := hg.chart_spec hd
        have hmap := (OpenImage hg hd).2.1
        have hpast : (((F ω).cursor m).step k s).past
            = ((F ω).cursor m).past.join (b.path.map ((F ω).cursor m).chart) := by
          simp only [Cursor.step, hd, hr, Bool.false_eq_true, ↓reduceIte, Cursor.activeStep, ← hbd]
          split_ifs <;> rfl
        have hfin : ((F ω).cursor m).past.finish = ((F ω).cursor m).chart (pt 0) := by
          have := hg.finish_eq
          rwa [hd] at this
        have hstart : b.path.start = pt 0 := by
          rw [N4_3Start.path_start hgen]; simp [realPt]
        rw [hpast, N7_3Pocket.trace_join (by rw [start_mapOn hbin hc, hstart, hfin]),
          trace_mapOn hbin hc] at hq
        rcases hq with h | ⟨p, hp, rfl⟩
        · exact ih' q h
        intro hhit
        obtain ⟨z, hz, hze⟩ := hhit
        refine hno' m (by omega) ⟨hD', hd, hr, z, ?_, hz⟩
        show pt z ∈ (b.path.map (f (prior ω) ∘ ((F ω).cursor m).chart)).trace
        rw [trace_mapOn hbin (hU.2.comp hc hmap)]
        exact ⟨p, hp, hze.symm⟩
    obtain ⟨z, hz, hzb⟩ := hit
    have hin : ((F ω).arc).trace ⊆ closure half := (hω (F ω).length).1.piece.in_cl
    change pt z ∈ ((F ω).arc.map (f (prior ω))).trace at hz
    rw [trace_mapOn hin hU.2] at hz
    obtain ⟨q, hq, hqe⟩ := hz
    exact claim _ le_rfl q hq ⟨z, hzb, hqe.symm⟩
  refine (measure_mono_ae hincl).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (C * (v/r)^a)) fun j _ => h1 j).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (show (0:ℝ) ≤ (n:ℝ)+1 by positivity),
    show (n:ℝ)+1 = ((n+1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]

end IGBlueprint.Lib.N9_3
