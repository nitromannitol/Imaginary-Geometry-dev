import IGBlueprint.Windows
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.PathMeasurable

/-! # Node 4.1: joint equivalence transfers the graph identity

IG.tex line 1504: "Joint equivalence transfers this graph identity." If the two experiments of a
nest have equivalent laws and a measurable `G` satisfies `A.agreement`, then `G` satisfies
`B.agreement` too, as soon as both observations are a.e. measurable
(`agreement_transfer`). Both clauses of `agreement` are a.e. statements about measurable sets of
the pair (segment, middle field): the graph of `G`, and its translates on trace avoidance
(`measurableSet_disjoint_finiteTrace`). -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem trace_eq_closure (c : Curve) : c.trace = closure (range fun q : ℚ => c.run q) := by
  ext y
  constructor
  · rintro ⟨u, -, rfl⟩
    have h := (N17_2Window.continuous_run c).range_subset_closure_image_dense
      (Rat.denseRange_cast (𝕜 := ℝ))
    rw [← range_comp] at h
    exact h ⟨u, rfl⟩
  · intro h
    refine closure_minimal ?_ (N9_8.isClosed_trace c) h
    rintro _ ⟨q, rfl⟩
    exact N9_8.run_mem_trace c q

theorem isCompact_trace (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

/-- Avoiding a nonempty compact set of the sphere, read on rational times. -/
theorem disjoint_trace_iff {C : Set Sph} (hC : IsCompact C) (hne : C.Nonempty) (c : Curve) :
    Disjoint c.trace C ↔ ∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C := by
  constructor
  · intro hd
    have hpos : ∀ y ∈ c.trace, 0 < infDist y C := fun y hy =>
      (hC.isClosed.notMem_iff_infDist_pos hne).1 fun hyC => hd.ne_of_mem hy hyC rfl
    obtain ⟨y0, hy0, hmin⟩ := (isCompact_trace c).exists_isMinOn
      ⟨c.run 0, N9_8.run_mem_trace c 0⟩ (continuous_infDist_pt C).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos y0 hy0)
    exact ⟨n, fun q => hn.le.trans (hmin (N9_8.run_mem_trace c q))⟩
  · rintro ⟨n, hn⟩
    rw [Set.disjoint_left]
    intro y hy hyC
    have hle : ∀ y ∈ c.trace, 1 / ((n : ℝ) + 1) ≤ infDist y C := by
      rw [trace_eq_closure]
      refine fun y hy => (isClosed_le continuous_const (continuous_infDist_pt C)).closure_subset_iff.2
        ?_ hy
      rintro _ ⟨q, rfl⟩
      exact hn q
    have h0 := infDist_zero_of_mem hyC
    have h1 := hle y hy
    rw [h0] at h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem measurableSet_disjoint_trace {C : Set Sph} (hC : IsCompact C) :
    MeasurableSet {c : Curve | Disjoint c.trace C} := by
  rcases C.eq_empty_or_nonempty with h | hne
  · subst h; simp
  · have e : {c : Curve | Disjoint c.trace C} =
        ⋃ n : ℕ, ⋂ q : ℚ, {c : Curve | 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C} := by
      ext c
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
      exact disjoint_trace_iff hC hne c
    rw [e]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
      measurableSet_le measurable_const
        ((continuous_infDist_pt C).measurable.comp (N1_1.measurable_run _))

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

/-- **Avoiding a closed set of the plane is a measurable property of a curve.** -/
theorem measurableSet_disjoint_finiteTrace {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet {c : Curve | Disjoint c.finiteTrace K} := by
  have e : {c : Curve | Disjoint c.finiteTrace K} =
      ⋂ m : ℕ, {c : Curve | Disjoint c.trace (pt '' (K ∩ closedBall 0 m))} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hd m
      rw [Set.disjoint_left]
      rintro y hy ⟨z, ⟨hzK, -⟩, rfl⟩
      exact Set.disjoint_left.1 hd (show z ∈ c.finiteTrace from hy) hzK
    · intro h
      rw [Set.disjoint_left]
      intro z hz hzK
      obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
      exact Set.disjoint_left.1 (h m) hz ⟨z, ⟨hzK, by simpa using hm⟩, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun m => measurableSet_disjoint_trace
    (((isCompact_closedBall (0 : ℂ) (m : ℝ)).inter_left hK).image continuous_pt)

theorem measurable_add_const {U : Window} (k : Fld U) : Measurable fun h : Fld U => h + k :=
  LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).add_const (k φ)

/-- The graph set of the first clause of `agreement`. -/
theorem measurableSet_graph {U : Window} {G : Fld U → Curve} (hG : Measurable G) (k : Fld U) :
    MeasurableSet {p : Curve × Fld U | G (p.2 + k) = p.1} :=
  (measurableSet_diagonal (α := Curve)).preimage
    ((hG.comp ((measurable_add_const k).comp measurable_snd)).prodMk measurable_fst)

/-- A null set of the image law is null for the experiment, when the observation is
a.e. measurable. -/
theorem ae_of_ae_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {f : X → Y} (hf : AEMeasurable f μ) {S : Set Y} (hS : MeasurableSet S)
    (h : ∀ᵐ y ∂μ.map f, y ∈ S) : ∀ᵐ x ∂μ, f x ∈ S :=
  (ae_map_iff hf hS).1 h

theorem ae_map_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {f : X → Y} (hf : AEMeasurable f μ) {S : Set Y} (hS : MeasurableSet S)
    (h : ∀ᵐ x ∂μ, f x ∈ S) : ∀ᵐ y ∂μ.map f, y ∈ S :=
  (ae_map_iff hf hS).2 h

/-- **Joint equivalence transfers the graph identity.** -/
theorem agreement_transfer {N : Nest} {q : ℝ} {A B : Launch} {G : Fld N.middle.inside → Curve}
    (hG : Measurable G) (hE : Equivalent (A.experiment N q) (B.experiment N q))
    (hAm : AEMeasurable (fun x => (A.segment N x.1, A.localField N q x.2)) (paired q A.word))
    (hB : AEMeasurable (fun x => (B.segment N x.1, B.localField N q x.2)) (paired q B.word))
    (hA : A.agreement N q G) : B.agreement N q G := by
  obtain ⟨hA1, hA2⟩ := hA
  -- transport an a.e. property along the two experiments
  have key : ∀ S : Set (Curve × Fld N.middle.inside), MeasurableSet S →
      (∀ᵐ x ∂paired q A.word, (A.segment N x.1, A.localField N q x.2) ∈ S) →
      ∀ᵐ x ∂paired q B.word, (B.segment N x.1, B.localField N q x.2) ∈ S := by
    intro S hS h
    have hA' : ∀ᵐ y ∂A.experiment N q, y ∈ S := ae_map_of_ae hAm hS h
    exact ae_of_ae_map hB hS (hE.2.ae_le hA')
  refine ⟨?_, fun u hu hsu => ?_⟩
  · have hS := measurableSet_graph hG 0
    have h := key _ hS (hA1.mono fun x hx => by simpa using hx)
    exact h.mono fun x hx => by simpa using hx
  · set S : Set (Curve × Fld N.middle.inside) :=
      {p | Disjoint p.1.finiteTrace (tsupport u) → G (p.2 + regular N.middle.inside u) = p.1}
      with hSdef
    have hS : MeasurableSet S := by
      have hD : MeasurableSet (Prod.fst ⁻¹' {c : Curve | Disjoint c.finiteTrace (tsupport u)} :
          Set (Curve × Fld N.middle.inside)) :=
        measurable_fst (measurableSet_disjoint_finiteTrace (isClosed_tsupport u))
      have hS' : S = (Prod.fst ⁻¹' {c : Curve | Disjoint c.finiteTrace (tsupport u)})ᶜ ∪
          {p : Curve × Fld N.middle.inside | G (p.2 + regular N.middle.inside u) = p.1} := by
        ext p
        simp only [hSdef, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [hS']
      exact hD.compl.union (measurableSet_graph hG _)
    exact key S hS (hA2 u hu hsu)

/-- **The launch clause of node 4.1 from its three inputs**: measurable observations, joint
equivalence of the two experiments (driver, mean and noise comparisons) and the one-launch graph
(locality). -/
theorem launch_close {N : Nest} {q : ℝ} {A B : Launch}
    (hAm : AEMeasurable (fun x => (A.segment N x.1, A.localField N q x.2)) (paired q A.word))
    (hBm : AEMeasurable (fun x => (B.segment N x.1, B.localField N q x.2)) (paired q B.word))
    (hE : Equivalent (A.experiment N q) (B.experiment N q))
    (hG : ∃ G, Measurable G ∧ A.agreement N q G) :
    Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G := by
  obtain ⟨G, hGm, hGA⟩ := hG
  exact ⟨hE, G, hGm, hGA, agreement_transfer hGm hE hAm hBm hGA⟩

end IGBlueprint.Lib.N4_1
