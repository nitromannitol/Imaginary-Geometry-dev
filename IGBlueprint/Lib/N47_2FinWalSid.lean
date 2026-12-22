import IGBlueprint.CounterBands
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N17_2Ends
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-!
# Node 47.2, universally measurable sets of curves: the sides

`UM s`: the set `s` is null-measurable for every finite measure. `meets_side`: a curve meets one side of another closed set if
and only if a path in the half-plane leaves it and arrives next to the real ray of this side. `um_side`: so this is an analytic
condition on the two curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

section UM

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Null-measurable for every finite measure. -/
def UM (s : Set X) : Prop := ∀ μ : Measure X, IsFiniteMeasure μ → NullMeasurableSet s μ

theorem UM.of {s : Set X} (h : MeasurableSet s) : UM s := fun _ _ => h.nullMeasurableSet

theorem UM.inter {s t : Set X} (hs : UM s) (ht : UM t) : UM (s ∩ t) := fun μ hμ => (hs μ hμ).inter (ht μ hμ)

theorem UM.compl {s : Set X} (hs : UM s) : UM sᶜ := fun μ hμ => (hs μ hμ).compl

theorem UM.iInter {ι : Type*} [Countable ι] {s : ι → Set X} (h : ∀ i, UM (s i)) : UM (⋂ i, s i) :=
  fun μ hμ => NullMeasurableSet.iInter fun i => h i μ hμ

theorem UM.iUnion {ι : Type*} [Countable ι] {s : ι → Set X} (h : ∀ i, UM (s i)) : UM (⋃ i, s i) :=
  fun μ hμ => NullMeasurableSet.iUnion fun i => h i μ hμ

theorem UM.ex [StandardBorelSpace X] [StandardBorelSpace Y] {S : Set (X × Y)} (hS : MeasurableSet S) :
    UM {a | ∃ b, (a, b) ∈ S} := fun μ _ => nullMeasurableSet_setOf_exists hS μ

theorem UM.all [StandardBorelSpace X] [StandardBorelSpace Y] {S : Set (X × Y)} (hS : MeasurableSet S) :
    UM {a | ∀ b, (a, b) ∈ S} := fun μ _ => nullMeasurableSet_setOf_forall hS μ

theorem UM.pre {s : Set X} (hs : UM s) {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → X} (hf : AEMeasurable f μ) :
    NullMeasurableSet (f ⁻¹' s) μ := by
  obtain ⟨t, -, ht, hts⟩ := (hs (μ.map f) inferInstance).exists_measurable_superset_ae_eq
  refine (hf.nullMeasurableSet_preimage ht).congr ?_
  filter_upwards [ae_of_ae_map hf hts.mem_iff] with ω h1
  exact propext h1

end UM

variable {A : Set ℂ} {x : ℝ}

theorem half_ball_conv (x r : ℝ) : Convex ℝ (Metric.ball (x : ℂ) r ∩ QuantumZipper.H) :=
  (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

/-- Two points next to the real point `x`, off `A`. -/
theorem half_ball_comp {r : ℝ} (hA : Metric.closedBall (x : ℂ) r ∩ A = ∅) {z w : ℂ} (hw : w ∈ Metric.ball (x : ℂ) r ∩ QuantumZipper.H)
    (h : w ∈ connectedComponentIn (QuantumZipper.H \ A) z) :
    Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ connectedComponentIn (QuantumZipper.H \ A) z := by
  have h1 : Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ QuantumZipper.H \ A := fun p hp =>
    ⟨hp.2, fun hpA => (Set.eq_empty_iff_forall_notMem.1 hA) p ⟨Metric.ball_subset_closedBall hp.1, hpA⟩⟩
  rw [connectedComponentIn_eq h]
  exact (half_ball_conv x r).isPreconnected.subset_connectedComponentIn hw h1

theorem mem_ball_up {r : ℝ} (hr : 0 < r) : (x : ℂ) + (r / 2 : ℝ) * Complex.I ∈ Metric.ball (x : ℂ) r ∩ QuantumZipper.H := by
  constructor
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · show 0 < ((x : ℂ) + (r / 2 : ℝ) * Complex.I).im
    simp [hr]

/-- The points off `A` on the side of a real ray `I`. -/
def besides (I : Set ℝ) (A : Set ℂ) : Set ℂ :=
  {z | z ∈ QuantumZipper.H \ A ∧ ∃ x : ℝ, x ∈ I ∧ (x : ℂ) ∉ A ∧ (x : ℂ) ∈ closure (connectedComponentIn (QuantumZipper.H \ A) z)}

theorem right_eq (A : Set ℂ) : rightSideOf A = besides (Ioi 0) A := rfl
theorem left_eq (A : Set ℂ) : leftSideOf A = besides (Iio 0) A := rfl

/-- **A point beside a closed set is joined to the ray.** -/
theorem besides_iff {I : Set ℝ} (hI : IsOpen I) (hA : IsClosed A) {z : ℂ} : z ∈ besides I A ↔
    ∃ x r : ℚ, (x : ℝ) ∈ I ∧ 0 < r ∧ Metric.closedBall ((x : ℝ) : ℂ) r ∩ A = ∅ ∧
      ∃ d : Curve, d.start = pt z ∧ d.finish = pt (((x : ℝ) : ℂ) + ((r : ℝ) / 2 : ℝ) * Complex.I) ∧ d.trace ⊆ half ∧
        Disjoint d.trace (pt '' A) := by
  have hO : IsOpen (QuantumZipper.H \ A) := QuantumZipper.isOpen_H.sdiff hA
  constructor
  · rintro ⟨hz, x, hx, hxA, hxc⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl _ hxA
    obtain ⟨δ, hδ, hI'⟩ := Metric.isOpen_iff.1 hI _ hx
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show 0 < min ρ δ / 2 by positivity)
    have hr0' : (0 : ℝ) < r := hr0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + r by linarith)
    have hqx : dist (q : ℝ) x < r := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hmin1 : min ρ δ ≤ ρ := min_le_left _ _
    have hmin2 : min ρ δ ≤ δ := min_le_right _ _
    have hdC : dist ((q : ℝ) : ℂ) (x : ℂ) < r := by
      rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    have hdis : Metric.closedBall ((q : ℝ) : ℂ) r ∩ A = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro p ⟨hp, hpA⟩
      refine hball ?_ hpA
      rw [Metric.mem_ball]
      have := dist_triangle p ((q : ℝ) : ℂ) x
      have h2 : dist p ((q : ℝ) : ℂ) ≤ r := hp
      linarith
    refine ⟨q, r, hI' ?_, by exact_mod_cast hr0, hdis, ?_⟩
    · rw [Metric.mem_ball]; linarith
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hxc _ Metric.isOpen_ball
      (show (x : ℂ) ∈ Metric.ball ((q : ℝ) : ℂ) r by rw [Metric.mem_ball, dist_comm]; exact hdC)
    have hwH : w ∈ QuantumZipper.H := (connectedComponentIn_subset _ _ hw2).1
    have hup := half_ball_comp hdis ⟨hw1, hwH⟩ hw2 (mem_ball_up (x := (q : ℝ)) hr0')
    have hpc : IsPathConnected (connectedComponentIn (QuantumZipper.H \ A) z) :=
      (hO.connectedComponentIn).isConnected_iff_isPathConnected.1 ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩
    obtain ⟨p, hp⟩ := hpc.joinedIn _ (mem_connectedComponentIn hz) _ hup
    have hpts : ∀ t, p t ∈ QuantumZipper.H \ A := fun t => connectedComponentIn_subset _ _ (hp t)
    let c : RawCurve := ⟨fun t => pt (p t), OnePoint.continuous_coe.comp p.continuous⟩
    have hc : (Curve.ofRaw c).trace = range c :=
      Subset.antisymm (N17_2Comp.trace_ofRaw_subset (isCompact_range c.continuous).isClosed fun u => ⟨u, rfl⟩)
        (N17_2Ends.range_subset_trace_ofRaw _)
    refine ⟨Curve.ofRaw c, ?_, ?_, ?_, ?_⟩
    · rw [N4_3Rep.start_ofRaw]; exact congrArg pt p.source
    · rw [N4_3Rep.finish_ofRaw]; exact congrArg pt p.target
    · rw [hc]; rintro _ ⟨t, rfl⟩; exact ⟨p t, (hpts t).1, rfl⟩
    · rw [hc, Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨y, hy, he⟩
      exact (hpts t).2 (OnePoint.coe_injective he ▸ hy)
  · rintro ⟨q, r, hq, hr, hdis, d, h0, h1, h2, h3⟩
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hsub : pt ⁻¹' d.trace ⊆ QuantumZipper.H \ A := by
      intro y hy
      refine ⟨?_, fun hyA => Set.disjoint_left.1 h3 hy ⟨y, hyA, rfl⟩⟩
      obtain ⟨y', hy', he⟩ := h2 hy
      exact OnePoint.coe_injective he ▸ hy'
    have him : pt '' (pt ⁻¹' d.trace) = d.trace := by
      refine image_preimage_eq_of_subset fun y hy => ?_
      obtain ⟨y', -, he⟩ := h2 hy
      exact ⟨y', he⟩
    have hpre : IsPreconnected (pt ⁻¹' d.trace) := by
      rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
      show IsPreconnected (pt '' (pt ⁻¹' d.trace))
      rw [him]
      exact isPreconnected_Icc.image _ (N17_2Window.continuous_run d).continuousOn
    have hz : z ∈ pt ⁻¹' d.trace := by
      show pt z ∈ d.trace
      rw [← h0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hw : ((q : ℝ) : ℂ) + ((r : ℝ) / 2 : ℝ) * Complex.I ∈ pt ⁻¹' d.trace := by
      show pt _ ∈ d.trace
      rw [← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hcomp := hpre.subset_connectedComponentIn hz hsub hw
    have hball := half_ball_comp hdis (mem_ball_up hr') hcomp
    refine ⟨hsub hz, q, hq, fun hqA => (Set.eq_empty_iff_forall_notMem.1 hdis) _
      ⟨Metric.mem_closedBall_self hr'.le, hqA⟩, closure_mono hball ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((q : ℝ) : ℂ) + ((min ε r) / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · have := mem_ball_up (x := (q : ℝ)) (show 0 < min ε r from lt_min hε hr')
      exact ⟨Metric.ball_subset_ball (min_le_right _ _) this.1, this.2⟩
    · have := (mem_ball_up (x := (q : ℝ)) (show 0 < min ε r from lt_min hε hr')).1
      rw [dist_comm]
      exact (Metric.mem_ball.1 this).trans_le (min_le_left _ _)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem measurableSet_disj : MeasurableSet {z : Curve × Curve | Disjoint z.1.trace z.2.trace} := by
  have hC : IsClosed {q : (RawCurve × RawCurve) × (unitInterval × unitInterval) | q.1.1 q.2.1 = q.1.2 q.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h1 := isClosedMap_fst_of_compactSpace _ hC
  have h2 := (h1.measurableSet.preimage ((CurveRepMeasurable.measurable_rep.comp (measurable_fst (α := Curve) (β := Curve))).prodMk
    (CurveRepMeasurable.measurable_rep.comp (measurable_snd (α := Curve) (β := Curve))))).compl
  convert h2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_image, not_exists, not_and]
  rw [N17_2Ends.trace_eq_range, N17_2Ends.trace_eq_range, Set.disjoint_left]
  constructor
  · rintro h ⟨⟨a, b⟩, s, t⟩ hq he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h ⟨s, rfl⟩ ⟨t, hq.symm⟩
  · rintro h _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact h ((z.1.rep, z.2.rep), (s, t)) ht.symm rfl

/-- **The condition that a curve has no point on a side of another one is universally measurable.** -/
theorem um_side {I : Set ℝ} (hI : IsOpen I) :
    UM {z : Curve × Curve | z.1.finiteTrace ∩ besides I z.2.finiteTrace = ∅} := by
  have hcl : ∀ R : Curve, IsClosed R.finiteTrace := fun R => (N9_8.isClosed_trace R).preimage OnePoint.continuous_coe
  let w : ℚ × ℚ → Sph := fun p => pt (((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) / 2 : ℝ) * Complex.I)
  let B : ℚ × ℚ → Set Sph := fun p => pt '' Metric.closedBall ((p.1 : ℝ) : ℂ) p.2
  have hB : ∀ p, IsClosed (B p) := fun p => ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  let S : ℚ × ℚ → Set ((Curve × Curve) × Curve) := fun p =>
    {z | (((p.1 : ℝ) ∈ I ∧ 0 < p.2) ∧ ¬ (z.1.2.trace ∩ B p).Nonempty) ∧ z.2.run 0 ∈ z.1.1.trace ∧ z.2.run 1 = w p ∧
      ¬ (z.2.trace ∩ halfᶜ).Nonempty ∧ Disjoint z.2.trace z.1.2.trace}
  have hS : ∀ p, MeasurableSet (S p) := fun p => by
    have h1 : MeasurableSet {z : (Curve × Curve) × Curve | z.2.run 0 ∈ z.1.1.trace} :=
      N10_9Fin.measurableSet_on.preimage (((N10_9Fin.measurable_run 0).comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
    have h2 : MeasurableSet {z : (Curve × Curve) × Curve | z.2.run 1 = w p} :=
      ((N10_9Fin.measurable_run 1).comp measurable_snd) (measurableSet_singleton _)
    have h3 : MeasurableSet {z : (Curve × Curve) × Curve | (z.2.trace ∩ halfᶜ).Nonempty} :=
      (N43_3Fin.Cho.measurableSet_meets N1_1.isOpen_half.isClosed_compl).preimage measurable_snd
    have h4 : MeasurableSet {z : (Curve × Curve) × Curve | (z.1.2.trace ∩ B p).Nonempty} :=
      (N43_3Fin.Cho.measurableSet_meets (hB p)).preimage (measurable_snd.comp measurable_fst)
    have h5 : MeasurableSet {z : (Curve × Curve) × Curve | Disjoint z.2.trace z.1.2.trace} :=
      measurableSet_disj.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact ((MeasurableSet.const _).inter h4.compl).inter (h1.inter (h2.inter (h3.compl.inter h5)))
  have e : {z : Curve × Curve | z.1.finiteTrace ∩ besides I z.2.finiteTrace = ∅} =
      (⋃ p, {z : Curve × Curve | ∃ d, (z, d) ∈ S p})ᶜ := by
    ext ⟨C, R⟩
    rw [mem_compl_iff, mem_iUnion, mem_ofPred_eq, ← not_nonempty_iff_eq_empty, not_iff_not]
    constructor
    · rintro ⟨z, hz, hzR⟩
      obtain ⟨x, r, h1, h2, h3, d, h4, h5, h6, h7⟩ := (besides_iff hI (hcl R)).1 hzR
      refine ⟨(x, r), d, ⟨⟨h1, h2⟩, ?_⟩, ?_, h5, ?_, ?_⟩
      · rintro ⟨_, hy, y, hy1, rfl⟩
        exact (Set.eq_empty_iff_forall_notMem.1 h3) y ⟨hy1, hy⟩
      · rw [show d.run 0 = pt z from h4]; exact hz
      · rintro ⟨y, hy, hy'⟩; exact hy' (h6 hy)
      · rw [Set.disjoint_left] at h7 ⊢
        intro y hy hyR
        obtain ⟨y', -, rfl⟩ := h6 hy
        exact h7 hy ⟨y', hyR, rfl⟩
    · rintro ⟨⟨x, r⟩, d, ⟨⟨h1, h2⟩, h3⟩, h4, h5, h6, h7⟩
      have h8 : d.trace ⊆ half := fun y hy => by_contra fun hn => h6 ⟨y, hy, hn⟩
      obtain ⟨z, -, hz⟩ := h8 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      refine ⟨z, show pt z ∈ C.trace from hz ▸ h4, (besides_iff hI (hcl R)).2 ⟨x, r, h1, h2, ?_, d, hz.symm, h5, h8, ?_⟩⟩
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨hy1, hy2⟩
        exact h3 ⟨pt y, hy2, y, hy1, rfl⟩
      · exact h7.mono_right (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  rw [e]
  exact (UM.iUnion fun p => UM.ex (hS p)).compl

end IGBlueprint.Lib.N47_2Fin.Wal
