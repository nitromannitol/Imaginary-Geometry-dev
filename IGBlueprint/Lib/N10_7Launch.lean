import IGBlueprint.Lib.N10_7Fresh
import IGBlueprint.Lib.N10_7Stage
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.PathMeasurable

/-!
Node 10.7, step 4: a bound for the chordal probability that one stage meets an open set,
uniform over the history and word at a given step, bounds the probability that the walk's
stochastic piece at that step meets it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass IGBlueprint.Lib.CurveBorel

theorem measurableSet_trace_meets {O : Set Sph} (hO : IsOpen O) :
    MeasurableSet {c : Curve | ¬ Disjoint c.trace O} := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have h1 : {c : Curve | ¬ Disjoint c.trace O} = {c : Curve | c.trace ⊆ Oᶜ}ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_compl_iff, disjoint_left, subset_def]
  have h2 : {c : Curve | c.trace ⊆ Oᶜ} =
      ⋂ n : ℕ, {c : Curve | c.trace ⊆ thickening (1/((n:ℝ)+1)) Oᶜ} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hc n
      exact hc.trans (self_subset_thickening (by positivity) _)
    · intro hc z hz
      have hz' : z ∈ closure Oᶜ := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 (hc n hz)
        exact ⟨y, hy, hd.trans hn⟩
      rwa [hO.isClosed_compl.closure_eq] at hz'
  rw [h1, h2]
  exact (MeasurableSet.iInter fun n =>
    (N7_4.isOpen_traceIn isOpen_thickening).measurableSet).compl

theorem nonempty_half : Nonempty half :=
  ⟨⟨pt Complex.I, Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩⟩

/-- A dense sequence of the closed half-plane, taken in the open one. -/
def qHalf (i : ℕ) : Sph :=
  haveI := nonempty_half
  letI : MetricSpace Sph := CurveBorel.sphMetric
  (TopologicalSpace.denseSeq half i).1

theorem qHalf_mem (i : ℕ) : qHalf i ∈ half := by
  unfold qHalf
  exact Subtype.prop _

theorem half_subset_closure_qHalf : half ⊆ closure (range qHalf) := by
  have := nonempty_half
  letI : MetricSpace Sph := CurveBorel.sphMetric
  intro z hz
  have h := (TopologicalSpace.denseRange_denseSeq half) ⟨z, hz⟩
  have h2 := image_closure_subset_closure_image (s := range (TopologicalSpace.denseSeq half))
    (continuous_subtype_val (p := fun x => x ∈ half)) ⟨⟨z, hz⟩, h, rfl⟩
  rw [← range_comp] at h2
  exact h2

/-- A version of "`g` maps some point of the trace into `O`" that reads `g` only at the points
`qHalf i`. -/
def Hit (O : Set Sph) (g : Sph → Sph) (c : Curve) : Prop :=
  letI : MetricSpace Sph := CurveBorel.sphMetric
  ∃ j m : ℕ, ¬ Disjoint c.trace (ball (qHalf j) (1/((m:ℝ)+1))) ∧
    ∀ i, qHalf i ∈ ball (qHalf j) (2/((m:ℝ)+1)) →
      g (qHalf i) ∉ thickening (1/((m:ℝ)+1)) Oᶜ

theorem measurableSet_hit (O : Set Sph) :
    MeasurableSet {p : (Sph → Sph) × Curve | Hit O p.1 p.2} := by
  have : BorelSpace Sph := ⟨rfl⟩
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have e : {p : (Sph → Sph) × Curve | Hit O p.1 p.2} =
      ⋃ j : ℕ, ⋃ m : ℕ,
        (Prod.snd ⁻¹' {c : Curve | ¬ Disjoint c.trace (ball (qHalf j) (1/((m:ℝ)+1)))}) ∩
        ⋂ i : ℕ, {p : (Sph → Sph) × Curve | qHalf i ∈ ball (qHalf j) (2/((m:ℝ)+1)) →
          p.1 (qHalf i) ∉ thickening (1/((m:ℝ)+1)) Oᶜ} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter, Hit]
  rw [e]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun m => ?_
  refine (measurable_snd (measurableSet_trace_meets isOpen_ball)).inter
    (MeasurableSet.iInter fun i => ?_)
  by_cases hi : qHalf i ∈ ball (qHalf j) (2/((m:ℝ)+1))
  · have hm : Measurable fun p : (Sph → Sph) × Curve => p.1 (qHalf i) :=
      (measurable_pi_apply (qHalf i)).comp measurable_fst
    have ht : MeasurableSet (thickening (1/((m:ℝ)+1)) Oᶜ) :=
      (show IsOpen (thickening (1/((m:ℝ)+1)) Oᶜ) from isOpen_thickening).measurableSet
    have := (hm ht).compl
    exact (show MeasurableSet {p : (Sph → Sph) × Curve |
      p.1 (qHalf i) ∉ thickening (1/((m:ℝ)+1)) Oᶜ} from this).congr
        (by ext p; simp [hi])
  · exact MeasurableSet.univ.congr (by ext p; simp [hi])

theorem hit_of_exists {O : Set Sph} (hO : IsOpen O) {g : Sph → Sph} {c : Curve}
    (hg : ContinuousOn g (closure half)) (hc : c.trace ⊆ closure half)
    (h : ∃ z ∈ c.trace, g z ∈ O) : Hit O g c := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  obtain ⟨z, hz, hzO⟩ := h
  have hzc : z ∈ closure half := hc hz
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO _ hzO
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 hg z hzc (ρ/2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (div_pos hδ (by norm_num : (0:ℝ) < 3))
    (half_pos hρ))
  set r : ℝ := 1/((m:ℝ)+1) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ/3 := hm.trans_le (min_le_left _ _)
  have hrρ : r < ρ/2 := hm.trans_le (min_le_right _ _)
  have hzq : z ∈ closure (range qHalf) := by
    have := closure_mono half_subset_closure_qHalf hzc
    rwa [closure_closure] at this
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 hzq r hr0
  refine ⟨j, m, ?_, fun i hi => ?_⟩
  · exact fun hd => hd.le_bot ⟨hz, mem_ball.2 (by rw [← hr]; exact hj)⟩
  · rw [← hr]
    have hiz : dist (qHalf i) z < δ := by
      have h1 : dist (qHalf i) (qHalf j) < 2/((m:ℝ)+1) := mem_ball.1 hi
      have h2 : (2:ℝ)/((m:ℝ)+1) = 2*r := by rw [hr]; ring
      have h3 := dist_triangle (qHalf i) (qHalf j) z
      rw [dist_comm (qHalf j) z] at h3
      linarith
    have hgi := hcont (qHalf i) (subset_closure (qHalf_mem i)) hiz
    intro hbad
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hbad
    refine hy (hsub (mem_ball.2 ?_))
    have h3 := dist_triangle y (g (qHalf i)) (g z)
    rw [dist_comm y (g (qHalf i))] at h3
    linarith

/-- The stage path used in the event: measurable in the word and field, and equal to the sampled
path whenever the stage is generated. -/
def pathAt (k : ℝ) (w : Word) (y : HField) : Curve :=
  Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, y)))

theorem measurable_pathAt (k : ℝ) : Measurable fun p : Word × HField => pathAt k p.1 p.2 :=
  PathMeasurable.measurable_path'.comp
    (sampler_sampleStage.1.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))

theorem pathAt_eq {k : ℝ} {w : Word} {y : HField} (hg : (sampleStage (k, w, y)).generated) :
    (sampleStage (k, w, y)).path = pathAt k w y :=
  PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)

abbrev LaunchData := Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word

/-- The fresh-launch bound for the first walk. -/
theorem launch_le (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (m : ℕ) (O : Set Sph) (G : Set LaunchData) (q : ℝ≥0∞)
    (hG : ∀ p ∈ G, (p.2.2.field r.k)
      {y | Hit O (p.2.1 m).2.2.2 (pathAt r.k p.2.2 y)} ≤ q) :
    r.law {h | ((r.up h).cursor m).done = false ∧
      ((((), (r.up h).history m, ((r.up h).cursor m).w) : LaunchData) ∈ G) ∧
      Hit O (((r.up h).history m m).2.2.2)
        (pathAt r.k ((r.up h).cursor m).w ((r.up h).cursor m).h)} ≤ q := by
  obtain ⟨_, hP, _, hfresh, _, _⟩ :=
    IGBlueprint.Lib.N7_3.n7_3_strict r.k r.s (r.u.inSide r.disk) hk hv
  have : IsProbabilityMeasure r.law := hP
  set M : Set (LaunchData × HField) :=
    {p | Hit O (p.1.2.1 m).2.2.2 (pathAt r.k p.1.2.2 p.2)} with hM
  have hMm : MeasurableSet M := by
    have hf : Measurable fun p : LaunchData × HField =>
        (((p.1.2.1 m).2.2.2 : Sph → Sph), pathAt r.k p.1.2.2 p.2) := by
      refine Measurable.prodMk ?_ ?_
      · exact ((measurable_pi_apply m).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst))).snd.snd.snd
      · exact (measurable_pathAt r.k).comp
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact hf (measurableSet_hit O)
  have h := fresh_step_bound (X := Unit) r.law r.k (fun _ => ()) (fun h => r.up h) hfresh m M G q
    hMm (fun p hp => hG p hp)
  rw [measure_univ, mul_one] at h
  exact h

/-- The same bound for the sampled path at the walk's stochastic step `m`. -/
theorem launch_stage_le (r : SideRun) (hk : ordinary r.k) (hv : (r.u.inSide r.disk).valid)
    (m : ℕ) {O : Set Sph} (hO : IsOpen O) (G : Set LaunchData) (q : ℝ≥0∞)
    (hG : ∀ p ∈ G, (p.2.2.field r.k)
      {y | Hit O (p.2.1 m).2.2.2 (pathAt r.k p.2.2 y)} ≤ q) :
    r.law {h | r.stochastic h (false, m) ∧
      ((((), (r.up h).history m, ((r.up h).cursor m).w) : LaunchData) ∈ G) ∧
      ∃ z ∈ (r.stage h (false, m)).path.trace, ((r.up h).cursor m).chart z ∈ O} ≤ q := by
  refine le_trans (measure_mono_ae ?_) (launch_le r hk hv m O G q hG)
  filter_upwards [walkFacts_ae r hk hv] with h hf
  rintro ⟨hst, hGh, z, hz, hzO⟩
  have hn : m < (r.up h).length := hst.1
  have hr : ((r.up h).cursor m).w.ready := hst.2
  have hnd := running_of_lt_length (r.up h) hn
  have hgen : (sampleStage (r.k, ((r.up h).cursor m).w, ((r.up h).cursor m).h)).generated :=
    hf.up_gen m hnd hr
  refine ⟨hnd, hGh, ?_⟩
  have hrec : ((r.up h).history m m).2.2.2 =
      fun z => if z ∈ closure half then ((r.up h).cursor m).chart z else pole := by
    simp only [Pass.history, min_self, Cursor.record]
  rw [hrec, ← pathAt_eq hgen]
  obtain ⟨_, _, _, hchart, _⟩ := (hf.up_geom m).chart_spec hnd
  have hsub := path_in_closure_half hgen
  refine hit_of_exists hO ?_ hsub ⟨z, hz, ?_⟩
  · exact hchart.congr fun x hx => if_pos hx
  · rw [if_pos (hsub hz)]
    exact hzO

end IGBlueprint.Lib.N10_7
