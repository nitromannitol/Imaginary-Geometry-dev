import IGBlueprint.Lib.PrintedP1TailDrop

/-!
# Discs which the path up to a stop misses

The event that the path up to a stop keeps away from a disc, the test function of a radial bump, and
measurability of a liminf.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper QuantumZipper.K3 LQGMetric
open scoped Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

variable {U : Window}

lemma aem_liminf {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, AEMeasurable (f n) μ) : AEMeasurable (fun x => liminf (fun n => f n x) atTop) μ := by
  simp_rw [liminf_eq_iSup_iInf_of_nat]
  exact AEMeasurable.iSup fun n => AEMeasurable.biInf {i | n ≤ i} (to_countable _)
    fun i _ => hf i

/-- The pairs of a stop and a stopped path for which the path up to the stop misses the ball. -/
def missSet (U : Window) (z : ℂ) (r : ℝ) : Set (ℝ × PlaneRay) :=
  open scoped Classical in
  if closedBall z r ⊆ points U then
    {y | ∀ q : ℚ, (q : ℝ) < y.1 → y.2.η q ∉ ball z (2 * r)} else ∅

lemma measurableSet_missSet (z : ℂ) (r : ℝ) : MeasurableSet (missSet U z r) := by
  unfold missSet
  split_ifs
  swap
  · exact .empty
  have hm : ∀ q : ℚ, Measurable fun y : ℝ × PlaneRay => y.2.η q := fun q => by
    classical
    have h : Measurable fun a : PlaneRay =>
        (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply (q : ℝ)).comp ((measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp h))).comp measurable_snd)
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  exact (measurableSet_lt measurable_const measurable_fst).imp
    (measurableSet_ball.preimage (hm q)).compl

/-- The test function which is the radial bump, or `0` if the disc leaves the window. -/
def bumpTest (U : Window) (z : ℂ) (r : ℝ) : Test U :=
  open scoped Classical in
  if h : 0 < r ∧ closedBall z r ⊆ points U then
    ⟨ringBump z r, contDiff_ringBump z r, compact_ringBump z h.1,
      (tsupport_ringBump z h.1).trans h.2⟩ else 0

lemma coe_bumpTest {z : ℂ} {r : ℝ} (hr : 0 < r) (h : closedBall z r ⊆ points U) :
    ⇑(bumpTest U z r) = ringBump z r := by
  rw [bumpTest, dite_eq_left ⟨hr, h⟩]
  rfl

/-- A disc which the path up to the stop keeps off, twice as large, misses the trace. -/
lemma tsupport_ringBump_off {a e : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    {z : ℂ} {r T : ℝ} (hr : 0 < r) (hzU : closedBall z r ⊆ points U)
    (he : ∀ q : ℚ, (q : ℝ) < T → e.η q = a.η q) (hS : (T, e) ∈ missSet U z r) :
    tsupport (ringBump z r) ⊆ points U \ a.trace T := by
  refine (tsupport_ringBump z hr).trans fun w hw => ⟨hzU hw, fun hwt => ?_⟩
  simp only [missSet, ite_eq_left hzU, mem_ofPred_eq] at hS
  have hlt : ∀ u < T, a.η u ∉ ball z (2 * r) := by
    intro u hu hb
    have ho : IsOpen (a.η ⁻¹' ball z (2 * r) ∩ Iio T) := (isOpen_ball.preimage hc).inter isOpen_Iio
    obtain ⟨v, hv1, q, rfl⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨u, hb, hu⟩ |>
      fun ⟨q, hq⟩ => (⟨(q : ℝ), hq, q, rfl⟩ :
        ∃ v ∈ a.η ⁻¹' ball z (2 * r) ∩ Iio T, v ∈ range ((↑) : ℚ → ℝ))
    have h := hS q hv1.2
    rw [he q hv1.2] at h
    exact h hv1.1
  have hav : ∀ u ≤ T, a.η u ∉ ball z (2 * r) := by
    intro u hu
    have hcl : u ∈ closure (Iio T) := by rw [closure_Iio]; exact hu
    exact closure_minimal (show Iio T ⊆ a.η ⁻¹' (ball z (2 * r))ᶜ from hlt)
      (isOpen_ball.isClosed_compl.preimage hc) hcl
  have h2 : w ∈ ball z (2 * r) := by
    have := mem_closedBall.1 hw
    exact mem_ball.2 (by linarith)
  rcases hwt with rfl | ⟨u, hu, rfl⟩
  · exact isOpen_ball.isClosed_compl.mem_of_tendsto h0
      ((eventually_le_atBot T).mono hav) h2
  · exact hav u hu h2

end IGBlueprint.PrintedIV.Tail
