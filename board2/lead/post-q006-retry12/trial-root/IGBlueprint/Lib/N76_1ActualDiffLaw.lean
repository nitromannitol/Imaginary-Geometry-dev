import IGBlueprint.Lib.N76_1ActualCovariance
import IGBlueprint.Lib.N76_1ProcessLaw
import IGBlueprint.Lib.N76_1ScalarReadings
import IGBlueprint.Lib.N76_1CirclePatch

/-! The actual bounded-domain raw circle difference process has its
centered Gaussian law and the explicit concentric-potential covariance.
All reads use the original distribution and the literal frozen tests. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1ActualDiffLaw

open N76_1CircleRead N76_1CirclePatch N76_1ScalarReadings N76_1ActualCovariance N76_1ProcessLaw
  N76_1FreeTransferArea

/-- A valid guarded frozen circle test has the literal smooth density
at every point, by its actual epsilon-choice witness. -/
theorem circleTest_apply {U : Window} (z : ℂ) {r : ℝ} (hr : 0<r) (n : ℕ)
    (hU : closedBall z (r+((n:ℝ)+1)⁻¹)⊆points U) (w : ℂ) :
    circleTest (U:=U) z r n w=circleKernel ((n:ℝ)+1)⁻¹ (z,r) w := by
  let t : ℝ := ((n:ℝ)+1)⁻¹
  have ht : 0<t := by dsimp [t];positivity
  have hs : tsupport (circleKernel t (z,r))⊆points U := by
    have h := circleKernel_support ht (z,r)
    rw [abs_of_pos hr] at h
    exact h.trans hU
  change asTest U (circleKernel t (z,r)) w=_
  exact Classical.epsilon_spec (show ∃ ψ : Test U,∀ v,ψ v=circleKernel t (z,r) v from
    ⟨⟨circleKernel t (z,r),circleKernel_smooth ht _,circleKernel_compact ht _,hs⟩,fun _=>rfl⟩) w

/-- Raw circle convergence on the available ball domain implies the
actual centered Gaussian difference process, with covariance equal to
the exact ordinary signed potential, for every coarser circle buffered
inside the target. -/
theorem actual_difference_law {U : Window} (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hraw : ∀ᵐ g∂gffLaw U (fun _=>0),∀ z r,(z,r)∈circleDomain U→
      Tendsto (fun n=>g (circleTest (U:=U) z r n)) atTop (𝓝 (quantumCircle g z r)))
    {T : Type*} (z : T→ℂ) (r R : T→ℝ) (hr : ∀ t,0<r t) (hrR : ∀ t,r t≤R t)
    (hB : ∀ t,∃ δ : ℝ,0<δ ∧ closedBall (z t) (R t+δ)⊆points U) :
    let P := gffLaw U (fun _=>0)
    let X (t : T) (g : Fld U) := quantumCircle g (z t) (r t)-quantumCircle g (z t) (R t)
    IsGaussianProcess X P ∧ (∀ t,∫ g,X t g∂P=0) ∧
      ∀ s t,cov[X s,X t;P]=
        (∫ w,concPot (z s) (r s) (R s) w∂circleUnif (z t) (r t))-
        (∫ w,concPot (z s) (r s) (R s) w∂circleUnif (z t) (R t)) := by
  let P := gffLaw U (fun _=>0)
  let X (t : T) (g : Fld U) := quantumCircle g (z t) (r t)-quantumCircle g (z t) (R t)
  let φ (n : ℕ) (t : T) := circleTest (U:=U) (z t) (r t) n-circleTest (U:=U) (z t) (R t) n
  have hR (t : T) : 0<R t := (hr t).trans_le (hrR t)
  have hXm (t : T) : Measurable (X t) :=
    ((measurable_quantumCircle U).comp (measurable_id.prodMk measurable_const)).sub
      ((measurable_quantumCircle U).comp (measurable_id.prodMk measurable_const))
  have hdom (t : T) : (z t,r t)∈circleDomain U ∧ (z t,R t)∈circleDomain U := by
    obtain ⟨δ,hδ,hball⟩ := hB t
    have hBR := (closedBall_subset_closedBall (by linarith : R t≤R t+δ)).trans hball
    exact ⟨⟨hr t,(closedBall_subset_closedBall (hrR t)).trans hBR⟩,⟨hR t,hBR⟩⟩
  have hl (t : T) : ∀ᵐ g∂P,Tendsto (fun n=>g (φ n t)) atTop (𝓝 (X t g)) := by
    filter_upwards [hraw] with g hg
    have h1 := hg (z t) (r t) (hdom t).1
    have h2 := hg (z t) (R t) (hdom t).2
    simpa only [φ,X,map_sub] using h1.sub h2
  obtain ⟨hG,h0,hcov⟩ := actual_process_limit hU φ X hXm hl
  refine ⟨hG,h0,fun s t=>?_⟩
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0<ε n := by dsimp [ε];positivity
  have he0 : Tendsto ε atTop (𝓝 0) := scales_limit
  have hfit (i : T) : ∀ᶠ n in atTop,closedBall (z i) (R i+ε n)⊆points U := by
    obtain ⟨δ,hδ,hδB⟩ := hB i
    filter_upwards [he0.eventually (Iio_mem_nhds hδ)] with n hn
    exact (closedBall_subset_closedBall (by linarith : R i+ε n≤R i+δ)).trans hδB
  have hActual := tendsto_actual_covariance hU hUne hε he0 (z s) (z t) (hr s) (hrR s) (hr t) (hR t)
    (fun n=>circleTest (U:=U) (z s) (r s) n) (fun n=>circleTest (U:=U) (z s) (R s) n)
    (fun n=>circleTest (U:=U) (z t) (r t) n) (fun n=>circleTest (U:=U) (z t) (R t) n) ?_
  · exact tendsto_nhds_unique (hcov s t) hActual
  · filter_upwards [hfit s,hfit t] with n hs ht
    refine ⟨hs,circleTest_apply (z s) (hr s) n ((closedBall_subset_closedBall (add_le_add (hrR s) le_rfl)).trans hs),
      circleTest_apply (z s) (hR s) n hs,circleTest_apply (z t) (hr t) n ((closedBall_subset_closedBall (add_le_add (hrR t) le_rfl)).trans ht),
      circleTest_apply (z t) (hR t) n ht⟩

end IGBlueprint.Lib.N76_1ActualDiffLaw

#print axioms IGBlueprint.Lib.N76_1ActualDiffLaw.circleTest_apply
#print axioms IGBlueprint.Lib.N76_1ActualDiffLaw.actual_difference_law
