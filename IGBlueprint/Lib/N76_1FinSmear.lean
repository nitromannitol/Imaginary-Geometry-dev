import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinCurve
import IGBlueprint.Lib.N76_1FinDirCov
import IGBlueprint.Lib.N76_1IndexContinuity
import IGBlueprint.Lib.N76_1AverageIdentification
import IGBlueprint.Lib.N76_1MixtureTest
import IGBlueprint.Lib.N76_1PushedTest
import IGBlueprint.Lib.N76_1SourceMixture
import IGBlueprint.Lib.N76_1BumpScale

/-!
# Node 76.1, step 2b: the reading of a pushed circle test

`smeared`: the push-forward of the mollified circle test under a holomorphic chart is read as the average,
over the bump, of the limit readings of the image circles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1TargetSmooth N76_1TargetBuffer N76_1TargetContinuity
  N76_1CircleRead N76_1TestContinuity

/-- The compact set which carries all tests of one class. -/
def carrier (U : Window) (B a : ℝ) : Compacts ℂ :=
  ⟨(fun p : ℂ × ℂ => p.1 + p.2) '' (buffer U B a ×ˢ closedBall 0 a),
    ((isCompact_buffer U B a).prod (isCompact_closedBall (0 : ℂ) a)).image
      (continuous_fst.add continuous_snd)⟩

theorem carrier_sub {U : Window} {B a : ℝ} (ha : 0 < a) : (carrier U B a : Set ℂ) ⊆ U :=
  buffer_sum_inside U B ha le_rfl

theorem buffer_sub_carrier {U : Window} {B a : ℝ} (ha : 0 < a) :
    buffer U B a ⊆ (carrier U B a : Set ℂ) := fun z hz =>
  ⟨(z, 0), ⟨hz, mem_closedBall_self ha.le⟩, add_zero z⟩

theorem kernel_support {U : Window} {B a s : ℝ} (hs : 0 < s) (hsa : s ≤ a) {μ : Measure ℂ}
    (hμ : ∀ᵐ v ∂μ, v ∈ buffer U B a) : tsupport (targetKernel s μ) ⊆ (carrier U B a : Set ℂ) :=
  (support_buffer hs (isCompact_buffer U B a) hμ).trans
    (image_mono (prod_mono_right (closedBall_subset_closedBall hsa)))

/-- A smooth function with support in the carrier. -/
def cTest {U : Window} {B a : ℝ} (f : ℂ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hs : tsupport f ⊆ (carrier U B a : Set ℂ)) : 𝓓^{⊤}_{carrier U B a}(ℂ, ℝ) :=
  ⟨f, hf, fun _ hz => image_eq_zero_of_notMem_tsupport fun h => hz (hs h)⟩

theorem cTest_apply {U : Window} {B a : ℝ} (f : ℂ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hs : tsupport f ⊆ (carrier U B a : Set ℂ)) (z : ℂ) : cTest f hf hs z = f z := rfl

/-- The tests of one class, with values in one space of tests. -/
def kTest {U : Window} {R B a m : ℝ} {n : ℕ} (x : good U R B a m n) :
    𝓓^{⊤}_{carrier U B a}(ℂ, ℝ) :=
  cTest (targetKernel x.val.2 ((circleUnif 0 1).map (circleEval x.val)))
    (targetKernel_smooth x.property.1.1 _)
    (kernel_support x.property.1.1 x.property.1.2 (ae_eval_buffer x.property))

theorem kTest_read {U : Window} {R B a m : ℝ} {n : ℕ} (ha : 0 < a) (g : Fld U)
    (x : good U R B a m n) :
    g (TestFunction.ofSupportedIn (carrier_sub ha) (kTest x)) = smoothRead g x.val.1 x.val.2 := by
  rw [smoothRead_eq ha g x.property]
  exact congrArg g (by ext z; rfl)

theorem ae_unit_circle : ∀ᵐ u ∂circleUnif 0 1, ‖u‖ = 1 := by
  simpa using CircleMV.ae_circleUnif 0 1

theorem continuous_kTest {U : Window} {R B a m : ℝ} {n : ℕ} :
    Continuous (kTest : good U R B a m n → _) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_test_of_uniform_jets fun i ε hε => ?_
  obtain ⟨R', hR'⟩ := (carrier U B a).isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hMb : ∀ y : good U R B a m n, ∀ᵐ u ∂circleUnif 0 1, ‖circleEval y.val u‖ ≤ B := by
    intro y
    filter_upwards [ae_unit_circle] with u hu
    let v : UnitCircle := ⟨u, by simpa [mem_sphere, dist_zero_right] using hu⟩
    change ‖circleEval y.val v.val‖ ≤ B
    rw [circleEval_coe]
    simpa [mem_closedBall, dist_zero_right] using (y.property.2.1 v).1
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ᵐ u ∂circleUnif 0 1,
      dist (circleEval y.val u) (circleEval x.val u) ≤ ε := by
    intro ε hε
    filter_upwards [ball_mem_nhds x hε] with y hy
    filter_upwards [ae_unit_circle] with u hu
    let v : UnitCircle := ⟨u, by simpa [mem_sphere, dist_zero_right] using hu⟩
    change dist (circleEval y.val v.val) (circleEval x.val v.val) ≤ ε
    rw [circleEval_coe, circleEval_coe]
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := y.val.1) (g := x.val.1) v
    have h2 : dist y.val.1 x.val.1 ≤ dist y x := by
      change _ ≤ dist y.val x.val
      rw [Prod.dist_eq]
      exact le_max_left _ _
    exact h1.trans (h2.trans (mem_ball.1 hy).le)
  filter_upwards [uniform_target_jet (circleUnif 0 1) (fun y : good U R B a m n => circleEval y.val)
    (circleEval x.val) (fun y => measurable_circleEval y.val) (measurable_circleEval x.val)
    x.property.1.1 ((continuous_snd.comp continuous_subtype_val).tendsto x) hMb (hMb x) hclose i hε
    (R := R')] with y hy z hz
  exact hy z (hR' hz)

/-- The bump law on the unit disk. -/
def betaA : Measure (closedBall (0 : ℂ) 1) := beta.comap Subtype.val

theorem ae_beta_mem : ∀ᵐ u ∂beta, u ∈ closedBall (0 : ℂ) 1 := by
  filter_upwards [N76_1BumpScale.unit_bump_ae] with u hu
  simpa using hu

theorem betaA_map : betaA.map Subtype.val = beta := by
  unfold betaA
  rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).map_comap, Subtype.range_coe_subtype]
  exact Measure.restrict_eq_self_of_ae_mem ae_beta_mem

instance : IsProbabilityMeasure betaA := by
  have h : betaA.map Subtype.val univ = 1 := by rw [betaA_map]; exact measure_univ
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  exact ⟨h⟩

theorem integral_betaA {f : ℂ → ℝ} : ∫ a, f a.val ∂betaA = ∫ u, f u ∂beta := by
  rw [← betaA_map, (MeasurableEmbedding.subtype_coe measurableSet_closedBall).integral_map]

end IGBlueprint.Lib.N76_1Fin
