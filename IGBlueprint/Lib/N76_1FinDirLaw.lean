import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinDirCov
import IGBlueprint.Lib.N76_1ProcessLaw
import IGBlueprint.Lib.N76_1ScalarReadings
import LQGMetric.Field.ZeroBoundaryAffine
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-!
# Node 76.1: the increments of the Dirichlet circle averages

`dir_law`: the increments between concentric circles form a centered Gaussian process with covariance `jj`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleRead N76_1CoupledProbe N76_1FreeTransferArea N76_1CirclePatch N76_1ProcessLaw
  N76_1CircleCovariance

/-- The limit covariance of two concentric increments. -/
def jj (z : ℂ) (r R : ℝ) (w : ℂ) (s S : ℝ) : ℝ :=
  ∫ v, concPot w s S v ∂circleUnif z r - ∫ v, concPot w s S v ∂circleUnif z R

theorem eventually_ball {U : Window} {z : ℂ} {r : ℝ} (hr : 0 < r) (h : closedBall z r ⊆ points U) :
    ∀ᶠ n : ℕ in atTop, closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U := by
  obtain ⟨ρ, hρ, hth⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open U.isOpen h
  filter_upwards [scales_limit.eventually (Iio_mem_nhds hρ)] with n hn
  refine Subset.trans ?_ hth
  rw [cthickening_closedBall hρ.le hr.le, add_comm]
  exact closedBall_subset_closedBall (by have : ((n : ℝ) + 1)⁻¹ < ρ := hn; linarith)

theorem integrable_kernel_pot {t : ℝ} (ht : 0 < t) (z : ℂ) (r : ℝ) (w : ℂ) {s S : ℝ} (hs : 0 < s)
    (hsS : s ≤ S) : Integrable fun x => circleKernel t (z, r) x * pot t w s S x := by
  obtain ⟨M, hM⟩ := exists_bound_concPot w hs hsS
  have hK := (circleKernel_smooth ht (z, r)).continuous
  refine (hK.integrable_of_hasCompactSupport (circleKernel_compact ht (z, r))).mul_bdd (c := M)
    (measurable_pot t w hs hsS).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hM _)).trans ?_
  simp

theorem tendsto_cov {U : Window} (hadm : ZBAdmissible U) {z w : ℂ} {r R s S : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hs : 0 < s) (hsS : s ≤ S) (hz : closedBall z R ⊆ points U)
    (hw : closedBall w S ⊆ points U) :
    Tendsto (fun n => zeroGFFTestCov U (circleTest (U := U) w s n - circleTest w S n : Test U)
      (circleTest (U := U) z r n - circleTest z R n : Test U)) atTop (𝓝 (jj z r R w s S)) := by
  have hR := hr.trans_le hrR
  have hS := hs.trans_le hsS
  have hpos : ∃ g ∈ zeroSpace (U : Set ℂ), 0 < dirichletEnergyOn U g :=
    QuantumZipper.K3.exists_pos_energy_zeroSpace_m7d U.isOpen ⟨z, hz (mem_closedBall_self hR.le)⟩
  refine ((tendsto_kernel_pot z r w hs hsS).sub (tendsto_kernel_pot z R w hs hsS)).congr' ?_
  filter_upwards [eventually_ball hR hz, eventually_ball hS hw] with n h1 h2
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have h1' : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U :=
    (closedBall_subset_closedBall (by linarith)).trans h1
  have h2' : closedBall w (s + ((n : ℝ) + 1)⁻¹) ⊆ points U :=
    (closedBall_subset_closedBall (by linarith)).trans h2
  rw [disk_increment_cov hadm hpos ht hs hsS w h2 _ _ _ (circleTest_apply hs h2')
    (circleTest_apply hS h2), CircleAvg.logCov_eq_integral_logPot]
  have e1 : ∀ x, CircleAvg.logPot
      (⇑(circleTest (U := U) w s n - circleTest w S n : Test U)) x = pot ((n : ℝ) + 1)⁻¹ w s S x := by
    intro x
    rw [← integral_kernel_diff_log ht w hs hsS x]
    unfold CircleAvg.logPot
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show -Real.log ‖x - y‖ * ((circleTest (U := U) w s n) y - (circleTest (U := U) w S n) y) = _
    rw [circleTest_apply hs h2', circleTest_apply hS h2]
  rw [← integral_sub (integrable_kernel_pot ht z r w hs hsS) (integrable_kernel_pot ht z R w hs hsS)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = ((circleTest (U := U) z r n) x - (circleTest (U := U) z R n) x) * _
  rw [e1, circleTest_apply hr h1', circleTest_apply hR h1, sub_mul]

/-- The raw mollified readings of a sample converge on every available circle. -/
def RawGood {U : Window} (h : Fld U) : Prop := ∀ z r, (z, r) ∈ circleDomain U →
  Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 (quantumCircle h z r))

/-- The increments of the Dirichlet circle averages. -/
theorem dir_law {U : Window} (hadm : ZBAdmissible U) (hraw : ∀ᵐ h ∂gffLaw U 0, RawGood h)
    {T : Type} {x : T → ℂ} {s S : T → ℝ} (hs : ∀ t, 0 < s t) (hsS : ∀ t, s t ≤ S t)
    (hx : ∀ t, closedBall (x t) (S t) ⊆ points U) :
    let B := fun (t : T) (h : Fld U) => quantumCircle h (x t) (s t) - quantumCircle h (x t) (S t)
    (∀ t, Measurable (B t)) ∧ IsGaussianProcess B (gffLaw U 0) ∧
      (∀ t, ∫ h, B t h ∂gffLaw U 0 = 0) ∧
      ∀ t t', cov[B t, B t'; gffLaw U 0] = jj (x t') (s t') (S t') (x t) (s t) (S t) := by
  intro B
  have hm : ∀ (z : ℂ) (r : ℝ), Measurable fun h : Fld U => quantumCircle h z r := fun z r =>
    (N76_1Readings.measurable_quantumCircle U).comp
      (measurable_id.prodMk (measurable_const (a := (z, r))))
  have hB : ∀ t, Measurable (B t) := fun t => (hm _ _).sub (hm _ _)
  have hlim : ∀ t, ∀ᵐ h ∂gffLaw U (fun _ => 0), Tendsto (fun n => h
      (circleTest (U := U) (x t) (s t) n - circleTest (x t) (S t) n : Test U)) atTop
        (𝓝 (B t h)) := by
    intro t
    filter_upwards [hraw] with h hh
    have h1 : (x t, s t) ∈ circleDomain U :=
      ⟨hs t, (closedBall_subset_closedBall (hsS t)).trans (hx t)⟩
    have h2 : (x t, S t) ∈ circleDomain U := ⟨(hs t).trans_le (hsS t), hx t⟩
    exact ((hh _ _ h1).sub (hh _ _ h2)).congr fun n => (map_sub h _ _).symm
  obtain ⟨g1, g2, g3⟩ := actual_process_limit hadm
    (fun n t => (circleTest (U := U) (x t) (s t) n - circleTest (x t) (S t) n : Test U)) B hB hlim
  exact ⟨hB, g1, g2, fun t t' => tendsto_nhds_unique (g3 t t')
    (tendsto_cov hadm (hs t') (hsS t') (hs t) (hsS t) (hx t') (hx t))⟩

end IGBlueprint.Lib.N76_1Fin
