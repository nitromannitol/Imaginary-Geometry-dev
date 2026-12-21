import IGBlueprint.Lib.N76_1CovarianceLimit
import IGBlueprint.Lib.N76_1CircleCovariance
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-! The bounded-domain actual test covariance converges to the explicit
balanced concentric circle covariance. The tests coincide with the
literal guarded circle family once their smoothing supports fit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper LQGMetric
open scoped Real

namespace IGBlueprint.Lib.N76_1ActualCovariance

open N76_1CovarianceLimit N76_1FreeTransferArea N76_1PotentialSmoothing N76_1CircleCovariance N76_1CircleRead

/-- The exact Green covariance of the original bounded-domain test
pairings tends to the ordinary signed potential covariance. -/
theorem tendsto_actual_covariance {U : Window} (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0))
    (x y : ℂ) {r R s S : ℝ} (hr : 0<r) (hrR : r≤R) (hs : 0 < s) (hS : 0<S)
    (p q v w : ℕ→Test U)
    (hguard : ∀ᶠ n in atTop,closedBall x (R+t n)⊆points U ∧
      (∀ z,p n z=circleKernel (t n) (x,r) z) ∧ (∀ z,q n z=circleKernel (t n) (x,R) z) ∧
      (∀ z,v n z=circleKernel (t n) (y,s) z) ∧ (∀ z,w n z=circleKernel (t n) (y,S) z)) :
    Tendsto (fun n=>zeroGFFTestCov U (p n-q n:Test U) (v n-w n:Test U)) atTop
      (𝓝 ((∫ z,concPot x r R z∂circleUnif y s)-(∫ z,concPot x r R z∂circleUnif y S))) := by
  have hpos := QuantumZipper.K3.exists_pos_energy_zeroSpace_m7d U.isOpen hUne
  have hlim := literal_covariance_limit ht ht0 x y hr hrR hs hS
  apply hlim.congr'
  filter_upwards [hguard] with n hn
  have he := disk_increment_cov hU hpos (ht n) hr hrR x hn.1 (p n) (q n) (v n-w n:Test U) hn.2.1 hn.2.2.1
  rw [he]
  have h1 : ((v n-w n:Test U):ℂ→ℝ)=((literalTest (ht n) y s-literalTest (ht n) y S:TestC):ℂ→ℝ) := by
    funext z
    simp only [TestFunction.coe_sub,Pi.sub_apply]
    rw [hn.2.2.2.1,hn.2.2.2.2]
    rfl
  have h2 : ((p n-q n:Test U):ℂ→ℝ)=((literalTest (ht n) x r-literalTest (ht n) x R:TestC):ℂ→ℝ) := by
    funext z
    simp only [TestFunction.coe_sub,Pi.sub_apply]
    rw [hn.2.1,hn.2.2.1]
    rfl
  rw [h1,h2]

end IGBlueprint.Lib.N76_1ActualCovariance

#print axioms IGBlueprint.Lib.N76_1ActualCovariance.tendsto_actual_covariance
