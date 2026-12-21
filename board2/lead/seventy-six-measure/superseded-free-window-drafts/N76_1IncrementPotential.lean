import QuantumZipper.Proofs.LQG.KernelIdentities
import QuantumZipper.Proofs.LQG.GaussianToolkit

/-! The balanced concentric increment potential and its exact
free-boundary covariance. These identities apply to overlapping disks
and hence to arbitrary finite lists of the clipped circle process. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric QuantumZipper
open scoped Real ComplexConjugate ProbabilityTheory

namespace IGBlueprint.Lib.N76_1IncrementPotential

open KernelId

/-- The whole-plane signed potential of a small circle relative to its
concentric coarse circle. -/
def incrementPot (r R : ℝ) (x z : ℂ) : ℝ :=
  Real.log (max R ‖x-z‖)-Real.log (max r ‖x-z‖)

theorem continuous_pot {r R : ℝ} (hr : 0<r) (hR : 0<R) (x : ℂ) : Continuous (incrementPot r R x) := by
  unfold incrementPot
  have hc := (continuous_const.sub continuous_id (α:=ℂ)).norm
  exact ((continuous_const.max hc).log (fun z=>ne_of_gt (hR.trans_le (le_max_left _ _)))).sub
    ((continuous_const.max hc).log (fun z=>ne_of_gt (hr.trans_le (le_max_left _ _))))

theorem pot_zero {r R : ℝ} (hrR : r≤R) (x z : ℂ) (hz : R≤‖x-z‖) : incrementPot r R x z=0 := by
  unfold incrementPot
  rw [max_eq_right hz,max_eq_right (hrR.trans hz),sub_self]

theorem compact_pot {r R : ℝ} (hrR : r≤R) (x : ℂ) : HasCompactSupport (incrementPot r R x) := by
  apply HasCompactSupport.intro (K:=closedBall x R) (isCompact_closedBall _ _)
  intro z hz
  apply pot_zero hrR
  have h : R<dist z x := lt_of_not_ge (fun hc=>hz (mem_closedBall.2 hc))
  rw [dist_comm,dist_eq_norm] at h
  exact h.le

/-- The exact free covariance difference is the sum of the ordinary
circle potential and its mirror. -/
theorem fcPot_sub (r R : ℝ) (x z : ℂ) :
    fcPot r x z-fcPot R x z=incrementPot r R x z+incrementPot r R x (conj z) := by
  unfold fcPot incrementPot
  ring

/-- On a disk strictly above the real line the reflected increment
vanishes for every point in the closed upper half-plane. -/
theorem fcPot_sub_interior {r R : ℝ} (hrR : r≤R) {x z : ℂ}
    (hRx : R≤x.im) (hz : 0≤z.im) :
    fcPot r x z-fcPot R x z=incrementPot r R x z := by
  have hmirror : incrementPot r R x (conj z)=0 := pot_zero hrR _ _ (by linarith [im_add_im_le_norm_sub_conj x z])
  rw [fcPot_sub,hmirror,add_zero]

/-- At a real center both Neumann terms have the same signed potential. -/
theorem fcPot_sub_real (r R x : ℝ) (z : ℂ) :
    fcPot r (x:ℂ) z-fcPot R (x:ℂ) z=2*incrementPot r R (x:ℂ) z := by
  rw [fcPot_sub]
  have h : ‖(x:ℂ)-conj z‖=‖(x:ℂ)-z‖ := by
    rw [norm_sub_conj_swap,Complex.conj_ofReal,norm_sub_rev]
  unfold incrementPot
  rw [h]
  ring

/-- Group the four Neumann covariances of balanced circle increments
into two integrals of the same signed potential. -/
theorem free_covariance_potential (x y : ℂ) {r R s S : ℝ} (hr : 0<r) (hR : 0<R) :
    kernelCov2 neumannH (foldedCircle y s,foldedCircle y S) (foldedCircle x r,foldedCircle x R)=
      (∫ z,fcPot r x z-fcPot R x z∂circleUnif y s)-(∫ z,fcPot r x z-fcPot R x z∂circleUnif y S) := by
  unfold kernelCov2
  simp only
  rw [kernelCov_fc_eq_integral y x s hr,kernelCov_fc_eq_integral y x s hR,
    kernelCov_fc_eq_integral y x S hr,kernelCov_fc_eq_integral y x S hR]
  rw [integral_sub (integrable_circleUnif_of_continuous (continuous_fcPot hr x) y s)
      (integrable_circleUnif_of_continuous (continuous_fcPot hR x) y s),
    integral_sub (integrable_circleUnif_of_continuous (continuous_fcPot hr x) y S)
      (integrable_circleUnif_of_continuous (continuous_fcPot hR x) y S)]
  ring

/-- Exact ordinary potential covariance for two circles above the real
line, including intersecting nested or translated disks. -/
theorem free_covariance_interior (x y : ℂ) {r R s S : ℝ} (hr : 0<r) (hrR : r≤R)
    (hs : 0<s) (hsS : s≤S) (hRx : R≤x.im) (hSy : S≤y.im) :
    kernelCov2 neumannH (foldedCircle y s,foldedCircle y S) (foldedCircle x r,foldedCircle x R)=
      (∫ z,incrementPot r R x z∂circleUnif y s)-(∫ z,incrementPot r R x z∂circleUnif y S) := by
  rw [free_covariance_potential x y hr (hr.trans_le hrR)]
  have hEq (t : ℝ) (ht : 0<t) (hty : t≤y.im) :
      (∫ z,fcPot r x z-fcPot R x z∂circleUnif y t)=∫ z,incrementPot r R x z∂circleUnif y t := by
    apply integral_congr_ae
    filter_upwards [CircleMV.ae_circleUnif y t] with z hz
    rw [abs_of_pos ht] at hz
    exact fcPot_sub_interior hrR hRx ((sub_nonneg.2 hty).trans (im_sub_le_of_norm hz))
  rw [hEq s hs (hsS.trans hSy),hEq S (hs.trans_le hsS) hSy]

/-- Real-centered cycles have exactly twice the ordinary signed
potential covariance. -/
theorem free_covariance_real (x y : ℝ) {r R s S : ℝ} (hr : 0<r) (hR : 0<R) :
    kernelCov2 neumannH (foldedCircle (y:ℂ) s,foldedCircle (y:ℂ) S) (foldedCircle (x:ℂ) r,foldedCircle (x:ℂ) R)=
      2*((∫ z,incrementPot r R (x:ℂ) z∂circleUnif (y:ℂ) s)-(∫ z,incrementPot r R (x:ℂ) z∂circleUnif (y:ℂ) S)) := by
  rw [free_covariance_potential _ _ hr hR]
  simp_rw [fcPot_sub_real,integral_const_mul]
  ring

end IGBlueprint.Lib.N76_1IncrementPotential

#print axioms IGBlueprint.Lib.N76_1IncrementPotential.incrementPot
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.continuous_pot
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.pot_zero
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.compact_pot
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.fcPot_sub
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.fcPot_sub_interior
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.fcPot_sub_real
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.free_covariance_potential
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.free_covariance_interior
#print axioms IGBlueprint.Lib.N76_1IncrementPotential.free_covariance_real
