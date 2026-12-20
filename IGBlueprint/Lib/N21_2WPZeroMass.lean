import IGBlueprint.Lib.N21_2EntranceAssembly
import IGBlueprint.Lib.N21_2GaussianMean

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem planeCov_nonneg_zeroMass (φ : PlaneTest) (hφ : mass φ=0) : 0 ≤ planeCov φ φ := by
  obtain ⟨Ω,mΩ,P,h,hP,hh⟩ := LQGMetric.GFFExist.exists_wholePlaneGFF
  letI := hP
  let φ0 : TestC0 := ⟨φ,hφ⟩
  have hm : AEMeasurable (fun ω=>h ω φ) P := ((LQGMetric.GFFInv.measurable_pair φ).comp hh.measurable).aemeasurable
  have hv := variance_nonneg (fun ω=>h ω φ) P
  rw [← covariance_self hm] at hv
  rw [show (fun ω=>h ω φ)=(fun ω=>h ω φ0.1) from rfl,hh.covariance_eq φ0 φ0] at hv
  unfold LQGMetric.logCov planeCov at *
  convert hv using 1
  congr 1
  funext z
  congr 1
  funext w
  ring

theorem planeCov_smul_self (φ : PlaneTest) (c : ℝ) : planeCov (c • φ) (c • φ)=c^2*planeCov φ φ := by
  unfold planeCov
  have h (z : ℂ) : (∫ w,-Real.log ‖z-w‖*(c • φ) z*(c • φ) w)=
      c^2*∫ w,-Real.log ‖z-w‖*φ z*φ w := by
    rw [← integral_const_mul]
    congr 1
    funext w
    change -Real.log ‖z-w‖*(c*φ z)*(c*φ w)=_
    ring
  simp_rw [h,integral_const_mul]

/-- Every reference zero-mass evaluation is its exact centered real
Gaussian, including the absence of any contribution from the anchor. -/
theorem wp_anchored_zeroMass (p : Seed) (hp : p.good) (φ : PlaneTest) (hφ : mass φ=0) :
    (wpField p.r).map (fun g=>anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor g φ)=
      gaussianReal 0 (planeCov φ φ).toNNReal := by
  letI : IsProbabilityMeasure (wpField p.r) := (wpField_isWP p hp).1
  let F (g : WPField p.r) := anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor g φ
  have hFm : Measurable F := (measurable_distOn_apply φ).comp (measurable_anchorLift _ _)
  letI : IsProbabilityMeasure ((wpField p.r).map F) := (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext c
  have hmass : mass (c • φ)=0 := by unfold mass;change (∫ z,c*φ z)=0;rw [integral_const_mul,show (∫ z,φ z)=0 from hφ,mul_zero]
  have hres : resonant p.r (c • φ) := ⟨0,by rw [hmass];simp⟩
  have hχ (g : WPField p.r) : cis (c*F g)=g.character (c • φ) := by
    obtain ⟨h,rfl⟩ := Quot.exists_rep g
    change cis (c*(anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor (reduceField p.r h)) φ)=(reduceField p.r h).character (c • φ)
    rw [anchorLift_reduce,anchorField,shift_apply_window,hφ,mul_zero,add_zero,
      character_reduce_window (seed_r_pos hp) mass_entrancePlaneAnchor hres]
    rw [map_smul,smul_eq_mul]
  rw [charFun_apply_real,integral_map hFm.aemeasurable (by fun_prop),charFun_gaussianReal]
  have he : (fun g : WPField p.r=>Complex.exp ((c:ℂ)*(F g:ℂ)*Complex.I))=fun g=>g.character (c • φ) := by
    funext g
    rw [← hχ]
    unfold cis
    congr 1
    push_cast;ring
  rw [he,(wpField_isWP p hp).2 _ hres,if_pos hmass,planeCov_smul_self,Real.coe_toNNReal _ (planeCov_nonneg_zeroMass φ hφ)]
  unfold charGaussian
  push_cast
  ring_nf

end IGBlueprint.Lib.N21_2
