import IGBlueprint.Lib.N27_4_JointSet

/-! The chart of the joint hull with an affine normalization (Node 27.4, card 147). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def jointMap (K : Set ℂ) (c d : ℝ) (z : ℂ) : ℂ :=
  Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K) ((c : ℂ) * z + d)

def jointArg (K : Set ℂ) (c d : ℝ) (z : ℂ) : ℝ :=
  -(Restart.canonDerivLog (fillH K) (jointMap K c d z)).im

theorem joint_map_spec {K : Set ℂ} (hh : IsHPHull (fillH K)) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    let f := jointMap K c d
    (∀ z ∈ H, ConformalImage.mapOut (fillH K) (f z) = (c : ℂ) * z + d) ∧
      DifferentiableOn ℂ f H ∧ BijOn f H (H \ fillH K) ∧ Lift H f (jointArg K c d) := by
  intro f
  have hbase := (ConformalImage.isMapOut_mapOut hh).1
  have hGb : BijOn (ConformalImage.mapOut (fillH K)) (H \ fillH K) H := hbase.2
  have hlog := (Restart.isCanonicalDerivLog_canonDerivLog hh).1
  have hLift : Lift (H \ fillH K) (ConformalImage.mapOut (fillH K))
      (fun z => (Restart.canonDerivLog (fillH K) z).im) := by
    refine ⟨Complex.continuous_im.comp_continuousOn hlog.1.continuousOn, fun z hz => ?_⟩
    have h1 := hlog.2 z hz
    have h2 := Restart.exp_eq_norm_mul_exp_im (Restart.canonDerivLog (fillH K) z)
    rw [h1, mul_comm Complex.I] at h2
    refine ⟨?_, h2⟩
    rw [← h1]
    exact Complex.exp_ne_zero _
  have hr : RightInvOn (Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K))
      (ConformalImage.mapOut (fillH K)) H := hGb.surjOn.rightInvOn_invFunOn
  have hl : LeftInvOn (Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K))
      (ConformalImage.mapOut (fillH K)) (H \ fillH K) := hGb.injOn.leftInvOn_invFunOn
  have hm : MapsTo (Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K)) H
      (H \ fillH K) := hGb.surjOn.mapsTo_invFunOn
  obtain ⟨hid, hil⟩ := N5_2.inverse_lift hh.isOpen N1_1.isOpen_H hbase.1 hLift hl hr hm
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hp : MapsTo (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) H H := fun z hz => by
    change 0 < ((c : ℂ) * z + (d : ℂ)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos hc hz
  have hpc : Continuous fun z : ℂ => (c : ℂ) * z + (d : ℂ) := by fun_prop
  have hpb : BijOn (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) H H := by
    refine ⟨hp, fun z _ w _ h => mul_left_cancel₀ hc0 (add_right_cancel h), fun w hw => ?_⟩
    refine ⟨(w - (d : ℂ)) / (c : ℂ), ?_, ?_⟩
    · change 0 < ((w - (d : ℂ)) / (c : ℂ)).im
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw hc
    · change (c : ℂ) * ((w - (d : ℂ)) / (c : ℂ)) + (d : ℂ) = w
      rw [mul_div_cancel₀ _ hc0, sub_add_cancel]
  have hib : BijOn (Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K)) H
      (H \ fillH K) := ⟨hm, hr.injOn, fun z hz => ⟨_, hGb.mapsTo hz, hl hz⟩⟩
  refine ⟨fun z hz => hr (hp hz), ?_, hib.comp hpb, ?_, fun z hz => ?_⟩
  · exact hid.comp (by fun_prop) hp
  · exact hil.1.comp hpc.continuousOn hp
  · have h1 := (hid.differentiableAt (N1_1.isOpen_H.mem_nhds (hp hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) (c : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)
    have h3 := (h1.comp z h2).deriv
    obtain ⟨q1, q2⟩ := hil.2 _ (hp hz)
    have h4 : deriv f z =
        deriv (Function.invFunOn (ConformalImage.mapOut (fillH K)) (H \ fillH K))
          ((c : ℂ) * z + (d : ℂ)) * (c : ℂ) := h3
    refine ⟨?_, ?_⟩
    · rw [h4]
      exact mul_ne_zero q1 hc0
    · rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul]
      exact (congrArg (fun w : ℂ => w * (c : ℂ)) q2).trans (mul_right_comm _ _ _)

end IGBlueprint.Lib.N27_4
