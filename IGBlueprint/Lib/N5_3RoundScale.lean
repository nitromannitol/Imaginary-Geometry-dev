import IGBlueprint.Lib.N5_3RoundPocketLift
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N4_2 N5_3LiftDivide N5_3LiftTransport N5_3LiftRoundBase N5_3LiftEndPair N5_3LiftComposition
open QuantumZipper.CA (cayley cayleyInv)

def roundScale (a : ℝ) (z : ℂ) : ℂ := sphereRound (dilation a (roundSphere z))

theorem roundScale_facts {a : ℝ} (ha : 0 < a) :
    ContinuousOn (roundScale a) (closedBall (0 : ℂ) 1) ∧
    InjOn (roundScale a) (closedBall (0 : ℂ) 1) ∧
    MapsTo (roundScale a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    MapsTo (roundScale a) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
    EqOn (roundScale a) (cayley ∘ (fun z : ℂ => (a : ℂ)*z) ∘ cayleyInv) (ball (0 : ℂ) 1) ∧
    roundScale a (-1) = -1 ∧ roundScale a 1 = 1 := by
  have hf : MapsTo (fun z : ℂ => (a : ℂ)*z) H H := by
    intro z hz
    change 0 < ((a : ℂ)*z).im
    simpa [Complex.mul_im] using mul_pos ha hz
  have hm : MapsTo (dilation a) (closure half) (closure half) := by
    rw [N17_2Chart.dilation_eq]
    exact N17_2Chart.mapsTo_aff ha 0
  have hc : Continuous (dilation a) := by rw [N17_2Chart.dilation_eq]; exact N17_2Chart.continuous_aff ha 0
  have hmap (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : dilation a (roundSphere z) ∈ closure half :=
    hm (roundSphere_closed hz).1
  have he : EqOn (roundScale a) (cayley ∘ (fun z : ℂ => (a : ℂ)*z) ∘ cayleyInv) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [roundScale,roundSphere_inside hz]
    change sphereRound (pt ((a : ℂ)*cayleyInv z)) = _
    rw [sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (hf (QuantumZipper.CA.cayleyInv_mem_H hz)).le)]
    rfl
  refine ⟨sphereRound_cont.comp (hc.continuousOn.comp roundSphere_cont (fun _ _ => mem_univ _)) hmap,?_,?_,?_,he,?_,?_⟩
  · intro z hz w hw he'
    have hh := sphereRound_inj (hmap z hz) (hmap w hw) he'
    have hi := N61_1.dilation_injective ha.ne' hh
    rw [←(roundSphere_closed hz).2,←(roundSphere_closed hw).2,hi]
  · intro z hz
    rw [he hz]
    exact QuantumZipper.CA.cayley_mem_ball (hf (QuantumZipper.CA.cayleyInv_mem_H hz))
  · intro z hz
    rw [←sphereRound_image_closed]
    exact mem_image_of_mem _ (hmap z hz)
  · rw [roundScale,←sphereRound_zero,roundSphere_at N6_6.pt_zero_mem_closure_half]
    change sphereRound (pt ((a : ℂ)*0)) = sphereRound (pt 0)
    rw [mul_zero]
  · rw [roundScale,←sphereRound_pole,roundSphere_at N4_5.pole_mem_closure_half]
    rfl

theorem roundScale_differentiable {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (roundScale a) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.congr ?_ (roundScale_facts ha).2.2.2.2.1
  intro z hz
  have hci := QuantumZipper.CA.differentiableAt_cayleyInv (show z ≠ 1 from fun h => by simpa [h] using hz)
  have hmul : DifferentiableAt ℂ (fun z : ℂ => (a : ℂ)*z) (cayleyInv z) := (differentiable_id.const_mul _).differentiableAt
  have hfm : 0 < ((a : ℂ)*cayleyInv z).im := by simpa [Complex.mul_im] using mul_pos ha (QuantumZipper.CA.cayleyInv_mem_H hz)
  exact ((QuantumZipper.CA.differentiableAt_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hfm.le)).comp z (hmul.comp z hci)).differentiableWithinAt

/-- Positive dilation has a round divided-difference lift calibrated at the
fixed end pair. -/
theorem roundScale_lift {a : ℝ} (ha : 0 < a) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (B z) (dd (roundScale a) z.1 z.2)) ∧
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B ((-1 : ℂ),1) = 0 ∧
      ∀ z ∈ H, B (cayley z,cayley z) =
        cayleyCorrection ((a : ℂ)*z) ((a : ℂ)*z)-cayleyCorrection z z := by
  let D := ball (0 : ℂ) 1
  let f := fun z : ℂ => (a : ℂ)*z
  have hfd : Differentiable ℂ f := differentiable_id.const_mul _
  have hfm : MapsTo f H H := by
    intro z hz
    change 0 < ((a : ℂ)*z).im
    simpa [Complex.mul_im] using mul_pos ha hz
  have hfi : InjOn f H := fun _ _ _ _ h => mul_left_cancel₀ (by exact_mod_cast ha.ne') h
  have hzero : ∀ p ∈ H ×ˢ H, ArgOf ((fun _ : ℂ × ℂ => (0 : ℝ)) p) (dd f p.1 p.2) := by
    intro p _
    have hdd : dd f p.1 p.2 = (a : ℂ) := by
      by_cases h : p.1 = p.2
      · simp [dd,h,f,deriv_const_mul]
      · simp only [dd,if_neg h,f,←mul_sub]
        field_simp [sub_ne_zero.mpr (Ne.symm h)]
    rw [hdd]
    exact ⟨by exact_mod_cast ha.ne',by simp [abs_of_pos ha,cis]⟩
  obtain ⟨B,hB,hB',hform⟩ := N5_3LiftRoundChart.exists_round_dd_lift hfd.differentiableOn hfm hfi continuousOn_const hzero
  obtain ⟨hc,hi,hm,hm',he,h₀,h₁⟩ := roundScale_facts ha
  have hBarg (z : ℂ × ℂ) (hz : z ∈ D ×ˢ D) : ArgOf (B z) (dd (roundScale a) z.1 z.2) := by
    rw [dd_eq_of_eqOn isOpen_ball he z hz]
    exact hB' z hz
  refine ⟨B,hB,hBarg,?_,?_⟩
  · let S : Set (ℂ × ℂ) := {z | ∃ r t : ℝ, 0 < r ∧ r < t ∧ z = (cayley (r : ℂ),cayley (t : ℂ))}
    have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ (by norm_num)
    have hsphere (r : ℝ) : cayley (r : ℂ) = sphereRound (realPt r) :=
      (sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp))).symm
    have hS : S ⊆ distinctClosurePairs D := by
      rintro _ ⟨r,t,hr,hrt,rfl⟩
      rw [distinctClosurePairs]
      refine ⟨?_,?_,?_⟩
      · change cayley (r : ℂ) ∈ closure D
        rw [hcl,hsphere,←sphereRound_image_closed]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _)
      · change cayley (t : ℂ) ∈ closure D
        rw [hcl,hsphere,←sphereRound_image_closed]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _)
      · rw [hsphere,hsphere]
        intro h
        exact hrt.ne (Complex.ofReal_injective (OnePoint.coe_injective
          (sphereRound_inj (N9_8.realPt_mem_closure_half r) (N9_8.realPt_mem_closure_half t) h)))
    have hpair : ∀ z ∈ S, extendFrom (D ×ˢ D) B z =
        arg (roundScale a z.2-roundScale a z.1)-arg (z.2-z.1) := by
      rintro _ ⟨r,t,hr,hrt,rfl⟩
      have hlim := round_dd_boundary_limit (f := f) (x := r) (y := t)
        hfd.continuous.continuousWithinAt hfd.continuous.continuousWithinAt
        (by simp [f,Complex.mul_im]) (by simp [f,Complex.mul_im]) (tendsto_const_nhds) hform
      have hz := hS (show (cayley (r : ℂ),cayley (t : ℂ)) ∈ S from ⟨r,t,hr,hrt,rfl⟩)
      have hzcl : (cayley (r : ℂ),cayley (t : ℂ)) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hz.1,hz.2.1⟩
      have hArg := extendFrom_eq hzcl hlim
      have hscale (x : ℝ) : roundScale a (cayley (x : ℂ)) = cayley ((a*x : ℝ) : ℂ) := by
        rw [hsphere,roundScale,roundSphere_at (N9_8.realPt_mem_closure_half x)]
        change sphereRound (pt ((a : ℂ)*(x : ℂ))) = _
        rw [←Complex.ofReal_mul]
        exact (hsphere (a*x)).symm
      rw [hscale,hscale]
      change extendFrom (D ×ˢ D) B (cayley (r : ℂ),cayley (t : ℂ)) = _
      rw [hArg]
      simpa [f,←Complex.ofReal_mul] using principal_difference_of_corrections
        (x := r) (y := t) (X := a*r) (Y := a*t) (Or.inl ⟨hr.le,hrt,mul_nonneg ha.le hr.le,mul_lt_mul_of_pos_left hrt ha⟩)
    have hEnd : (((-1 : ℂ),1) : ℂ × ℂ) ∈ distinctClosurePairs D := by rw [distinctClosurePairs,hcl]; norm_num
    have hclS : (((-1 : ℂ),1) : ℂ × ℂ) ∈ closure S := by
      simpa [S] using (round_ray_end_pair_mem_closure (σ := 1) (by norm_num))
    have hcal := boundary_end_pair_calibration (convex_ball (0 : ℂ) 1) isOpen_ball
      (roundScale_differentiable ha) (hcl.symm ▸ hc) (hcl.symm ▸ hi)
      hB hBarg hS hEnd hclS (by norm_num) (by rw [h₀,h₁]; norm_num) hpair
    simpa [h₀,h₁] using hcal
  · intro z hz
    rw [hform _ ⟨QuantumZipper.CA.cayley_mem_ball hz,QuantumZipper.CA.cayley_mem_ball hz⟩,
      QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz.le)]
    simp [f]

end IGBlueprint.Lib.N5_3
