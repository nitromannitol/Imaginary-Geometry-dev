import IGBlueprint.Lib.N29_1OpeningClearance
import IGBlueprint.Lib.N29_1HarmonicBank
import IGBlueprint.Lib.N29_1S

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The real pivot is the unique cut-order angle of the finite chart's pole image. -/
theorem opening_pivot_spec (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0 < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    o.pivot ∈ Ioo 0 fullTurn ∧ cis (w+o.pivot) = o.poleImage := by
  intro o
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hnorm : ‖o.poleImage‖ = 1 := by
    change ‖cis w * star z / z‖ = 1
    rw [norm_div,norm_mul,show ‖cis w‖ = 1 from Complex.norm_exp_ofReal_mul_I _,norm_star,one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  have hcis : cis (Complex.arg o.poleImage) = o.poleImage := by
    have h := Complex.norm_mul_exp_arg_mul_I o.poleImage
    rwa [hnorm,Complex.ofReal_one,one_mul] at h
  have hne : o.poleImage ≠ cis w := by
    intro h
    change cis w*star z/z = cis w at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero ((w : ℂ)*Complex.I)) ((div_eq_iff hz0).1 h)
    have h'' := congrArg Complex.im h'
    simp at h''
    linarith
  have hne' : cis (Complex.arg o.poleImage-w) ≠ 1 := by
    intro h
    have hh := congrArg (fun u : ℂ => cis w*u) h
    rw [← N21_2.cis_add,show w+(Complex.arg o.poleImage-w) = Complex.arg o.poleImage by ring,
      hcis,mul_one] at hh
    exact hne hh
  obtain ⟨k,hk⟩ := N21_1.exists_window hne'
  refine Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (w+y) = o.poleImage) ?_
  refine ⟨Complex.arg o.poleImage-w-2*π*k,hk,?_⟩
  rw [show w+(Complex.arg o.poleImage-w-2*π*k) = Complex.arg o.poleImage-2*π*k by ring,
    N21_1.cis_sub_int,hcis]

/-- The normalized real opening angle is strictly increasing and never passes
through the pole cut. -/
theorem opening_real_gap (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    let θ := fun u : ℝ => (o.lift (u : ℂ)).im-w
    StrictMonoOn θ (Ioo (-(3*R)) (3*R)) ∧ θ 0 = 0 ∧
      ∀ u ∈ Ioo (-(3*R)) (3*R), θ u ∈ Ioo (o.pivot-fullTurn) o.pivot := by
  intro o θ
  let I := Ioo (-(3*R)) (3*R)
  let U := ball (0 : ℂ) (3*R)
  have hI0 : (0 : ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hu
  obtain ⟨hL,hD⟩ := opening_log_specs w v ρ z R x hR hz
  have hθc : ContinuousOn θ I :=
    (Complex.continuous_im.comp_continuousOn (hL.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU)).sub continuousOn_const
  have hθ0 : θ 0 = 0 := by dsimp [θ]; rw [hL.2.1]; simp
  have hθd (u : ℝ) (hu : u ∈ I) : 0 < deriv θ u := by
    have hu' := Metric.isOpen_ball.mem_nhds (huU u hu)
    have hd := (hL.1.differentiableAt hu').hasDerivAt
    have he := hd.cexp.congr_of_eventuallyEq (eventuallyEq_of_mem hu' fun a ha => (hL.2.2 a ha).symm)
    have hEq := he.deriv
    rw [hL.2.2 _ (huU u hu)] at hEq
    obtain ⟨a,ha,har⟩ := opening_real_ratio_positive w v ρ z R x (show 0 < z.im by linarith) u
    have hfne : o.f (u : ℂ) ≠ 0 := by rw [← hL.2.2 _ (huU u hu)]; exact Complex.exp_ne_zero _
    change deriv o.f (u : ℂ) = o.f (u : ℂ)*deriv o.lift (u : ℂ) at hEq
    change deriv o.f (u : ℂ)/o.f (u : ℂ) = (a : ℂ)*Complex.I at har
    rw [hEq,mul_comm (o.f (u : ℂ)),mul_div_cancel_right₀ _ hfne] at har
    have hReal := hd.comp_ofReal
    have hθ := (N29_1.hasDerivAt_im hReal).sub_const w
    rw [hθ.deriv,har]
    simpa using ha
  have hmono : StrictMonoOn θ I := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hθc
    (fun u hu => hθd u (interior_subset hu))
  obtain ⟨hp,hp'⟩ := opening_pivot_spec w v ρ z R x (show 0 < z.im by linarith)
  have hskip (u : ℝ) (hu : u ∈ I) : θ u ≠ o.pivot ∧ θ u ≠ o.pivot-fullTurn := by
    have hcis := (opening_real_arguments w v ρ z R x hR hz u hu).2.1
    have hne := (opening_inv_f_real o (show 0 < o.z.im by dsimp [o,PlaneTurn.before]; linarith) u).1
    have hangle : o.f (u : ℂ) = cis (w+θ u) := by rw [hcis]; congr 1; dsimp [θ]; ring
    refine ⟨fun h => hne (by rw [hangle,h,hp']),fun h => hne (by
      rw [hangle,h,show w+(o.pivot-fullTurn) = w+o.pivot-2*π by unfold fullTurn; ring,
        PlaneTurn.cis_sub_two_pi,hp'])⟩
  have hpre := isPreconnected_Ioo.image θ hθc
  have h0im : (0 : ℝ) ∈ θ '' I := ⟨0,hI0,hθ0⟩
  refine ⟨hmono,hθ0,fun u hu => ⟨?_,?_⟩⟩
  · by_contra! hn
    obtain ⟨v,hv,hv'⟩ := hpre.Icc_subset (mem_image_of_mem θ hu) h0im ⟨hn,sub_nonpos.2 hp.2.le⟩
    exact (hskip v hv).2 hv'
  · by_contra! hn
    obtain ⟨v,hv,hv'⟩ := hpre.Icc_subset h0im (mem_image_of_mem θ hu) ⟨hp.1.le,hn⟩
    exact (hskip v hv).1 hv'

end IGBlueprint.Lib.N29_1
