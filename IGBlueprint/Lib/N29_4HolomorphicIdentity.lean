import IGBlueprint.Lib.N29_4HolomorphicIntegral
import IGBlueprint.Lib.N29_4HighPlane

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The imaginary equation on a dense set in a high half-plane determines
the complex equation on the whole bounded-window survivor. -/
theorem imaginary_to_complex_clock {a : HalfPath} (ha : a.valid) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    {R L : ℝ} (hR : 0 < R) (hL : 8*R+2 < L) {T : ℝ≥0}
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    (t : ℝ≥0) (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {D : Set {z : ℂ | L < z.im}} (hD : Dense D)
    (hIm : ∀ z ∈ D, 2*((z : ℂ).im-(a.g (min t T) z).im) =
      ∫ u, -((a.g (min u T) z-(W (min u T) : ℂ))⁻¹).im ∂ν) :
    ∀ z ∈ a.exterior T, a.g (min t T) z-z =
      (1/2 : ℂ)*(∫ u, (a.g (min u T) z-(W (min u T) : ℂ))⁻¹ ∂ν) := by
  let U : Set ℂ := {z | L < z.im}
  let F := fun z u => (a.g (min u T) z-(W (min u T) : ℂ))⁻¹
  let J := fun z => ∫ u, F z u ∂ν
  let G := fun z => a.g (min t T) z-z-(1/2 : ℂ)*J z
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUS : U ⊆ a.exterior T := fun z hz =>
    high_survives_at ha hR hK (hL.trans hz) le_rfl (mem_closedBall_self zero_le_one)
  have hGdiff : DifferentiableOn ℂ G (a.exterior T) := by
    have hg : DifferentiableOn ℂ (a.g (min t T)) (a.exterior (min t T)) := by
      rw [exterior_eq_fill ha]; exact (actual_mapOut ha _).1.1
    exact ((hg.mono (exterior_antitone ha (min_le_right _ _))).sub differentiableOn_id).sub
      ((differentiable_const (c := (1/2:ℂ))).differentiableOn.mul (surviving_integral_holomorphic ha hW T ν))
  have hFbound (z : ℂ) (hz : 8*R+2 < z.im) (u : ℝ≥0) : ‖F z u‖ ≤ 2/z.im := by
    have hk := (fillH_mono (image_mono (Icc_subset_Icc_right (min_le_right u T)))).trans hK
    have hg := high_map_im_at ha (min u T) hR hk (show 8*R < z.im by linarith)
    have hn : z.im/2 ≤ ‖a.g (min u T) z-(W (min u T) : ℂ)‖ := by
      have h := (le_abs_self ((a.g (min u T) z-(W (min u T) : ℂ)).im)).trans (abs_im_le_norm _)
      rw [sub_im,ofReal_im,sub_zero] at h; linarith
    dsimp [F]; rw [norm_inv]
    exact (inv_anti₀ (by linarith : 0 < z.im/2) hn).trans_eq (by field_simp)
  have hFint (z : ℂ) (hz : z ∈ U) : Integrable (F z) ν := by
    let p : ℝ≥0 → Iic T × a.exterior T := fun u => (⟨min u T,mem_Iic.2 (min_le_right _ _)⟩,⟨z,hUS hz⟩)
    have hp : Continuous p := ((continuous_id.min continuous_const).subtype_mk _).prodMk continuous_const
    have h := (actual_joint_read ha T).1.comp hp
    have h' : Continuous (fun u => a.g (min u T) z-(W (min u T) : ℂ)) :=
      h.sub (continuous_ofReal.comp (hW.comp (continuous_id.min continuous_const)))
    have hc : Continuous (F z) := h'.inv₀ (fun u => by
      have hi := high_map_im_at ha (min u T) hR
        ((fillH_mono (image_mono (Icc_subset_Icc_right (min_le_right u T)))).trans hK)
        (show 8*R < z.im by exact (by linarith : 8*R < L).trans hz)
      intro he
      have hh := congrArg im he
      simp [sub_im] at hh
      change L < z.im at hz
      linarith)
    exact Integrable.mono' (integrable_const (2/z.im)) hc.aestronglyMeasurable
      (Eventually.of_forall (hFbound z (hL.trans hz)))
  have hzeroD : ∀ z ∈ D, (G z).im = 0 := by
    intro z hz
    have hi := hIm z hz
    rw [integral_neg] at hi
    have hJ : (J z).im = ∫ u, (F z u).im ∂ν := (integral_im (hFint z z.2)).symm
    change 2*((z : ℂ).im-(a.g (min t T) z).im) = -(∫ u, (F z u).im ∂ν) at hi
    dsimp [G]; rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,hJ]
    linarith
  have hgc : Continuous (fun z : U => (G z).im) :=
    continuous_im.comp ((hGdiff.continuousOn.mono hUS).domRestrict)
  have hclosed : IsClosed {z : U | (G z).im = 0} := isClosed_eq hgc continuous_const
  have hsub : D ⊆ {z : U | (G z).im = 0} := hzeroD
  have h := closure_minimal hsub hclosed
  rw [hD.closure_eq] at h
  have hzero (z : ℂ) (hz : z ∈ U) : (G z).im = 0 := h (mem_univ (⟨z,hz⟩ : U))
  have hUc : IsConnected U := (convex_halfSpace_im_gt L).isConnected ⟨((L+1:ℝ):ℂ)*I,by change L < (((L+1:ℝ):ℂ)*I).im; simp [mul_im]⟩
  obtain ⟨c,hc⟩ := (hGdiff.mono hUS).analyticOnNhd hU |>.eq_const_of_im_eq_const hzero hU hUc
  have hcz : c = 0 := by
    have hb (r : ℝ) (hr : L < r) : ‖c‖ ≤ (4*R^2+ν.real univ)/r := by
      let z := (r : ℂ)*I
      have hz : z ∈ U := by change L < z.im; simpa [z,mul_im] using hr
      have hr0 : 0 < r := by linarith
      have hzH : z ∈ H := by change 0 < z.im; simpa [z,mul_im] using hr0
      have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
      have hzIm : z.im = r := by simp [z,mul_im]
      have hk := (fillH_mono (image_mono (Icc_subset_Icc_right (min_le_right t T)))).trans hK
      have hg := uniform_map_decay ha (min t T) hR hk hzH (by rw [hzN]; linarith)
      rw [hzN] at hg
      have hJ : ‖J z‖ ≤ (2/r)*ν.real univ := by
        apply norm_integral_le_of_norm_le_const
        exact Eventually.of_forall fun u => by simpa [hzIm] using hFbound z (hL.trans hz) u
      rw [←hc z hz]
      dsimp [G]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      calc
        _ ≤ 4*R^2/r+(1/2)*((2/r)*ν.real univ) := add_le_add hg (mul_le_mul_of_nonneg_left hJ (by norm_num))
        _ = _ := by ring
    have hlim : Tendsto (fun r : ℝ => (4*R^2+ν.real univ)/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hn := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by filter_upwards [eventually_gt_atTop L] with r hr; exact hb r hr)
    exact norm_eq_zero.1 (le_antisymm hn (norm_nonneg _))
  have hA := hGdiff.analyticOnNhd (exterior_open ha T)
  have hconn : IsPreconnected (a.exterior T) := by rw [exterior_eq_fill ha]; exact (prefix_hull ha T).isConnected.isPreconnected
  obtain ⟨z₀,hz₀⟩ := hUc.nonempty
  have he : G =ᶠ[𝓝 z₀] (fun _ => (0:ℂ)) := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact (hc z hz).trans hcz
  have hEq := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn (hUS hz₀) he
  intro z hz
  exact sub_eq_zero.1 (hEq hz)

end IGBlueprint.Lib.N29_4
