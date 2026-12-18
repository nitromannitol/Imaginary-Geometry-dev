import IGBlueprint.Lib.N29_1OldTrack
import IGBlueprint.Lib.N20_2ColC
import IGBlueprint.Lib.SchrammWilson

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N20_2

/-- Every non-pole circular trajectory admits a relative interior neighborhood
of genuine forward radial solutions, and the forward map converges to its
terminal point there. The existing force-point collar applies to this
arbitrary old-point trajectory. -/
theorem forward_old_arc {W : Angle} {T : ℝ≥0} {v : ℝ → ℝ} (hC : ColHyp W v T) :
    radialDomain W T ∈ 𝓝[D] (cis (v 0)) ∧
      Tendsto (radialMap W T) (𝓝[D] (cis (v 0))) (𝓝 (cis (v T))) := by
  obtain ⟨m,hm,hm'⟩ := hC.exists_min
  let k := fun u => 1/(2*sg W v u^2)
  let A := fun u => ∫ r in (0 : ℝ)..u, k r
  have hkc : ContinuousOn k (Icc 0 (T : ℝ)) :=
    continuousOn_const.div ((hC.continuousOn_sg.pow 2).const_mul 2)
      (fun u hu => by have := hm.trans_le (hm' u hu); positivity)
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hAd (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) :
      HasDerivWithinAt A (1/(2*sg W v u^2)) (Icc 0 (T : ℝ)) u :=
    SW.hasDerivWithinAt_integral_Icc hkc hu
  have hAnon (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : 0 ≤ A u :=
    intervalIntegral.integral_nonneg hu.1 (fun r _ => by dsimp [k]; positivity)
  have hc (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : m ≤ sg W v u*Real.exp ((1/2)*A u) := by
    have h1 : 1 ≤ Real.exp ((1/2)*A u) := Real.one_le_exp_iff.2 (by linarith [hAnon u hu])
    exact (hm' u hu).trans (le_mul_of_one_le_right (hm.trans_le (hm' u hu)).le h1)
  have hNear (z : ℂ) (hz : z ∈ D) (hzd : dist z (cis (v 0)) < m/8) :
      ∃ a, DiskSol W T z a ∧ ∀ u ∈ Icc 0 (T : ℝ), ‖a u-cis (v u)‖ < sg W v u/8 := by
    have hzd' : ‖z-cis (v 0)‖ < (1-(1/2 : ℝ))/4*m := by rw [← dist_eq_norm]; linarith
    obtain ⟨a,ha,hb⟩ := hC.exists_diskSol rfl (by norm_num : 0 < (1/2 : ℝ))
      (by norm_num) hA0 hAd hc (mem_ball_zero_iff.1 hz) hzd'
    exact ⟨a,ha,fun u hu => by linarith [hb u hu]⟩
  have hN : ∀ᶠ z in 𝓝[D] (cis (v 0)), z ∈ D ∧ dist z (cis (v 0)) < m/8 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (show 0 < m/8 by positivity))]
      with z hz hb
    exact ⟨hz,mem_ball.1 hb⟩
  refine ⟨hN.mono (fun z hz => let ⟨a,ha,_⟩ := hNear z hz.1 hz.2; ⟨a,ha⟩),?_⟩
  let K := Real.toNNReal (1+2/(m*m))
  have hbound : ∀ᶠ z in 𝓝[D] (cis (v 0)),
      dist (radialMap W T z) (cis (v T)) ≤ dist z (cis (v 0))*Real.exp ((K : ℝ)*T) := by
    filter_upwards [hN] with z hz
    obtain ⟨a,ha,hb⟩ := hNear z hz.1 hz.2
    have hfar (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) : m ≤ ‖1-a u*cis (-W u.toNNReal)‖ := by
      have hs := hC.hs u hu
      have ha' : ‖a u-cis (v u)‖ ≤ Real.sin ((v u-W u.toNNReal)/2)/2 := by
        have h := hb u hu
        change ‖a u-cis (v u)‖ < Real.sin ((v u-W u.toNNReal)/2)/8 at h
        linarith
      have hh := le_norm_one_sub hs.le ha'
      have hm'' := hm' u hu
      change m ≤ Real.sin ((v u-W u.toNNReal)/2) at hm''
      linarith
    have hvfar (u : ℝ) (hu : u ∈ Icc 0 (T : ℝ)) :
        m ≤ ‖1-cis (v u)*cis (-W u.toNNReal)‖ := by
      have hs := hC.hs u hu
      have hh := le_norm_one_sub hs.le (ζ := cis (v u)) (by rw [sub_self,norm_zero]; positivity)
      have hm'' := hm' u hu
      change m ≤ Real.sin ((v u-W u.toNNReal)/2) at hm''
      linarith
    have hg := dist_le_of_trajectories_ODE_of_mem (v := radField W)
      (s := fun u => {ζ | m ≤ ‖1-ζ*cis (-W u.toNNReal)‖}) (K := K)
      (fun u _ => radQ_field_lipschitz_far (cis (-W u.toNNReal)) hm)
      (diskSol_continuousOn ha) (diskSol_hasDerivWithinAt_Ici ha)
      (fun u hu => hfar u (Ico_subset_Icc_self hu)) hC.continuousOn_cis
      (fun u hu => (hC.hasDerivWithinAt_cis (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (fun u hu => hvfar u (Ico_subset_Icc_self hu))
      (δ := dist z (cis (v 0))) (by rw [ha.1]) T ⟨T.coe_nonneg,le_rfl⟩
    rw [radialMap_eq ha]
    simpa only [sub_zero] using hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbound,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (cis (v 0)) (div_pos hε (Real.exp_pos ((K : ℝ)*T))))] with z hb hz
  exact hb.trans_lt ((lt_div_iff₀ (Real.exp_pos _)).1 (mem_ball.1 hz))

/-- An intact plane old point has a genuine early-chart interior neighborhood
which survives the capacity interval, with the forward radial chart limiting
to its actual later circular value. -/
theorem old_point_forward_limit {e : PlaneRay} (he : e.generated) {s t x y : ℝ}
    (hst : s < t) (hold : e.oldPoint s t x y) :
    let T := (t-s).toNNReal
    let W := (e.inward s).W
    radialDomain W T ∈ 𝓝[D] (cis (x-e.U s)) ∧
      Tendsto (radialMap W T) (𝓝[D] (cis (x-e.U s))) (𝓝 (cis (y-e.U t))) := by
  intro T W
  obtain ⟨θ,hC,h0,h1,-⟩ := old_point_angle he hst hold
  have hh := forward_old_arc hC
  rwa [h0,h1] at hh

end IGBlueprint.Lib.N29_1
