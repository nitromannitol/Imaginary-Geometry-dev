import IGBlueprint.Lib.N24_3ProperOldTrack
import IGBlueprint.Lib.N29_1OldImage

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_2

/-- Uniform interior approximation of an intact circular old point.
The same genuine radial solution stays in the separated collar for
every intermediate time and is bounded by a single Gronwall constant. -/
theorem old_arc_uniform_approx {W : Angle} {T : ℝ≥0} {v : ℝ→ℝ} (hC : ColHyp W v T) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ z∈D,dist z (cis (v 0))<δ→
      ∃ a,DiskSol W T z a ∧
        (∀ u∈Icc 0 (T:ℝ),‖a u-cis (v u)‖≤ sg W v u/8) ∧
        ∀ u∈Icc 0 (T:ℝ),dist (a u) (cis (v u))≤dist z (cis (v 0))*C := by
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
  let K := Real.toNNReal (1+2/(m*m))
  refine ⟨m/8,Real.exp ((K:ℝ)*T),by positivity,Real.exp_pos _,?_⟩
  intro z hz hzd
  obtain ⟨a,ha,hb⟩ := hNear z hz hzd
  refine ⟨a,ha,?_,?_⟩
  · exact fun u hu => (hb u hu).le
  · intro r hr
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
      (δ := dist z (cis (v 0))) (by rw [ha.1]) r hr
    have hKr : (K:ℝ)*r≤K*T := mul_le_mul_of_nonneg_left hr.2 K.coe_nonneg
    exact hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa using hKr)) dist_nonneg)

/-- One sequence of genuinely surviving interior points approximates
the intact circle trajectory uniformly over the entire time window. -/
theorem exists_uniform_old_arc_sequence {W : Angle} {T : ℝ≥0} {v : ℝ→ℝ}
    (hC : ColHyp W v T) :
    ∃ z : ℕ→ℂ,∃ y : ℕ→ℝ→ℂ,(∀ n,DiskSol W T (z n) (y n)) ∧
      ∀ ε>0,∀ᶠ n in atTop,∀ u∈Icc 0 (T:ℝ),dist (y n u) (cis (v u))<ε := by
  obtain ⟨δ,C,hδ,hCpos,hnear⟩ := old_arc_uniform_approx hC
  have hseq := tendsto_rseq (cis (v 0))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hseq) δ hδ)
  let z := fun n : ℕ=>rseq (cis (v 0)) (n+N)
  have hgood (n : ℕ) : ∃ y,DiskSol W T (z n) y ∧
      (∀ u∈Icc 0 (T:ℝ),‖y u-cis (v u)‖≤ sg W v u/8) ∧
      ∀ u∈Icc 0 (T:ℝ),dist (y u) (cis (v u))≤dist (z n) (cis (v 0))*C :=
    hnear _ (rseq_mem (norm_cis _) _) (hN _ (Nat.le_add_left _ _))
  choose y hy _ hbound using hgood
  refine ⟨z,y,hy,?_⟩
  intro ε hε
  have hz : Tendsto z atTop (𝓝 (cis (v 0))) := hseq.comp (tendsto_add_atTop_nat N)
  filter_upwards [(Metric.tendsto_nhds.1 hz) (ε/C) (div_pos hε hCpos)] with n hn u hu
  exact (hbound n u hu).trans_lt ((lt_div_iff₀ hCpos).1 hn)

end IGBlueprint.Lib.N24_3
