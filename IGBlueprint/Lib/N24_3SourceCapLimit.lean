import IGBlueprint.Lib.N24_3ShrinkHull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Continuity of the actual radial driver at its entrance gives
the shrinking filled-hull cap for arbitrary sequences of short
capacity increments. -/
theorem radial_cap_shrinks {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn W (Icc 0 T)) (hgen : ∀ u≤T,diskGenerated W u)
    {t : ℕ→ℝ≥0} (ht : ∀ n,t n≤T) (htlim : Tendsto t atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,D\radialDomain W (t n)⊆ball (cis (W 0)) ε := by
  intro ε hε
  let δ := min (ε/4) (1/2)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : 2*δ≤ε := by dsimp [δ];linarith [min_le_left (ε/4) (1/2),hε]
  have hc : ContinuousWithinAt (fun u=>cis (W u)) (Icc 0 T) 0 :=
    (by unfold cis;fun_prop : Continuous cis).continuousAt.comp_continuousWithinAt (hW 0 ⟨le_rfl,zero_le⟩)
  obtain ⟨a,ha,ha'⟩ := Metric.continuousWithinAt_iff.1 hc (δ/4) (by positivity)
  have htlim' : Tendsto (fun n=>(t n:ℝ)) atTop (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp htlim
  filter_upwards [htlim'.eventually (Iio_mem_nhds (show 0<δ^2/64 by positivity)),
    htlim'.eventually (Iio_mem_nhds ha)] with n hn hn'
  apply (radial_hull_small_cap (fun u hu=>hgen _ (hu.trans (ht n))) hδ hδ1 hn ?_).trans
    (ball_subset_ball hδε)
  intro u hu
  have hu' : u.toNNReal≤t n := Real.toNNReal_le_iff_le_coe.2 hu.2
  have huT : u.toNNReal∈Icc 0 T := ⟨zero_le,hu'.trans (ht n)⟩
  have hdist : dist u.toNNReal (0:ℝ≥0)<a := by
    rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ hu.1]
    exact hu.2.trans_lt hn'
  exact (ha' huT hdist).le

end IGBlueprint.Lib.N24_3
