import IGBlueprint.Lib.N21_1DiskSimultMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory LQGMetric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N21_1Pair

/-- The uniform coordinate bound extends to all tests supported in the
same exhaustion compact by continuity and density. -/
theorem disk_coord_bound_all (T : DiskField) (n k : ℕ)
    (hB : ∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |T (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c)
    (ψ : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ)) :
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ := by
  let S : Set 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) := {ψ |
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ}
  have hS : IsClosed S := isClosed_le ((T.continuous.comp (iotaK dWin n).continuous).abs)
    (continuous_const.mul ((ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k))
  have hsub : (combSub dWin n : Set _) ⊆ S := by
    rintro ψ ⟨c,hc⟩
    have hs : tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n := by rw [hc]; exact ψ.tsupport_subset
    have he : mkT dWin _ hs=ψ := by ext x; exact DFunLike.congr_fun hc x
    have hh := hB c hs
    rw [hc,diskCoordNorm,dif_pos hs,he] at hh
    exact hh
  apply hS.closure_subset_iff.2 hsub
  rw [(dense_combSub dWin n).closure_eq]
  exact mem_univ _

/-- Coordinate continuity and uniform local seminorm bounds give weak
continuity of the entire distribution process on its live times. -/
theorem disk_mean_weakContinuous {S : Set ℝ≥0} (M : ℝ≥0 → DiskField)
    (hC : ∀ c : CoordJ,ContinuousOn (fun t => M t (comb dWin c)) S)
    (hB : ∀ n : ℕ,∃ k : ℕ,∀ t∈S,∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |M t (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c) (φ : DiskTest) :
    ContinuousOn (fun t => M t φ) S := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT dWin φ hn
  have hψ : iotaK dWin n ψ=φ := by ext; rfl
  obtain ⟨k,hk⟩ := hB n
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeqK dWin n) ψ)
  choose l hl using hv
  have hcont (i : ℕ) : ContinuousOn (fun t => M t (iotaK dWin n (v i))) S := by
    have hEq : iotaK dWin n (v i)=comb dWin (Finsupp.single (n,l i) 1) := by
      rw [← hl i,comb_single]
      rfl
    rw [hEq]
    exact hC _
  have hlim' : Tendsto (fun i => (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k (ψ-v i)) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ψ-v i) atTop (𝓝 (ψ-ψ)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at hh
    have hc := (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k
    simpa only [Function.comp_apply,map_zero,mul_zero] using ((hc.tendsto 0).comp hh).const_mul (k:ℝ)
  have hu : TendstoUniformlyOn (fun i t => M t (iotaK dWin n (v i))) (fun t => M t φ) atTop S := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_order.1 hlim').2 ε hε] with i hi t ht
    rw [Real.dist_eq,← hψ,← map_sub,← map_sub]
    exact (disk_coord_bound_all (M t) n k (hk t ht) (ψ-v i)).trans_lt hi
  exact hu.continuousOn (Eventually.of_forall hcont).frequently

end IGBlueprint.Lib.N21_1Pair
