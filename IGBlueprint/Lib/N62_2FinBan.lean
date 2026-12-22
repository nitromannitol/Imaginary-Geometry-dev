import IGBlueprint.Lib.N62_2FinCrn
import IGBlueprint.Lib.N43_3FinRsmBnk
import IGBlueprint.Lib.N43_3FinRsm

/-!
# Node 62.2: the mean at the banks of the ray, for all heights of the flow

As `N43_3Fin.Rsm.ae_bank`, for all `0 < k < 4`: the past need not be simple if the values of the chart lie in the exterior.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N22_1Fin (SamePast)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem ae_bnk (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {M : HField → HField}
    (hMh : ∀ᵐ h ∂b.law, HarmonicDist (M h) (points ((run k θ b z).complement h)))
    (hC : N30_2Fin.Compares (srv k θ b z).b b.law (id : HField → HField) (srv k θ b z).z (rays k θ b z)
      (run k θ b z).complement M) :
    ∀ᵐ h ∂b.law, ∀ q : ℚ, Ray.live (around hWin z) (halfRay k θ b z h) q →
      ∃ e : PlaneRay, N29_7Fin.Fine e ∧ N27_1Fin.Reads hWin z (halfRay k θ b z h) e q ∧
        Bnk k θ z (H \ (halfPath k θ b z h).finiteTrace) (hvalue (M h)) e q := by
  have hs := samples (θ := θ) hk hb hz
  have hbk := ae_all_iff.2 fun q : ℚ => ae_all_iff.2 fun n : ℕ =>
    N30_4Fin.sched_bank hs (A := (run k θ b z).complement) hC hMh (fun x => N25_1Fin.outside_le _ _ _ _) 0 (some (q : ℝ)) n
  filter_upwards [hbk, ae_rg (θ := θ) hk hb hz, ae_fine_half (θ := θ) hk hb hz, ae_plane (θ := θ) hk hb hz,
    ae_complement (θ := θ) hk hb hz, ae_range (θ := θ) hk hb hz] with h h1 hr hf hpl hco hra q hq
  obtain ⟨e, he, hc⟩ := hpl q hq
  have hR := N27_1Fin.reads_of_clock hr hf hq hc
  refine ⟨e, he, hR, fun f R hfR hbank hmap hexte y hy => ?_⟩
  obtain ⟨n, hn⟩ := id hq
  set g := halfRay k θ b z h with hg
  have hT : N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n) = q := min_eq_left hn
  have h2 := (h1 q n).2
  change points ((run k θ b z).complement h) ⊆ points hWin \ (· + z) '' (g n).trace
    (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n)) → ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) - z ∈ (g n).trace (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n))) →
        MapsTo f (halfDisk R) (points ((run k θ b z).complement h)) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun w => hvalue (M h) (f w) - ((g n).mean (.flow k 0 0)
            (N30_2Fin.stp (some (q : ℝ)) (exhauster (around hWin z) n) (g n)) (f w - z) - θ * chi k))
              (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) at h2
  rw [hT, hco] at h2
  have ha : (g n).absolute q = e.absolute q := by
    rw [← hc]; exact (hr.level_absolute (Nat.sInf_le hn) (N25_1Fin.Rg.clock_le hq)).symm
  have hsp : SamePast (g n) e q := by
    have a1 := SamePast.absolute (g n) (q : ℝ)
    have a2 := SamePast.absolute e (q : ℝ)
    rw [ha] at a1
    exact ⟨a1.U.trans a2.U.symm, a1.X.trans a2.X.symm, a1.η.trans a2.η.symm⟩
  have h0 : Tendsto (g n).η atBot (𝓝 0) := (hr.adm n).tendsto
  have hsub : H \ (halfPath k θ b z h).finiteTrace ⊆ points hWin \ (· + z) '' (g n).trace q := by
    rw [hra]
    refine sdiff_subset_sdiff_right (Subset.trans ?_ (subset_iUnion _ n))
    rw [N25_1Fin.Rg.geometry_trace hr n]
    exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 hn)))
  have h3 := h2 hsub f R hfR (fun y hy => by rw [hsp.trace le_rfl]; exact hbank y hy) hmap y hy
  refine h3.congr' ?_
  filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw
  have hout : f w - z ∈ (g n).outside q := fun h' => (hsub (hmap hw)).2 ⟨_, h', sub_add_cancel _ _⟩
  rw [hsp.mean h0 le_rfl _ (N22_1Fin.ne_zero_of_outside hout)]
  have h6 : e.mean (.flow k 0 0) q (f w - z) = e.extMean (.flow k 0 0) q (f w - z) := by
    unfold PlaneRay.mean; rw [ite_eq_left (hexte w hw)]
  rw [h6]

end IGBlueprint.Lib.N62_2Fin
