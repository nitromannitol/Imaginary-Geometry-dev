import IGBlueprint.Lib.N78_BtlDsk
import IGBlueprint.Lib.N78_BdsRef

/-!
# Node 78.1, `TailReads`: a univalent map of a half disk into a cell

`boundary_path`: at the real axis such a map, if it accumulates nowhere inside, has boundary values which run injectively along the
boundary curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)
open QuantumZipper (H)

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint N29_1 N29_2 N29_5Fin

theorem cis_near {s t : ℝ} (h : cis s = cis t) (hd : |s - t| < 2) : s = t := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := congrArg Complex.im hn
  have h2 : s = t + n * (2 * Real.pi) := by simpa using h1
  have h3 : |(n : ℝ)| < 1 := by
    rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hd
    nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
  have h4 : n = 0 := by rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
  rw [h2, h4]; simp

theorem boundary_path {D J : Set ℂ} {φ Φ : ℂ → ℂ} (hφ : DiskMap D J φ) (hD : D ⊆ Diam) {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Φ (H ∩ ball (x : ℂ) r)) (hi : InjOn Φ (H ∩ ball (x : ℂ) r)) (hm : ∀ z ∈ H ∩ ball (x : ℂ) r, pk (Φ z) ∈ D)
    (hcl : ∀ s ∈ Ioo (x - r) (x + r), ∀ w ∈ D, ¬ MapClusterPt w (𝓝[H] (s : ℂ)) (fun z => pk (Φ z))) :
    ∃ ε > 0, ε ≤ r ∧ ∃ P : ℝ → ℂ, ContinuousOn P (Ioo (x - ε) (x + ε)) ∧ InjOn P (Ioo (x - ε) (x + ε)) ∧
      ∀ s ∈ Ioo (x - ε) (x + ε), P s ∈ J ∧ Tendsto (fun z => pk (Φ z)) (𝓝[H] (s : ℂ)) (𝓝 (P s)) := by
  set F : ℂ → ℂ := unpk ∘ φ with hF
  have hφD : ∀ v ∈ ball (0 : ℂ) 1, φ v ∈ D := fun v hv => hφ.ball_eq ▸ mem_image_of_mem _ hv
  have hpF : ∀ v ∈ ball (0 : ℂ) 1, pk (F v) = φ v := fun v hv => pk_unpk (hD (hφD v hv))
  have hFi : InjOn F (ball 0 1) := fun v hv w hw he => by
    refine hφ.inj (ball_subset_closedBall hv) (ball_subset_closedBall hw) ?_
    rw [← hpF v hv, ← hpF w hw, he]
  set G : ℂ → ℂ := fun z => invFunOn φ (closedBall 0 1) (pk (Φ z)) with hG
  have hGs : ∀ z ∈ H ∩ ball (x : ℂ) r, G z ∈ ball (0 : ℂ) 1 ∧ φ (G z) = pk (Φ z) := fun z hz => by
    obtain ⟨v, hv, he⟩ : pk (Φ z) ∈ φ '' ball 0 1 := hφ.ball_eq ▸ hm z hz
    have h1 : G z = v := by
      show invFunOn φ (closedBall 0 1) (pk (Φ z)) = v
      rw [← he]; exact hφ.inj.leftInvOn_invFunOn (ball_subset_closedBall hv)
    exact h1 ▸ ⟨hv, he⟩
  have hGF : ∀ z ∈ H ∩ ball (x : ℂ) r, F (G z) = Φ z := fun z hz => pk_injective (by rw [hpF _ (hGs z hz).1, (hGs z hz).2])
  have hGd : DifferentiableOn ℂ G (H ∩ ball (x : ℂ) r) := by
    refine DifferentiableOn.congr (f := fun z => (QuantumZipper.CA.univalentOPH isOpen_ball hφ.diff hFi).symm (Φ z)) ?_ fun z hz => ?_
    · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hφ.diff hFi).comp hd
        fun z hz => ⟨G z, (hGs z hz).1, hGF z hz⟩
    · rw [← hGF z hz]
      exact (QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hφ.diff hFi (hGs z hz).1).symm
  have hGi : InjOn G (H ∩ ball (x : ℂ) r) := fun z hz w hw he => hi hz hw (by rw [← hGF z hz, ← hGF w hw, he])
  have hnear : ∀ s ∈ Ioo (x - r) (x + r), ∀ᶠ z in 𝓝[H] (s : ℂ), z ∈ H ∩ ball (x : ℂ) r := fun s hs => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (N78_Bds.mem_ball_real.2 hs))] with z h1 h2
      using ⟨h1, h2⟩
  have hlim : ∀ s ∈ Ioo (x - r) (x + r), Tendsto (fun z => ‖G z‖) (𝓝[H] (s : ℂ)) (𝓝 1) := fun s hs => by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => (hnear s hs).mono fun z hz => (mem_ball_zero_iff.1 (hGs z hz).1).trans ha⟩
    by_contra hcon
    have hK : IsCompact (φ '' closedBall 0 a) := (isCompact_closedBall _ _).image_of_continuousOn
      (hφ.cont.mono (closedBall_subset_closedBall ha.le))
    have hfr : ∃ᶠ z in 𝓝[H] (s : ℂ), pk (Φ z) ∈ φ '' closedBall 0 a := by
      refine ((not_eventually.1 hcon).and_eventually (hnear s hs)).mono fun z hz => ?_
      exact ⟨G z, mem_closedBall_zero_iff.2 (not_lt.1 hz.1), (hGs z hz.2).2⟩
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := hK.exists_mapClusterPt_of_frequently hfr
    exact hcl s hs _ (hφD v (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).trans_lt ha))) hw
  obtain ⟨ε₀, hε₀, hεr, θ, hθc, hθm, hθl⟩ := N78_Bds.turn_near hr hGd hGi (fun z hz => mem_ball_zero_iff.1 (hGs z hz).1) hlim
  have hx : x ∈ Ioo (x - ε₀) (x + ε₀) := ⟨by linarith, by linarith⟩
  have hn := (hθc.continuousAt (isOpen_Ioo.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds (θ x) one_pos)
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1 hn
  rw [Real.ball_eq_Ioo] at hb
  have hs0 : Ioo (x - min ε₀ ε₁) (x + min ε₀ ε₁) ⊆ Ioo (x - ε₀) (x + ε₀) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₀ ε₁]) (by linarith [min_le_left ε₀ ε₁])
  have hs1 : Ioo (x - min ε₀ ε₁) (x + min ε₀ ε₁) ⊆ Ioo (x - ε₁) (x + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε₀ ε₁]) (by linarith [min_le_right ε₀ ε₁])
  have hcS : ∀ t : ℝ, cis t ∈ sphere (0 : ℂ) 1 := fun t => mem_sphere_zero_iff_norm.2 (by unfold cis; exact Complex.norm_exp_ofReal_mul_I t)
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, (min_le_left _ _).trans hεr, fun s => φ (cis (θ s)), ?_, fun s hs t ht he => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · exact hφ.cont.comp ((by unfold cis; fun_prop : Continuous cis).comp_continuousOn (hθc.mono hs0))
      fun s _ => sphere_subset_closedBall (hcS _)
  · have h1 := hφ.inj (sphere_subset_closedBall (hcS _)) (sphere_subset_closedBall (hcS _)) he
    refine hθm.injOn (hs0 hs) (hs0 ht) (cis_near h1 ?_)
    have a1 : dist (θ s) (θ x) < 1 := hb (hs1 hs)
    have a2 : dist (θ t) (θ x) < 1 := hb (hs1 ht)
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (θ s) (θ t) (θ x)]
  · rw [← hφ.sphere_eq]; exact mem_image_of_mem _ (hcS _)
  · have hs' : s ∈ Ioo (x - r) (x + r) := Ioo_subset_Ioo (by linarith) (by linarith) (hs0 hs)
    have h1 : Tendsto G (𝓝[H] (s : ℂ)) (𝓝[closedBall 0 1] (cis (θ s))) :=
      tendsto_nhdsWithin_iff.2 ⟨hθl s (hs0 hs), (hnear s hs').mono fun z hz => ball_subset_closedBall (hGs z hz).1⟩
    exact ((hφ.cont _ (sphere_subset_closedBall (hcS _))).tendsto.comp h1).congr' ((hnear s hs').mono fun z hz => (hGs z hz).2)

end IGBlueprint.Lib.N78_Btl
