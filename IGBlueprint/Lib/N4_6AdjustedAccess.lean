import IGBlueprint.Lib.N4_6ReceiveCoord

/-! Adjust the Cayley pole of any regular reflected disk access. The
result remains a reflected half-plane access near every finite real value. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6AdjustedAccess

open IGBlueprint.Lib.N4_6ReceiveCoord InteractingSLE SupercriticalConformalCovariance
open QuantumZipper (H)
open QuantumZipper.CA

/-- Rotating away from a prescribed real-point pole gives a regular finite
holomorphic half-plane access in a smaller ball. -/
theorem adjusted_access {G : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ G (ball (x : ℂ) r))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    (hm : MapsTo G (ball (x : ℂ) r ∩ H) (ball 0 1))
    (hi : InjOn G (ball (x : ℂ) r ∩ H))
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (hnot : γ*(β*G x) ≠ 1) :
    ∃ δ > 0, δ ≤ r ∧
      DifferentiableOn ℂ (receiveCoord β γ G) (ball (x : ℂ) δ) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (receiveCoord β γ G z).im = 0) ∧
      MapsTo (receiveCoord β γ G) (ball (x : ℂ) δ ∩ H) H ∧
      InjOn (receiveCoord β γ G) (ball (x : ℂ) δ ∩ H) := by
  have hc := (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  have hlim := (hc.const_mul β).const_mul γ
  have hset : ({1} : Set ℂ)ᶜ ∈ 𝓝 (γ*(β*G x)) := isOpen_compl_singleton.mem_nhds hnot
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), γ*(β*G z) ≠ 1 := hlim.tendsto.eventually hset
  obtain ⟨d,hd0,hdn⟩ := Metric.eventually_nhds_iff.1 hev
  let δ := min r d / 2
  have hδ : 0 < δ := div_pos (lt_min hr hd0) (by norm_num)
  have hδr : δ ≤ r := by dsimp [δ]; linarith [min_le_left r d]
  have hδd : δ ≤ d := by dsimp [δ]; linarith [min_le_right r d]
  have hsub : ball (x : ℂ) δ ∩ H ⊆ ball (x : ℂ) r ∩ H :=
    inter_subset_inter (ball_subset_ball hδr) subset_rfl
  have hrot (z : ℂ) (hz : z ∈ ball (x : ℂ) δ ∩ H) : γ*(β*G z) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,norm_mul,hβ,hγ,one_mul,one_mul]
    exact mem_ball_zero_iff.1 (hm (hsub hz))
  have hβn : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  have hγn : γ ≠ 0 := norm_ne_zero_iff.1 (by rw [hγ]; norm_num)
  have hdreal : (cayleyInv (-γ)).im = 0 := by rw [im_cayleyInv,norm_neg,hγ]; norm_num
  refine ⟨δ,hδ,hδr,?_,?_,?_,?_⟩
  · intro z hz
    have hnon := hdn (ball_subset_ball hδd hz)
    exact (((differentiableAt_cayleyInv hnon).comp z
      (((hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hδr hz))).const_mul β).const_mul γ)).sub_const _).differentiableWithinAt
  · intro z hz hzr
    unfold receiveCoord
    rw [sub_im,hdreal,sub_zero,im_cayleyInv,norm_mul,norm_mul,hβ,hγ,hreal z (ball_subset_ball hδr hz) hzr]
    norm_num
  · intro z hz
    have h := isConformalBijection_cayleyInv.2.mapsTo (hrot z hz)
    change 0 < (cayleyInv (γ*(β*G z))).im at h
    change 0 < (cayleyInv (γ*(β*G z))-cayleyInv (-γ)).im
    rwa [sub_im,hdreal,sub_zero]
  · intro z hz w hw he
    have h := isConformalBijection_cayleyInv.2.injOn (hrot z hz) (hrot w hw)
      (sub_left_inj.1 he)
    exact hi (hsub hz) (hsub hw) (mul_left_cancel₀ hβn (mul_left_cancel₀ hγn h))

end IGBlueprint.Lib.N4_6AdjustedAccess
