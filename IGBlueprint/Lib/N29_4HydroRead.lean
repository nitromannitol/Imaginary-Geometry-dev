import IGBlueprint.Lib.N29_4Hull

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The actual hydrodynamic map has a uniform first order expansion at infinity. -/
theorem actual_hydro_expansion {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, 4*R ≤ ‖z‖ → z ∈ a.exterior t ∧
      ‖a.g t z-z-(2*(a.cap t : ℂ))/z‖ ≤ 24*R*(a.cap t : ℝ)/‖z‖^2 := by
  have hK := prefix_hull ha t
  obtain ⟨r,hr⟩ := hK.2.1.subset_closedBall (0 : ℂ)
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hcap : (HPHull.hcap ⟨fillH (a.track t),hK⟩ : ℝ) = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK).symm
  refine ⟨R,hR,fun z hz hzr => ⟨?_,?_⟩⟩
  · rw [exterior_eq_fill ha]
    exact ⟨hz, ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hsub)
      (by simp; linarith)⟩
  · have e := (actual_mapOut ha t).norm_sub_sub_hcap_div_le hK (x := 0) hR
      (by simpa using hsub) hz (by simpa using hzr)
    rw [hcap] at e
    push_cast at e
    convert e using 1 <;> simp <;> ring

/-- A calibrated derivative argument can be extracted from the reflected map:
its derivative converges to one with error little-o of inverse radius. -/
theorem actual_deriv_decay {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R ≤ ‖z‖ → z ∈ a.exterior t ∧
      ‖deriv (a.g t) z-1‖ ≤ ε/‖z‖ := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  obtain ⟨r,hr⟩ := hK.2.1.subset_closedBall (0 : ℂ)
  let ρ := max r 1
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : fillH (a.track t) ⊆ closedBall (0 : ℂ) ρ :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨B,hB⟩ := ConformalImage.exists_norm_reflectMapOut_sub_le hK hg (x := 0)
    (by simpa using hsub) (ε := ε/2) (by positivity)
  let R := 2*(max ρ B+1)
  have hR : 0 < R := by have := le_max_left ρ B; dsimp [R]; linarith
  refine ⟨R,hR,fun z hz hzR => ⟨?_,?_⟩⟩
  · rw [exterior_eq_fill ha]
    exact ⟨hz, ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hsub)
      (by simp; dsimp [R] at hzR; linarith [le_max_left ρ B])⟩
  · let G := ConformalImage.reflectMapOut (a.g t)
    have hG : DifferentiableOn ℂ G {z | ρ < ‖z‖} := fun z hz =>
      (ConformalImage.differentiableAt_reflectMapOut hK hg (x := 0) (by simpa using hsub)
        (by simpa using hz)).differentiableWithinAt
    have hnorm : 0 < ‖z‖ := hR.trans_le hzR
    have hrad : 0 < ‖z‖/2 := by positivity
    have hfar : ∀ ζ : ℂ, ‖ζ-z‖ ≤ ‖z‖/2 → ‖z‖/2 ≤ ‖ζ‖ := fun ζ hζ => by
      have hh := norm_sub_norm_le z (z-ζ)
      rw [sub_sub_cancel,norm_sub_rev] at hh
      linarith
    have hD : ‖deriv (fun z => G z-z) z‖ ≤ (ε/2)/(‖z‖/2) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrad ?_ ?_
      · refine ((hG.sub differentiableOn_id).mono ?_).diffContOnCl
        rw [closure_ball z hrad.ne']
        intro ζ hζ
        rw [mem_closedBall,dist_eq_norm] at hζ
        show ρ < ‖ζ‖
        have := hfar ζ hζ
        dsimp [R] at hzR
        linarith [le_max_left ρ B]
      · intro ζ hζ
        rw [mem_sphere,dist_eq_norm] at hζ
        apply hB
        have := hfar ζ hζ.le
        dsimp [R] at hzR
        linarith [le_max_right ρ B]
    have hgz : ρ < ‖z‖ := by dsimp [R] at hzR; linarith [le_max_left ρ B]
    have he : deriv G z = deriv (a.g t) z := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [(continuous_im.tendsto z).eventually (lt_mem_nhds hz)] with w hw
      exact ConformalImage.reflectMapOut_of_pos _ hw
    have hde : deriv (fun z => G z-z) z = deriv (a.g t) z-1 := by
      rw [←he]
      exact (((hG.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hgz)).hasDerivAt).sub
        (hasDerivAt_id z)).deriv
    rw [hde] at hD
    convert hD using 1 <;> ring

end IGBlueprint.Lib.N29_4
