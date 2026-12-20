import IGBlueprint.Lib.Hydro
import InteractingSLE.Foundations.Loewner.ConformalImageSmallHull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N59_2
open IGBlueprint InteractingSLE

/-- Derivative decay for an arbitrary compact hull, including finite
histories with boundary intervals. -/
theorem hull_deriv_decay {K : Set ℂ} {g : ℂ→ℂ} (hK : IsHPHull K) (hg : IsMapOut K g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ H, R ≤ ‖z‖ → z ∈ H \ K ∧
      ‖deriv g z-1‖ ≤ ε/‖z‖ := by
  obtain ⟨r,hr⟩ := hK.2.1.subset_closedBall (0 : ℂ)
  let ρ := max r 1
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : K ⊆ closedBall (0 : ℂ) ρ :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨B,hB⟩ := ConformalImage.exists_norm_reflectMapOut_sub_le hK hg (x := 0)
    (by simpa using hsub) (ε := ε/2) (by positivity)
  let R := 2*(max ρ B+1)
  have hR : 0 < R := by have := le_max_left ρ B; dsimp [R]; linarith
  refine ⟨R,hR,fun z hz hzR => ⟨?_,?_⟩⟩
  · exact ⟨hz, ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hsub)
      (by simp; dsimp [R] at hzR; linarith [le_max_left ρ B])⟩
  · let G := ConformalImage.reflectMapOut g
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
    have he : deriv G z = deriv g z := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [(continuous_im.tendsto z).eventually (lt_mem_nhds hz)] with w hw
      exact ConformalImage.reflectMapOut_of_pos _ hw
    have hde : deriv (fun z => G z-z) z = deriv g z-1 := by
      rw [←he]
      exact (((hG.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hgz)).hasDerivAt).sub
        (hasDerivAt_id z)).deriv
    rw [hde] at hD
    convert hD using 1 <;> ring

end IGBlueprint.Lib.N59_2
