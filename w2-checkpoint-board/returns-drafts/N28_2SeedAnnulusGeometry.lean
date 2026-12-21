import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3

/-- The original exterior Koebe estimate makes a shrinking
reciprocal circle read a fixed physical seed annulus. The whole
remaining normalized annulus stays inside the local chart ball. -/
theorem seed_annulus_geometry {e : PlaneRay} {s δ : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (hδ : 0<δ)
    (hSmall : 5*Real.exp s<δ/2) :
    let r := Real.exp s/δ
    0<r ∧ r<1 ∧
    (∀ z∈closedBall (0:ℂ) 1 \ ball 0 r,‖value (e.inv s (pt z))‖<2*δ) ∧
    (∀ z∈sphere (0:ℂ) r,δ/2<‖value (e.inv s (pt z))‖) := by
  intro r
  have hr : 0<r := div_pos (Real.exp_pos _) hδ
  have hr1 : r<1 := (div_lt_one hδ).2 (by linarith [Real.exp_pos s])
  have hEst := (KoebeAreaBound.exterior_estimates he (zero_mem_trace e s)).2
  refine ⟨hr,hr1,?_,?_⟩
  · intro z hz
    have hzN : r≤‖z‖ := le_of_not_gt (fun hh=>hz.2 (mem_ball_zero_iff.2 hh))
    have hz0 : z≠0 := norm_pos_iff.1 (hr.trans_le hzN)
    have hzD : z∈closure D := by rw [closure_ball 0 one_ne_zero];exact hz.1
    have h := hEst z hzD hz0
    have hNorm : ‖(Real.exp s:ℂ)/z‖≤δ := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos s).le,
        div_le_iff₀ (norm_pos_iff.2 hz0)]
      have h := (div_le_iff₀ hδ).1 hzN
      simpa [mul_comm] using h
    have ht := norm_add_le (value (e.inv s (pt z))-(Real.exp s:ℂ)/z) ((Real.exp s:ℂ)/z)
    rw [sub_add_cancel] at ht
    linarith
  · intro z hz
    have hzN : ‖z‖=r := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z≠0 := norm_pos_iff.1 (hzN.symm ▸ hr)
    have hzD : z∈closure D := by
      rw [closure_ball 0 one_ne_zero]
      exact mem_closedBall_zero_iff.2 (by rw [hzN];exact hr1.le)
    have h := hEst z hzD hz0
    have hNorm : ‖(Real.exp s:ℂ)/z‖=δ := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos s).le,hzN]
      dsimp [r]
      field_simp [Real.exp_ne_zero,hδ.ne']
    have hrev := norm_sub_norm_le ((Real.exp s:ℂ)/z) (value (e.inv s (pt z)))
    rw [norm_sub_rev] at hrev
    linarith

/-- A reciprocal coordinate of a fixed-distance physical point
is uniformly small when its capacity clock is sufficiently early. -/
theorem small_reciprocal_for_fixed_distance {e : PlaneRay} {t c : ℝ}
    (he : reciprocalDisk (e.trace t) t (e.inv t)) (hc : 0<c)
    (ht : 5*Real.exp t≤c/2) {q : ℂ} (hq : q∈(puncDisc:Set ℂ))
    (hDist : c≤‖chart (e.inv t) q‖) : ‖q‖≤2*Real.exp t/c := by
  have h := (KoebeAreaBound.exterior_estimates he (zero_mem_trace e t)).2 q (subset_closure hq.1) hq.2
  have hChart : value (e.inv t (pt q))=chart (e.inv t) q := rfl
  rw [hChart] at h
  have hNorm := norm_add_le (chart (e.inv t) q-(Real.exp t:ℂ)/q) ((Real.exp t:ℂ)/q)
  rw [sub_add_cancel] at hNorm
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hNorm
  have hLe : c/2≤Real.exp t/‖q‖ := by linarith
  have hMul := (le_div_iff₀ (norm_pos_iff.2 hq.2)).1 hLe
  apply (le_div_iff₀ hc).2
  linarith

end IGBlueprint.Lib.N28_2
