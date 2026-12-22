import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4PocketRay
import IGBlueprint.Lib.N5_3ShoreGeometry

/-!
# Node 27.4, part 43: single-slit hull inclusion `fillH (a.track s₁) ⊆ a.path.finiteTrace`
and far-point pocket witness (`hfar_in`) via `N29_3R.local_ext`

Closes the remaining two elementary geometric inputs of `N27_4PocketRay.pocket_ray_halfDisk_collar`:
* `fillH_track_and_tail_iff`: if every connected component of `H \ a.path.finiteTrace` is
  unbounded (as for any simple interior chord whose complement is `p_L.dom ∪ p_R.dom`), then
  `InteractingSLE.fillH (a.track s₁) ⊆ a.path.finiteTrace` AND for every `z ∈ H \ fillH (a.track s₁)`,
  `z ∈ a.path.finiteTrace ↔ z ∈ a.η '' Ioi s₁`!
* `exists_far_point_in_pocket_image`: for any pocket `p` (`p.ofChord a.path`) whose complement
  contains a far real half-disk `Metric.ball (x_far : ℂ) r_far ∩ H ⊆ points p.dom` off
  `A = fillH (a.track s₁)`, `N29_3R.local_ext` produces `y_far := (N29_3R.bv g_A x_far).re`
  with `σ * y_far < σ * w₀` and `∀ᶠ ε in 𝓝[>] 0, (y_far : ℂ) + ε * I ∈ g_A '' points p.dom`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. `fillH (a.track s₁) ⊆ a.path.finiteTrace` and tail equivalence -/

theorem fillH_track_and_tail_iff {a : Stage} {s₁ : ℝ≥0}
    (ha_gen : a.generated) (haW : Continuous a.W) (ha0 : a.W 0 = 0) (haL : a.life = ⊤)
    (ha_fin : a.path.finish = pole)
    (hcomps_unb : ∀ z ∈ QuantumZipper.H \ a.path.finiteTrace,
      ∃ C : Set ℂ, z ∈ C ∧ C ⊆ QuantumZipper.H \ a.path.finiteTrace ∧
        IsPreconnected C ∧ ¬ Bornology.IsBounded C) :
    InteractingSLE.fillH (a.track s₁) ⊆ a.path.finiteTrace ∧
      ∀ z ∈ QuantumZipper.H \ InteractingSLE.fillH (a.track s₁),
        z ∈ a.path.finiteTrace ↔ z ∈ a.η '' Ioi s₁ := by
  have ha_pos : 0 < a.life := haL ▸ ENNReal.zero_lt_top
  -- First show `a.track s₁ ∩ H ⊆ a.path.finiteTrace` and `a.path.finiteTrace = a.η '' univ ∩ H` (for `t > 0`).
  have htrack_sub : a.track s₁ ∩ QuantumZipper.H ⊆ a.path.finiteTrace := by
    rintro z ⟨⟨t, _, rfl⟩, hzH⟩
    refine ⟨StrongMarkov.cl a t, StrongMarkov.cl_mem a t, ?_⟩
    exact run_cl_eq_pt_eta_alive ha_gen haW ha0 ha_pos (haL ▸ ENNReal.coe_lt_top)
  have hfill_sub : InteractingSLE.fillH (a.track s₁) ⊆ a.path.finiteTrace := by
    intro z hzA
    have hzH : z ∈ QuantumZipper.H := by
      have hsub := (N29_3.isHPHull (N4_3Start.eta_continuous ha_gen) ha_gen.1.1 s₁).1
      exact hsub hzA
    by_contra hnot
    obtain ⟨C, hzC, hC_sub, hC_conn, hC_unb⟩ := hcomps_unb z ⟨hzH, hnot⟩
    have hC_off : C ⊆ QuantumZipper.H \ a.track s₁ := fun w hw =>
      ⟨(hC_sub hw).1, fun htr => (hC_sub hw).2 (htrack_sub ⟨htr, (hC_sub hw).1⟩)⟩
    have hC_unbPart : C ⊆ QuantumZipper.H \ InteractingSLE.fillH (a.track s₁) := by
      have hdom : QuantumZipper.H \ InteractingSLE.fillH (a.track s₁) =
          InteractingSLE.unboundedPart (QuantumZipper.H \ a.track s₁) := by
        -- `fillH K = H \ unboundedPart (H \ K)` by definition of `InteractingSLE.fillH`!
        have hcl : closure (a.track s₁) = a.track s₁ :=
          (show IsCompact (a.track s₁) from
            isCompact_Icc.image (N4_3Start.eta_continuous ha_gen)).isClosed.closure_eq
        ext w
        simp only [InteractingSLE.fillH, InteractingSLE.unboundedPart, mem_diff, mem_setOf_eq,
          Set.mem_sep_iff, hcl]
        tauto
      rw [hdom]
      exact subset_unboundedPart_of_preconnected hC_off hC_conn hC_unb
    exact (hC_unbPart hzC).2 hzA
  refine ⟨hfill_sub, fun z ⟨hzH, hzA⟩ => ?_⟩
  constructor
  · rintro ⟨u, huI, hurun⟩
    have hu_lt1 : u < 1 := lt_of_le_of_ne huI.2 fun h1 =>
      OnePoint.coe_ne_infty z (hurun.symm.trans (h1 ▸ ha_fin))
    obtain ⟨t, -, -, ht_eq⟩ :=
      N4_6LandingDensity.exists_alive_time_of_run ha_gen haW ha0 ha_pos ⟨huI.1, hu_lt1⟩
    have hzeq : a.η t = z := OnePoint.coe_injective (ht_eq.symm.trans hurun)
    have ht_gt : s₁ < t := by
      by_contra hle; push_neg at hle
      exact hzA (IGBlueprint.Lib.N27_4.inter_subset_fillH ⟨hzH, ⟨t, ⟨zero_le, hle⟩, hzeq⟩⟩)
    exact ⟨t, ht_gt, hzeq⟩
  · rintro ⟨t, _, rfl⟩
    refine ⟨StrongMarkov.cl a t, StrongMarkov.cl_mem a t, ?_⟩
    exact run_cl_eq_pt_eta_alive ha_gen haW ha0 ha_pos (haL ▸ ENNReal.coe_lt_top)

/-! ### 2. Far-point pocket witness (`hfar_in`) via `N29_3R.local_ext` -/

/-- If `U_opp` contains a far half-disk `Metric.ball (x_far : ℂ) r_far ∩ H` disjoint from
`A = fillH (a.track s₁)` with `σ * x_far < σ * w₀ - MA - 1` (where `MA` is the uniform
hydrodynamic displacement bound of `g_A = mapOut A`), then `y_far := (N29_3R.bv g_A x_far).re`
satisfies `σ * y_far < σ * w₀` AND `∀ᶠ ε in 𝓝[>] 0, (y_far : ℂ) + ε * I ∈ g_A '' U_opp`! -/
theorem exists_far_point_in_pocket_image {A U_opp : Set ℂ} {w₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hA : InteractingSLE.IsHPHull A)
    (hU_far : ∀ R : ℝ, ∃ (x_far r_far : ℝ), σ * x_far < -R ∧ 0 < r_far ∧
      Metric.ball (x_far : ℂ) r_far ∩ QuantumZipper.H ⊆ U_opp) :
    ∃ y_far : ℝ, σ * y_far < σ * w₀ ∧
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (y_far : ℂ) + (ε : ℂ) * Complex.I ∈
        ConformalImage.mapOut A '' U_opp := by
  let gA := ConformalImage.mapOut A
  have hgA := ConformalImage.isMapOut_mapOut hA
  obtain ⟨MA, hMA⟩ := N29_3R.abs_bv_sub_le hA hgA
  obtain ⟨R_A, hRA⟩ := hA.2.1.subset_closedBall (0 : ℂ)
  let R := max (max R_A 0 + 2) (MA - σ * w₀ + 2)
  obtain ⟨x_far, r_far, hxfar, hrfar, hball_U⟩ := hU_far R
  have hxfar_norm : R_A + 2 < |x_far| := by
    have hR1 : max R_A 0 + 2 ≤ R := le_max_left _ _
    have hRA_le : R_A ≤ max R_A 0 := le_max_left _ _
    have h0_le : 0 ≤ max R_A 0 := le_max_right _ _
    rcases hσ with rfl | rfl
    · have h1 : x_far < -(max R_A 0 + 2) := by linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : max R_A 0 + 2 < x_far := by linarith
      rw [abs_of_pos (by linarith)]; linarith
  let ρ := min r_far 1
  have hρ : 0 < ρ := lt_min hrfar zero_lt_one
  have hdisj : Disjoint (Metric.ball (x_far : ℂ) ρ) A := by
    refine Set.disjoint_left.2 fun z hz hzA => ?_
    have hz_norm : ‖z‖ ≤ R_A := by simpa [Metric.mem_closedBall, dist_zero_right] using hRA hzA
    have hzx : ‖z - (x_far : ℂ)‖ < 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hz).trans_le (min_le_right _ _)
    have htri : |x_far| - ‖z‖ ≤ ‖z - (x_far : ℂ)‖ := by
      rw [norm_sub_rev, ← Real.norm_eq_abs, ← Complex.norm_real]
      exact norm_sub_norm_le _ _
    linarith
  -- Apply Schwarz reflection `exists_reflection_full` of `gA` on `ball (x_far : ℂ) (ρ / 2)`!
  obtain ⟨G, hGd, hGg, -, hGx, -, hinj, hup, hlow, hreal⟩ :=
    ConformalImageFull.IsMapOut.exists_reflection_full hA hgA hρ hdisj
  let y_far : ℝ := (N29_3R.bv gA x_far).re
  have hbv_im : (N29_3R.bv gA x_far).im = 0 := N29_3R.im_bv hA hgA hρ hdisj
  have hGx_eq : G (x_far : ℂ) = (y_far : ℂ) := by
    have h1 : N29_3R.bv gA x_far = G (x_far : ℂ) := by rw [N29_3R.bv, hGx]
    rw [← h1]; exact Complex.ext rfl hbv_im
  have hy_lt : σ * y_far < σ * w₀ := by
    have hdisp := hMA x_far ⟨ρ, hρ, hdisj⟩
    have hR2 : MA - σ * w₀ + 2 ≤ R := le_max_right _ _
    rcases hσ with rfl | rfl
    · linarith [(abs_le.1 hdisp).2]
    · linarith [(abs_le.1 hdisp).1]
  have hopen_G : IsOpen (G '' Metric.ball (x_far : ℂ) (ρ / 2)) :=
    QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hGd hinj isOpen_ball subset_rfl
  obtain ⟨r_y, hr_y, hball_y⟩ := Metric.isOpen_iff.1 hopen_G (y_far : ℂ)
    ⟨(x_far : ℂ), Metric.mem_ball_self (half_pos hρ), hGx_eq⟩
  refine ⟨y_far, hy_lt, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr_y] with ε ⟨hε0, hεr⟩
  have hw_mem : (y_far : ℂ) + (ε : ℂ) * Complex.I ∈ Metric.ball (y_far : ℂ) r_y := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    exact hεr
  obtain ⟨z, hz_ball, hGz⟩ := hball_y hw_mem
  have hzH : 0 < z.im := by
    have hwH : 0 < ((y_far : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε0]
    rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
    · exact absurd hwH (not_lt.2 (hGz ▸ hlow z hz_ball hlt).le)
    · exact absurd (hGz ▸ hreal z hz_ball h0) hwH.ne'
    · exact hgt
  have hz_U : z ∈ U_opp := hball_U ⟨Metric.ball_subset_ball ((half_lt_self hρ).le.trans (min_le_left _ _)) hz_ball, hzH⟩
  exact ⟨z, hz_U, (hGg ⟨hz_ball, hzH⟩).symm.trans hGz⟩

end IGBlueprint.Lib.N27_4
