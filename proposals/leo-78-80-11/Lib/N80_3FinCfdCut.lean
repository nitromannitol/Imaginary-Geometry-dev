import IGBlueprint.Lib.N80_3FinCfdHrm
import IGBlueprint.Lib.N79_2Density
import IGBlueprint.Lib.N79_2DiskCorr

/-!
# Two means in a window of the disk: comparison of the laws in the ring, with ONE constant for all windows

`exists_cut`: a harmonic function of the ring with zero values on the circle agrees, nearer to the circle, with a function cut off inside
the ring, with a bound which depends only on the radii and on its size. `mean_compare`: Cameron-Martin for two such means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open IGBlueprint LQGMetric IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N4_1

/-- A smooth function of the radius, 0 up to `a` and 1 from `b` on. -/
def step (a b : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem step_smooth (a b : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (step a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem step_abs (a b : ℝ) (z : ℂ) : |step a b z| ≤ 1 := by
  rw [step, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem step_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : ‖z‖ ≤ a) : step a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith))

theorem step_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖) : step a b z = 1 := by
  have h : 0 < b ^ 2 - a ^ 2 := by nlinarith
  exact Real.smoothTransition.one_of_one_le ((one_le_div h).2 (by nlinarith))

/-- **The cut**, with a uniform bound. -/
theorem exists_cut {s r : ℝ} (h0s : 0 < s) (hsr : s < r) (hr1 : r < 1) : ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℝ, 0 < N → ∀ W : Window,
    ring s ⊆ points W → ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (ring s) → Zero g → (∀ z ∈ ring s, |g z| ≤ N) →
      ∃ G : ℂ → ℝ, DiskCut W G ∧ (∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ L * N * rho z ∧ ‖fderiv ℝ G z‖ ≤ L * N) ∧ ∀ z ∈ ring r, G z = g z := by
  set t := (2 * s + r) / 3 with ht
  set u := (s + 2 * r) / 3 with hu
  have hst : s < t := by rw [ht]; linarith
  have htu : t < u := by rw [ht, hu]; linarith
  have hur : u < r := by rw [hu]; linarith
  have h0u : 0 < u := by linarith
  obtain ⟨L, hL0, hL⟩ := ring_linear h0s hst (htu.trans (hur.trans hr1))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((step_smooth u r).continuous_fderiv (by simp)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  refine ⟨L * (1 + B), by positivity, fun N hN W hW g hg h0 hb => ?_⟩
  have hbd := hL N hN g hg h0 hb
  set G : ℂ → ℝ := fun z => step u r z * g z with hG
  have hzero : ∀ z : ℂ, ‖z‖ < u → G =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    rw [hG]; simp only; rw [step_zero h0u hur (le_of_lt hy), zero_mul]
  have hgs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ring s) := contDiffOn_of_harmonic (isOpen_ring s) hg
  have hGs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G (ball 0 1) := fun z hz => by
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖z‖ u with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z h)
    · exact (step_smooth u r).contDiffAt.mul
        (hgs.contDiffAt ((isOpen_ring s).mem_nhds ⟨by linarith, mem_ball_zero_iff.1 hz⟩))
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ L * (1 + B) * N * rho z ∧ ‖fderiv ℝ G z‖ ≤ L * (1 + B) * N := by
    intro z hz
    have hz1 := mem_ball_zero_iff.1 hz
    have hρ := rho_pos_of_mem hz
    have hc : 0 ≤ L * (1 + B) * N := by positivity
    rcases le_or_gt ‖z‖ t with h | h
    · have h1 := hzero z (h.trans_lt htu)
      rw [h1.fderiv_eq, h1.eq_of_nhds]
      simp only [abs_zero, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact ⟨by positivity, hc⟩
    · obtain ⟨h1, h2⟩ := hbd z ⟨h, hz1⟩
      have h3 : 1 - ‖z‖ ≤ rho z := by unfold rho; nlinarith [norm_nonneg z]
      have hLN : 0 ≤ L * N := by positivity
      have h4 : L * N ≤ L * (1 + B) * N := by nlinarith [mul_nonneg hLN hB0]
      refine ⟨?_, ?_⟩
      · rw [hG]; simp only
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (step_abs u r z)).trans (h1.trans ?_)
        exact mul_le_mul h4 h3 (by linarith) hc
      · have hd2 : DifferentiableAt ℝ g z :=
          (hgs.contDiffAt ((isOpen_ring s).mem_nhds ⟨by linarith, hz1⟩)).differentiableAt (by simp)
        have e : fderiv ℝ G z = step u r z • fderiv ℝ g z + g z • fderiv ℝ (step u r) z :=
          fderiv_mul ((step_smooth u r).differentiable (by simp) z) hd2
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h5 := (mul_le_of_le_one_left (norm_nonneg _) (step_abs u r z)).trans h2
        have h6 : |g z| ≤ L * N := h1.trans (mul_le_of_le_one_right hLN (by linarith [norm_nonneg z]))
        have h7 := mul_le_mul h6 (hB z (mem_closedBall_zero_iff.2 hz1.le)) (norm_nonneg _) hLN
        nlinarith
  refine ⟨G, ⟨hGs, ⟨_, by positivity, hbound⟩, {z | u ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ?_, ?_, ?_⟩, hbound, fun z hz => ?_⟩
  · refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  · exact fun z hz => hW ⟨by linarith [hz.1.1], mem_ball_zero_iff.1 hz.2⟩
  · intro z hz hne
    refine ⟨?_, (mem_ball_zero_iff.1 hz).le⟩
    by_contra h
    exact hne (by rw [hG]; simp only; rw [step_zero h0u hur (not_le.1 h).le, zero_mul])
  · rw [hG]; simp only
    rw [step_one h0u hur hz.1.le, one_mul]

/-- The window of the ring. -/
def ringW (r : ℝ) : Window := win (ring r)

theorem points_ringW (r : ℝ) : points (ringW r) = ring r := (isOpen_ring r).interior_eq

/-- The field of the window `W` with zero boundary values, read in the ring `r`, plus the mean `m`. -/
def seen (W : Window) (r : ℝ) (m : ℂ → ℝ) : Measure (Fld (ringW r)) :=
  (gffLaw W fun _ => 0).map fun T => restrictField (ringW r) T + regular (ringW r) m

/-- **Two means**: the laws bound each other, with a constant which depends only on the radii and on the size of the difference. -/
theorem mean_compare {s r : ℝ} (h0s : 0 < s) (hsr : s < r) (hr1 : r < 1) (N : ℝ) (hN : 0 < N) : ∃ c : ℝ, 0 < c ∧ ∀ W : Window,
    points W ⊆ ball 0 1 → ring s ⊆ points W → ∀ m m' : ℂ → ℝ, ContinuousOn m (points W) → ContinuousOn m' (points W) →
      InnerProductSpace.HarmonicOnNhd (fun z => m' z - m z) (ring s) → Zero (fun z => m' z - m z) →
      (∀ z ∈ ring s, |m' z - m z| ≤ N) → ∀ S : Set (Fld (ringW r)), MeasurableSet S →
        (seen W r m').real S ≤ c * √((seen W r m).real S) ∧ (seen W r m).real S ≤ c * √((seen W r m').real S) := by
  obtain ⟨L, hL0, hL⟩ := exists_cut h0s hsr hr1
  obtain ⟨C, hC⟩ := exists_bound_shift_disk
  refine ⟨Real.exp (C * (L * N) ^ 2), Real.exp_pos _, fun W hWD hW m m' hm hm' hh h0 hb S hS => ?_⟩
  obtain ⟨G, hG, hGb, hGe⟩ := hL N hN W hW _ hh h0 hb
  have hrW : ring r ⊆ points W := (ring_mono hsr.le).trans hW
  have hle : ringW r ≤ W := fun z hz => hrW (by rwa [← points_ringW r])
  have hne : (points W).Nonempty := ⟨(((r + 1) / 2 : ℝ) : ℂ), hrW ⟨by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith, by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩⟩
  have hadm : ZBAdmissible W := zbAdmissible_of_subset_disk hWD
  have := isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  have hbnd := hC W hWD hne (Fld W) (gffLaw W fun _ => 0) id (isZeroBoundaryGFF_gffLaw_zero hadm) G hG (L * N)
    (mul_nonneg hL0 hN.le) hGb
  rw [Measure.map_id] at hbnd
  have hrm : Measurable (restrictField (U := W) (ringW r)) := measurable_restrictField hle
  have hΦ : ∀ k : ℂ → ℝ, Measurable fun T : Fld W => restrictField (ringW r) T + regular (ringW r) k := fun k =>
    (measurable_add_fld _).comp hrm
  have hsub : points (ringW r) ⊆ points W := by rw [points_ringW]; exact hrW
  have hGl : LocallyIntegrableOn G (points W) := (hG.smooth.continuousOn.mono hWD).locallyIntegrableOn W.isOpen.measurableSet
  have hdl : LocallyIntegrableOn (fun z => m' z - m z) (points (ringW r)) :=
    ((hm'.sub hm).mono hsub).locallyIntegrableOn (ringW r).isOpen.measurableSet
  have key : (fun T : Fld W => restrictField (ringW r) T + regular (ringW r) m') =
      (fun T : Fld W => restrictField (ringW r) T + regular (ringW r) m) ∘ fun T => T + regular W G := by
    funext T
    simp only [Function.comp]
    rw [restrictField_add hle, restrictField_regular hle hGl, regular_congr (hGl.mono_set hsub) hdl
      (fun z hz => hGe z (by rwa [points_ringW] at hz)), add_assoc, regular_add_sub (hm'.mono hsub) (hm.mono hsub)]
  have e1 : (seen W r m).real S = (gffLaw W fun _ => 0).real ((fun T => restrictField (ringW r) T + regular (ringW r) m) ⁻¹' S) := by
    rw [seen, measureReal_def, Measure.map_apply (hΦ m) hS, measureReal_def]
  have e2 : (seen W r m').real S = ((gffLaw W fun _ => 0).map (· + regular W G)).real
      ((fun T => restrictField (ringW r) T + regular (ringW r) m) ⁻¹' S) := by
    rw [seen, key, ← Measure.map_map (hΦ m) (measurable_add_fld _), measureReal_def, Measure.map_apply (hΦ m) hS, measureReal_def]
  rw [e1, e2]
  exact hbnd _ (hΦ m hS)

end IGBlueprint.Lib.N80_3Fin.Cfd
