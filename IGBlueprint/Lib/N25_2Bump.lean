import IGBlueprint.Lib.N25_2Harm
import LQGMetric.Papers.GM.S2.SpatialIndepRad

/-!
# Node 25.2, (R5): radial bumps of a large radius

* `prof δ x = radProf 1 (x / δ)`: a radial bump of radius `δ`, with
  `∫ prof δ = δ² ∫ prof 1`, `∫ (prof δ)² = δ² ∫ (prof 1)²` and Lipschitz constant `L / δ`.
* `famT`: the translates `y ↦ χ(y) prof δ (· − y)` as test functions on a window, `χ = 1` on
  `B̄(z, ρ)` and `0` off `B(z, ρ + 1)`; continuous in `y`, so that `(ω, y) ↦ k ω (famT y)` is
  jointly measurable (`measurable_pair_famT`).
* `famT_eval`: on a distribution represented by a harmonic `g`, `k (famT y) = χ(y) g(y) ∫ prof δ`
  (mean value property).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Distributions

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric LQGMetric.GM InteractingSLE.GFF

/-! ### The profile -/

/-- the radial profile of radius `δ` -/
def prof (δ : ℝ) (x : ℂ) : ℝ := radProf 1 (δ⁻¹ • x)

theorem contDiff_prof (δ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (prof δ) :=
  (contDiff_radProf 1).comp (contDiff_id.const_smul δ⁻¹)

theorem continuous_prof (δ : ℝ) : Continuous (prof δ) := (contDiff_prof δ).continuous

theorem prof_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : δ ≤ ‖x‖) : prof δ x = 0 := by
  apply radProf_eq_zero zero_le_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), ← div_eq_inv_mul, le_div_iff₀ hδ,
    one_mul]
  exact hx

theorem prof_nonneg (δ : ℝ) (x : ℂ) : 0 ≤ prof δ x := radProf_nonneg _ _

theorem prof_rot (δ : ℝ) (a : Circle) (x : ℂ) : prof δ (a * x) = prof δ x := by
  unfold prof
  rw [show δ⁻¹ • ((a : ℂ) * x) = (a : ℂ) * (δ⁻¹ • x) from (mul_smul_comm _ _ _).symm,
    radProf_rot]

theorem hasCompactSupport_prof {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (prof δ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) δ) fun y hy => prof_eq_zero hδ (by
    rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)

theorem integrable_prof {δ : ℝ} (hδ : 0 < δ) : Integrable (prof δ) :=
  (continuous_prof δ).integrable_of_hasCompactSupport (hasCompactSupport_prof hδ)

theorem integral_prof {δ : ℝ} (hδ : 0 ≤ δ) : ∫ x, prof δ x = δ ^ 2 * ∫ x, prof 1 x := by
  unfold prof
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (radProf 1) hδ,
    Complex.finrank_real_complex, smul_eq_mul]
  simp only [inv_one, one_smul]

theorem integral_prof_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x, prof δ x ^ 2 = δ ^ 2 * ∫ x, prof 1 x ^ 2 := by
  unfold prof
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => radProf 1 x ^ 2) hδ,
    Complex.finrank_real_complex, smul_eq_mul]
  simp only [inv_one, one_smul]

theorem integral_prof_one_pos : 0 < ∫ x, prof 1 x := by
  unfold prof
  simp only [inv_one, one_smul]
  exact integral_radProf_pos one_pos

/-- the Lipschitz constant of `radProf 1` -/
theorem exists_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖ := by
  have hc : HasCompactSupport (radProf 1) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun y hy =>
      radProf_eq_zero zero_le_one (by
        rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)
  have hd : Continuous (fderiv ℝ (radProf 1)) :=
    (contDiff_radProf 1).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hd.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  refine ⟨max C 0, le_max_right _ _, fun u v => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := radProf 1)
    (fun x _ => ((contDiff_radProf 1).differentiable (by simp)) x)
    (fun x _ => (hC x).trans (le_max_left C 0)) convex_univ (mem_univ v) (mem_univ u)
  simpa [Real.norm_eq_abs] using this

theorem prof_lip {L : ℝ} (hL : ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖)
    {δ : ℝ} (hδ : 0 < δ) (u v : ℂ) : |prof δ u - prof δ v| ≤ L / δ * ‖u - v‖ := by
  unfold prof
  refine (hL _ _).trans (le_of_eq ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
  ring

/-! ### The family of translates -/

/-- the cut in the centre -/
def cutw (z : ℂ) (ρ : ℝ) (y : ℂ) : ℝ := min 1 (max 0 (ρ + 1 - ‖y - z‖))

theorem continuous_cutw (z : ℂ) (ρ : ℝ) : Continuous (cutw z ρ) :=
  continuous_const.min (continuous_const.max (continuous_const.sub
    (continuous_id.sub continuous_const).norm))

theorem cutw_eq_one {z : ℂ} {ρ : ℝ} {y : ℂ} (hy : y ∈ closedBall z ρ) : cutw z ρ y = 1 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  unfold cutw
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem cutw_ne_zero {z : ℂ} {ρ : ℝ} {y : ℂ} (hy : cutw z ρ y ≠ 0) : ‖y - z‖ < ρ + 1 := by
  by_contra h
  push Not at h
  apply hy
  unfold cutw
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- the compact set of the family -/
def famK (z : ℂ) (ρ δ : ℝ) : Compacts ℂ := ⟨closedBall z (ρ + 1 + δ), isCompact_closedBall _ _⟩

theorem fam_contDiff (z : ℂ) (ρ δ : ℝ) (y : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => cutw z ρ y * prof δ (x - y) :=
  contDiff_const.mul ((contDiff_prof δ).comp (contDiff_id.sub contDiff_const))

theorem fam_zero (z : ℂ) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℂ) :
    ∀ x ∉ (famK z ρ δ : Set ℂ), cutw z ρ y * prof δ (x - y) = 0 := by
  intro x hx
  by_cases hc : cutw z ρ y = 0
  · rw [hc, zero_mul]
  have hy := cutw_ne_zero hc
  have hx' : ρ + 1 + δ < ‖x - z‖ := by
    simpa [famK, mem_closedBall, dist_eq_norm] using hx
  have : δ ≤ ‖x - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x y z
    have h2 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
    linarith
  rw [prof_eq_zero hδ this, mul_zero]

/-- the family as test functions on a window -/
def famT {W : Window} (z : ℂ) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hK : ((famK z ρ δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ)) (y : ℂ) : Test W :=
  TestFunction.ofSupportedInCLM ℝ hK
    (testFamK (famK z ρ δ) (fun y x => cutw z ρ y * prof δ (x - y)) (fam_contDiff z ρ δ)
      (fam_zero z ρ hδ) y)

variable {W : Window} {z : ℂ} {ρ δ : ℝ} (hδ : 0 < δ)
  (hK : ((famK z ρ δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ))

theorem famT_apply (y x : ℂ) : (famT z ρ hδ hK y : ℂ → ℝ) x = cutw z ρ y * prof δ (x - y) :=
  rfl

theorem continuous_famT : Continuous (famT z ρ hδ hK) := by
  have hD : ∀ i : ℕ, Continuous fun p : ℂ × ℂ =>
      iteratedFDeriv ℝ i (fun x => cutw z ρ p.1 * prof δ (x - p.1)) p.2 := by
    intro i
    have e : (fun p : ℂ × ℂ => iteratedFDeriv ℝ i (fun x => cutw z ρ p.1 * prof δ (x - p.1)) p.2)
        = fun p => cutw z ρ p.1 • iteratedFDeriv ℝ i (prof δ) (p.2 - p.1) := by
      funext p
      have h1 : (fun x => cutw z ρ p.1 * prof δ (x - p.1)) =
          fun x => cutw z ρ p.1 • (fun x => prof δ (x - p.1)) x := rfl
      rw [h1, iteratedFDeriv_const_smul_apply' (f := fun x => prof δ (x - p.1))
        (((contDiff_prof δ).comp
        (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedFDeriv_comp_sub]
    rw [e]
    exact ((continuous_cutw z ρ).comp continuous_fst).smul
      (((contDiff_prof δ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_snd.sub continuous_fst))
  exact (TestFunction.ofSupportedInCLM ℝ hK).continuous.comp
    (continuous_testFamK _ _ (fam_contDiff z ρ δ) (fam_zero z ρ hδ) hD)

theorem measurable_pair_famT {Ω : Type} [MeasurableSpace Ω] {k : Ω → Fld W}
    (hk : Measurable k) : Measurable fun p : Ω × ℂ => k p.1 (famT z ρ hδ hK p.2) := by
  have := measurable_uncurry_of_continuous_of_measurable
    (u := fun (y : ℂ) (ω : Ω) => k ω (famT z ρ hδ hK y))
    (fun ω => (map_continuous (k ω)).comp (continuous_famT hδ hK))
    (fun y => (measurable_distOn_apply _).comp hk)
  exact this.comp measurable_swap

theorem tsupport_famT (y : ℂ) :
    tsupport (famT z ρ hδ hK y : ℂ → ℝ) ⊆ closedBall z (ρ + 1 + δ) :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (fam_zero z ρ hδ y x h)) isClosed_closedBall

/-- **Point values** through the family. -/
theorem famT_eval {k : Fld W} {gh : ℂ → ℝ} (hgh : Harmonic (points W) gh)
    (hrep : Represents k (points W) gh) (y : ℂ) :
    k (famT z ρ hδ hK y) = cutw z ρ y * (gh y * ∫ x, prof δ x) := by
  rw [hrep _ ((tsupport_famT hδ hK y).trans hK)]
  simp only [famT_apply]
  by_cases hc : cutw z ρ y = 0
  · simp [hc]
  have hy := cutw_ne_zero hc
  have hB : closedBall y δ ⊆ (W : Set ℂ) := by
    refine Subset.trans (fun x hx => ?_) hK
    show x ∈ closedBall z (ρ + 1 + δ)
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub x y z
    linarith
  have hmv := integral_mul_radial_of_harmonic W.isOpen hgh hB (continuous_prof δ)
    (fun x hx => prof_eq_zero hδ hx.le) (prof_rot δ)
  have e : ∫ x, gh x * (cutw z ρ y * prof δ (x - y)) =
      cutw z ρ y * ∫ x, gh (y + x) * prof δ x := by
    rw [← integral_const_mul]
    rw [← integral_add_left_eq_self (fun x => gh x * (cutw z ρ y * prof δ (x - y))) y]
    congr 1; funext x
    simp only [add_sub_cancel_left]; ring
  rw [e, hmv]

end IGBlueprint.Lib.N25_2
