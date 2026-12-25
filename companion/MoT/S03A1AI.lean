import MoT.S03A1AH

/-!
# A1a, part I: the neutral averages `h(φ_{ε,t}) - h(ρ)`

`ρ` is a fixed average at `c`, away from `t`. The covariance is explicit, and the pin is not in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {φ χ ρ : ℂ → ℝ} {P : Measure (Fld U)}

/-- `κ(t) = -log|t-c| + g(t,c)`: the covariance (without pin) with the average at `c`. -/
def kap (g : ℂ → ℂ → ℝ) (c t : ℂ) : ℝ := -Real.log ‖t - c‖ + g t c

theorem pair_neutral (H : Split U K g a) (A B R : Test U) :
    pair K (A - R : Test U) (B - R : Test U) = pair K A B - pair K A R - pair K R B + pair K R R := by
  simp only [← S03F1.form_apply H.ker, map_sub, LinearMap.sub_apply]; ring

section
variable {q : ℝ} {c : ℂ}

theorem cov_test (H : Split U K g a) (hP : IsGauss U K P id) (A B : Test U) :
    cov[fun h : Fld U => h A, fun h => h B; P] = pair K A B :=
  (S03F1.isGauss_iff_gau.1 hP).cov H.ker trivial trivial

theorem cov_neutral (H : Split U K g a) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hχ : IsMoll χ) (Hρ : IsMoll ρ)
    (hc : Metric.closedBall c (Real.exp (-q)) ⊆ points U) {s s' : ℝ} {t u : ℂ}
    (ht : Metric.closedBall t (Real.exp (-s)) ⊆ points U) (htc : Real.exp (-s) + Real.exp (-q) < ‖t - c‖)
    (hu : Metric.closedBall u (Real.exp (-s')) ⊆ points U) (huc : Real.exp (-s') + Real.exp (-q) < ‖u - c‖) :
    cov[fun h : Fld U => h (mt U φ s t - mt U ρ q c), fun h => h (mt U χ s' u - mt U ρ q c); P] =
      dl φ s t (atScale χ u s') + g t u - kap g c t - kap g c u + (q + logEnergy ρ + g c c) := by
  rw [cov_test H hP, pair_neutral H, H.pair_mt Hφ Hχ ht hu, H.pair_mt Hφ Hρ ht hc, H.pair_mt Hρ Hχ hc hu,
    H.pair_mt Hρ Hρ hc hc, dl_far Hφ Hρ htc, dl_self Hρ, dl_far Hρ Hχ (by rw [norm_sub_rev, add_comm]; exact huc),
    H.symm (center_mem hc) (center_mem hu), norm_sub_rev c u]
  unfold kap; ring

/-- The covariance with the average at `c` itself. -/
theorem cov_pin (H : Split U K g a) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hρ : IsMoll ρ)
    (hc : Metric.closedBall c (Real.exp (-q)) ⊆ points U) {s : ℝ} {t : ℂ}
    (ht : Metric.closedBall t (Real.exp (-s)) ⊆ points U) (htc : Real.exp (-s) + Real.exp (-q) < ‖t - c‖) :
    cov[fun h : Fld U => h (mt U ρ q c), fun h => h (mt U φ s t - mt U ρ q c); P] =
      kap g c t - (q + logEnergy ρ + g c c) - al U a φ s t + al U a ρ q c := by
  have e : pair K (mt U ρ q c) (mt U φ s t - mt U ρ q c : Test U) =
      pair K (mt U ρ q c) (mt U φ s t) - pair K (mt U ρ q c) (mt U ρ q c) := by
    simp only [← S03F1.form_apply H.ker, map_sub]
  rw [cov_test H hP, e, H.pair_mt Hρ Hφ hc ht, H.pair_mt Hρ Hρ hc hc, dl_self Hρ,
    dl_far Hρ Hφ (by rw [norm_sub_rev, add_comm]; exact htc), H.symm (center_mem hc) (center_mem ht), norm_sub_rev c t]
  unfold kap; ring

end

/-! ## The place -/

/-- A disk with room around it, and bounds there. `ρ` sits at `c = z₀ + 5r/2` with radius `r/4 = e^{-q}`. -/
structure Loc (U : Window) (K g : ℂ → ℂ → ℝ) (a : ℂ → ℝ) (z₀ : ℂ) (r q B : ℝ) : Prop where
  split : Split U K g a
  r_pos : 0 < r
  ball : Metric.closedBall z₀ (3 * r) ⊆ points U
  hq : Real.exp (-q) = r / 4
  hg : ∀ z ∈ Metric.closedBall z₀ (3 * r), ∀ w ∈ Metric.closedBall z₀ (3 * r), |g z w| ≤ B
  ha : ∀ z ∈ Metric.closedBall z₀ (3 * r), |a z| ≤ B
  hl : ∀ t ∈ Metric.closedBall z₀ r, |Real.log ‖t - (z₀ + (5 / 2 * r : ℝ))‖| ≤ B

/-- The centre of `ρ`. -/
def ctr (z₀ : ℂ) (r : ℝ) : ℂ := z₀ + (5 / 2 * r : ℝ)

theorem norm_ctr {z₀ : ℂ} {r : ℝ} (hr : 0 < r) : ‖ctr z₀ r - z₀‖ = 5 / 2 * r := by
  unfold ctr
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem exists_loc (H : Split U K g a) {z₀ : ℂ} (hz : z₀ ∈ points U) : ∃ r q B, Loc U K g a z₀ r q B := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hz)
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hB : Metric.closedBall z₀ (3 * r) ⊆ points U := by rw [hr, mul_div_cancel₀ _ three_ne_zero]; exact hb
  have hK := isCompact_closedBall z₀ (3 * r)
  obtain ⟨B₁, h₁⟩ := (hK.prod hK).exists_bound_of_continuousOn (H.gc.mono (prod_mono hB hB))
  obtain ⟨B₂, h₂⟩ := hK.exists_bound_of_continuousOn (H.ac.mono hB)
  have hlc : ContinuousOn (fun t : ℂ => Real.log ‖t - ctr z₀ r‖) (Metric.closedBall z₀ r) := by
    refine ContinuousOn.log (by fun_prop) fun t ht => ?_
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    rw [mem_closedBall_iff_norm, norm_ctr hr0] at ht
    linarith
  obtain ⟨B₃, h₃⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hlc
  refine ⟨r, -Real.log (r / 4), max B₁ (max B₂ B₃), H, hr0, hB, ?_, fun z hz w hw => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [neg_neg, Real.exp_log (by positivity)]
  · exact (h₁ (z, w) ⟨hz, hw⟩).trans (le_max_left _ _)
  · exact (h₂ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

variable {z₀ : ℂ} {r q B : ℝ}

theorem Loc.ctr_ball (H : Loc U K g a z₀ r q B) : Metric.closedBall (ctr z₀ r) (Real.exp (-q)) ⊆ Metric.closedBall z₀ (3 * r) := by
  refine Metric.closedBall_subset_closedBall' ?_
  rw [H.hq, dist_eq_norm, norm_ctr H.r_pos]; linarith [H.r_pos]

theorem Loc.test_ball (H : Loc U K g a z₀ r q B) {s : ℝ} (hs : Real.exp (-s) ≤ r / 2) {t : ℂ} (ht : t ∈ Metric.closedBall z₀ r) :
    Metric.closedBall t (Real.exp (-s)) ⊆ Metric.closedBall z₀ (3 * r) := by
  refine Metric.closedBall_subset_closedBall' ?_
  have := Metric.mem_closedBall.1 ht
  linarith [H.r_pos]

theorem Loc.away (H : Loc U K g a z₀ r q B) {s : ℝ} (hs : Real.exp (-s) ≤ r / 2) {t : ℂ} (ht : t ∈ Metric.closedBall z₀ r) :
    Real.exp (-s) + Real.exp (-q) < ‖t - ctr z₀ r‖ := by
  have h1 := norm_add_le (ctr z₀ r - t) (t - z₀)
  rw [sub_add_sub_cancel, norm_ctr H.r_pos, norm_sub_rev] at h1
  have := mem_closedBall_iff_norm.1 ht
  rw [H.hq]; linarith [H.r_pos]

theorem Loc.B_nonneg (H : Loc U K g a z₀ r q B) : 0 ≤ B :=
  (abs_nonneg _).trans (H.ha z₀ (Metric.mem_closedBall_self (by linarith [H.r_pos])))

theorem Loc.kap_le (H : Loc U K g a z₀ r q B) {t : ℂ} (ht : t ∈ Metric.closedBall z₀ r) : |kap g (ctr z₀ r) t| ≤ 2 * B := by
  have h1 := H.hl t ht
  have h2 := H.hg t (Metric.closedBall_subset_closedBall (by linarith [H.r_pos]) ht) (ctr z₀ r)
    (H.ctr_ball (Metric.mem_closedBall_self (Real.exp_pos _).le))
  have h3 : |kap g (ctr z₀ r) t| ≤ |-Real.log ‖t - ctr z₀ r‖| + |g t (ctr z₀ r)| := abs_add_le _ _
  rw [abs_neg] at h3
  have h4 : |Real.log ‖t - ctr z₀ r‖| ≤ B := h1
  linarith

end MoT.S03A1A
