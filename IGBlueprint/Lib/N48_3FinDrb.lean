import IGBlueprint.Lib.N48_3FinDrm

/-!
# Node 48.3, `DriveStep`: the barrier

`barrier`: for a conformal map `F` of the half-plane into itself which is close to the identity, a harmonic function which is large where `F`
is near a point `p`, and which has a small coefficient at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open InnerProductSpace (HarmonicOnNhd HarmonicAt)
open QuantumZipper (isOpen_H)

namespace IGBlueprint.Lib.N48_3Fin

local notation "QH" => QuantumZipper.H

theorem iH {ρ : ℝ} (h : 0 < ρ) : (ρ : ℂ) * I ∈ QH := by show 0 < ((ρ : ℂ) * I).im; simpa using h

theorem high_far {F : ℂ → ℂ} {C : ℝ} (hn : ∀ z ∈ QH, ‖F z - z‖ ≤ C) (c : ℂ) : ∀ᶠ ρ : ℝ in atTop, ρ / 2 ≤ ‖F (ρ * I) - c‖ := by
  filter_upwards [eventually_ge_atTop (2 * (C + ‖c‖)), eventually_gt_atTop 0] with ρ h1 h2
  have h3 := hn _ (iH h2)
  have h4 : ‖(ρ : ℂ) * I‖ = ρ := by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h2.le]
  have h5 : ‖(ρ : ℂ) * I‖ ≤ ‖F (ρ * I) - c‖ + ‖F (ρ * I) - ρ * I‖ + ‖c‖ := by
    calc ‖(ρ : ℂ) * I‖ = ‖(F (ρ * I) - c) - (F (ρ * I) - ρ * I) + c‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [h4] at h5
  linarith

theorem conj_far {w p : ℂ} (hw : 0 ≤ w.im) (hp : 0 ≤ p.im) : ‖w - p‖ ≤ ‖w - (starRingEnd ℂ) p‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  nlinarith [mul_nonneg hw hp]

theorem barrier {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) : ∃ δ > 0, ∀ p : ℂ, 0 ≤ p.im → p.im ≤ M → ∀ F : ℂ → ℂ, DifferentiableOn ℂ F QH →
    MapsTo F QH QH → (∀ z ∈ QH, F z ≠ p) → (∃ C, ∀ z ∈ QH, ‖F z - z‖ ≤ C) →
    ∃ β : ℂ → ℝ, HarmonicOnNhd β QH ∧ (∀ z ∈ QH, 0 ≤ β z) ∧ (∀ z ∈ QH, ‖F z - p‖ ≤ 2 * δ → 1 ≤ β z) ∧
      ∀ᶠ ρ : ℝ in atTop, ρ * β (ρ * I) ≤ ε := by
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 16 ∧ 18 * s ≤ ε ∧ 8 * M ≤ ε * Real.log (1 / s) := by
    have h1 : Tendsto (fun s : ℝ => Real.log (1 / s)) (𝓝[>] 0) atTop := by
      simp only [one_div]; exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have h2 := h1.eventually (eventually_ge_atTop (8 * M / ε))
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min (1 / 16) (ε / 18) :=
      (gt_mem_nhds (lt_min (by norm_num) (by positivity))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
    refine ⟨s, h6, (h5.le.trans (min_le_left _ _)), ?_, ?_⟩
    · have := h5.le.trans (min_le_right _ _); linarith
    · rw [div_le_iff₀ hε] at h4; linarith
  refine ⟨s ^ 2, by positivity, fun p hp0 hpM F hF hm hne ⟨C, hC⟩ => ?_⟩
  rcases le_or_gt p.im s with hp | hp
  · -- a pole just below the real line
    set a : ℂ := (p.re : ℂ) - s * I with ha
    have hai : a.im = -s := by simp [ha]
    have har : a.re = p.re := by simp [ha]
    have him : ∀ z ∈ QH, s < (F z - a).im := fun z hz => by
      have : 0 < (F z).im := hm hz
      rw [sub_im, hai]; linarith
    have hn0 : ∀ z ∈ QH, F z - a ≠ 0 := fun z hz h => by have := him z hz; rw [h, zero_im] at this; linarith
    have e : ∀ w : ℂ, (-w⁻¹).im = w.im / ‖w‖ ^ 2 := fun w => by rw [neg_im, inv_im, ← normSq_eq_norm_sq]; ring
    refine ⟨fun z => 9 * s * (-(F z - a)⁻¹).im, fun z hz => ?_, fun z hz => ?_, fun z hz h1 => ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun z => -(F z - a)⁻¹) z :=
        (((hF.analyticAt (isOpen_H.mem_nhds hz)).sub analyticAt_const).inv (hn0 z hz)).neg
      exact h1.harmonicAt_im.const_smul (c := 9 * s)
    · show 0 ≤ 9 * s * (-(F z - a)⁻¹).im
      rw [e]; have := him z hz; have := (hs0.trans this).le; positivity
    · have h2 : ‖F z - a‖ ≤ 3 * s := by
        have h3 : ‖p - a‖ ≤ 2 * s := by
          have : p - a = ((p.im + s : ℝ) : ℂ) * I := Complex.ext (by simp [ha]) (by simp [ha])
          rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        have h4 : ‖F z - a‖ ≤ ‖F z - p‖ + ‖p - a‖ := by
          have : F z - a = (F z - p) + (p - a) := by ring
          rw [this]; exact norm_add_le _ _
        nlinarith
      have h5 : 0 < ‖F z - a‖ := norm_pos_iff.2 (hn0 z hz)
      show 1 ≤ 9 * s * (-(F z - a)⁻¹).im
      rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h6 := him z hz
      nlinarith
    · filter_upwards [high_far hC a, eventually_gt_atTop 0] with ρ h1 h2
      have h5 : 0 < ‖F (ρ * I) - a‖ := by linarith
      rw [e]
      have h6 : (F (ρ * I) - a).im ≤ ‖F (ρ * I) - a‖ := (le_abs_self _).trans (abs_im_le_norm _)
      have h7 : ρ * ((F (ρ * I) - a).im / ‖F (ρ * I) - a‖ ^ 2) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h6 h2.le
        nlinarith
      nlinarith
  · -- the Green function with pole `p`
    set q := (starRingEnd ℂ) p with hq
    have hqi : q.im = -p.im := by simp [hq]
    have hL : 0 < Real.log (1 / s) := Real.log_pos (by rw [lt_div_iff₀ hs0]; linarith)
    have hp' : ∀ z ∈ QH, 0 < ‖F z - p‖ := fun z hz => norm_pos_iff.2 (sub_ne_zero.2 (hne z hz))
    have hq' : ∀ z ∈ QH, 0 < ‖F z - q‖ := fun z hz => norm_pos_iff.2 fun h => by
      have h1 : 0 < (F z).im := hm hz
      have h2 := congrArg Complex.im h
      rw [sub_im, hqi, zero_im] at h2; linarith
    have hle : ∀ z ∈ QH, ‖F z - p‖ ≤ ‖F z - q‖ := fun z hz => conj_far (le_of_lt (show 0 < (F z).im from hm hz)) hp0
    have hpq : ‖p - q‖ = 2 * p.im := by
      have : p - q = ((2 * p.im : ℝ) : ℂ) * I := Complex.ext (by simp [hq]) (by simp [hq]; ring)
      rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine ⟨fun z => 2 / Real.log (1 / s) * (Real.log ‖F z - q‖ - Real.log ‖F z - p‖), fun z hz => ?_, fun z hz => ?_, fun z hz h1 => ?_, ?_⟩
    · have hA := hF.analyticAt (isOpen_H.mem_nhds hz)
      have h1 := (hA.sub (analyticAt_const (v := q))).harmonicAt_log_norm (norm_pos_iff.1 (hq' z hz))
      have h2 := (hA.sub (analyticAt_const (v := p))).harmonicAt_log_norm (norm_pos_iff.1 (hp' z hz))
      exact (h1.sub h2).const_smul (c := 2 / Real.log (1 / s))
    · exact mul_nonneg (by positivity) (sub_nonneg.2 (Real.log_le_log (hp' z hz) (hle z hz)))
    · have h2 : 2 * p.im - 2 * s ^ 2 ≤ ‖F z - q‖ := by
        have : p - q = (F z - q) - (F z - p) := by ring
        have h3 := norm_sub_le (F z - q) (F z - p)
        rw [← this, hpq] at h3; linarith
      have h4 : 1 / (2 * s) * ‖F z - p‖ ≤ ‖F z - q‖ := by
        have h5 : 1 / (2 * s) * ‖F z - p‖ ≤ 1 / (2 * s) * (2 * s ^ 2) := by gcongr
        have h6 : 1 / (2 * s) * (2 * s ^ 2) = s := by field_simp
        nlinarith
      have h7 : Real.log (1 / (2 * s)) + Real.log ‖F z - p‖ ≤ Real.log ‖F z - q‖ := by
        rw [← Real.log_mul (by positivity) (hp' z hz).ne']
        exact Real.log_le_log (mul_pos (by positivity) (hp' z hz)) h4
      have h8 : Real.log (1 / s) ≤ 2 * Real.log (1 / (2 * s)) := by
        have : 2 * Real.log (1 / (2 * s)) = Real.log ((1 / (2 * s)) ^ 2) := by rw [Real.log_pow]; norm_num
        rw [this]
        refine Real.log_le_log (by positivity) ?_
        rw [div_pow, div_le_div_iff₀ hs0 (by positivity)]
        nlinarith
      show 1 ≤ 2 / Real.log (1 / s) * (Real.log ‖F z - q‖ - Real.log ‖F z - p‖)
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith
    · filter_upwards [high_far hC p, eventually_gt_atTop 0] with ρ h1 h2
      have h3 := hp' _ (iH h2)
      have h4 := hq' _ (iH h2)
      have h5 : Real.log ‖F (ρ * I) - q‖ - Real.log ‖F (ρ * I) - p‖ ≤ 2 * p.im / ‖F (ρ * I) - p‖ := by
        rw [← Real.log_div h4.ne' h3.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [div_sub_one h3.ne', div_le_div_iff_of_pos_right h3]
        have : F (ρ * I) - q = (F (ρ * I) - p) + (p - q) := by ring
        have h6 := norm_add_le (F (ρ * I) - p) (p - q)
        rw [← this, hpq] at h6; linarith
      have h7 : ρ * (2 * p.im / ‖F (ρ * I) - p‖) ≤ 4 * M := by
        rw [← mul_div_assoc, div_le_iff₀ h3]
        nlinarith
      have h8 : ρ * (Real.log ‖F (ρ * I) - q‖ - Real.log ‖F (ρ * I) - p‖) ≤ 4 * M := (mul_le_mul_of_nonneg_left h5 h2.le).trans h7
      have h9 : ρ * (2 / Real.log (1 / s) * (Real.log ‖F (ρ * I) - q‖ - Real.log ‖F (ρ * I) - p‖)) =
          2 * (ρ * (Real.log ‖F (ρ * I) - q‖ - Real.log ‖F (ρ * I) - p‖)) / Real.log (1 / s) := by ring
      rw [h9, div_le_iff₀ hL]
      linarith

end IGBlueprint.Lib.N48_3Fin
