import IGBlueprint.Lib.N11_1FinLoc

/-! # Node 11.1: the maximum principle in a band -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function InnerProductSpace
open QuantumZipper (H isOpen_H)

namespace IGBlueprint.Lib.N11_1FinMax

/-- A harmonic function on a bounded open set with nonpositive upper limits at the boundary. -/
theorem harm_max {O : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O) {w : ℂ → ℝ}
    (hw : HarmonicOnNhd w O)
    (hbd : ∀ p ∈ frontier O, ∀ η : ℝ, 0 < η → ∀ᶠ z in 𝓝[O] p, w z ≤ η) : ∀ z ∈ O, w z ≤ 0 := by
  intro z₀ hz₀
  by_contra hcon
  push Not at hcon
  set s := w z₀ with hs
  obtain ⟨K, hK0, hK⟩ := hOb.exists_pos_norm_le
  set ε := s / (4 * K ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ z ∈ O, ε * ‖z‖ ^ 2 ≤ s / 4 := fun z hz => by
    have h1 : ‖z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK z hz) 2
    calc ε * ‖z‖ ^ 2 ≤ ε * K ^ 2 := mul_le_mul_of_nonneg_left h1 hε0.le
      _ = s / 4 := by rw [hε]; field_simp
  set A := {z ∈ O | s / 2 ≤ w z} with hA
  have hcl : closure A ⊆ A := fun p hp => by
    have hpO : p ∈ closure O := closure_mono (fun z hz => hz.1) hp
    by_cases hpo : p ∈ O
    · refine ⟨hpo, ?_⟩
      have hc : ContinuousAt w p := (hw p hpo).1.continuousAt
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hp _ (hc.eventually (gt_mem_nhds hlt))
      exact absurd hz2.2 (not_le.2 hz1)
    · exfalso
      have hpf : p ∈ frontier O := ⟨hpO, by rwa [hO.interior_eq]⟩
      have h1 := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hbd p hpf (s / 4) (by positivity))
      obtain ⟨U, hU, hUs⟩ := h1
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hp U hU
      have h2 : w z ≤ s / 4 := hUs ⟨hz1, hz2.1⟩
      linarith [hz2.2]
  have hAc : IsCompact A := Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset hcl)
    (hOb.subset fun z hz => hz.1)
  have hz₀A : z₀ ∈ A := ⟨hz₀, by rw [← hs]; linarith⟩
  have hcont : ContinuousOn (fun z => w z + ε * ‖z‖ ^ 2) A :=
    ((hw.continuousOn.mono fun z hz => hz.1)).add (by fun_prop)
  obtain ⟨z₁, hz₁, hmax⟩ := hAc.exists_isMaxOn ⟨z₀, hz₀A⟩ hcont
  have hge : s ≤ w z₁ + ε * ‖z₁‖ ^ 2 := by
    have h1 : w z₀ + ε * ‖z₀‖ ^ 2 ≤ w z₁ + ε * ‖z₁‖ ^ 2 := hmax hz₀A
    have : 0 ≤ ε * ‖z₀‖ ^ 2 := by positivity
    linarith
  have hall : ∀ z ∈ O, w z + ε * ‖z‖ ^ 2 ≤ w z₁ + ε * ‖z₁‖ ^ 2 := fun z hz => by
    by_cases hzA : z ∈ A
    · exact hmax hzA
    · have h1 : w z < s / 2 := by
        by_contra h
        push Not at h
        exact hzA ⟨hz, h⟩
      have := hsmall z hz
      linarith
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₁.1)
  -- the harmonic comparison function
  set G : ℂ → ℝ := fun z => w z + ε * (((2 * (starRingEnd ℂ) z₁) * z).re - ‖z₁‖ ^ 2) with hG
  have hGh : HarmonicOnNhd G O := fun z hz => by
    have h1 : HarmonicAt (fun z : ℂ => ((2 * (starRingEnd ℂ) z₁) * z).re) z :=
      AnalyticAt.harmonicAt_re (by fun_prop)
    have h2 := (hw z hz).add ((h1.sub (harmonicAt_const (‖z₁‖ ^ 2))).const_smul (c := ε))
    exact h2
  have havg := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := G) (c := z₁) (R := r)
    (fun z hz => hGh z (hrO (by rwa [abs_of_pos hr] at hz)))
  have hG1 : G z₁ = w z₁ + ε * ‖z₁‖ ^ 2 := by
    simp only [hG]
    have h1 : ((2 * (starRingEnd ℂ) z₁) * z₁).re = 2 * ‖z₁‖ ^ 2 := by
      rw [mul_assoc, mul_comm ((starRingEnd ℂ) z₁), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [h1]
    ring
  have hcirc : ∀ z ∈ Metric.sphere z₁ |r|, G z ≤ w z₁ + ε * ‖z₁‖ ^ 2 - ε * r ^ 2 := fun z hz => by
    rw [abs_of_pos hr, Metric.mem_sphere, dist_eq_norm] at hz
    have hzO : z ∈ O := hrO (by rw [Metric.mem_closedBall, dist_eq_norm, hz])
    have h1 := hall z hzO
    have h2 : ((2 * (starRingEnd ℂ) z₁) * z).re - ‖z₁‖ ^ 2 = ‖z‖ ^ 2 - r ^ 2 := by
      have h3 : ‖z - z₁‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * (starRingEnd ℂ) z₁).re + ‖z₁‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq]
        ring
      rw [hz] at h3
      have h4 : ((2 * (starRingEnd ℂ) z₁) * z).re = 2 * (z * (starRingEnd ℂ) z₁).re := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
          Complex.im_ofNat]
        ring
      rw [h4]
      linarith
    simp only [hG, h2]
    rw [mul_sub]
    linarith
  have hint : CircleIntegrable G z₁ r := by
    refine ContinuousOn.circleIntegrable hr.le (hGh.continuousOn.mono fun z hz => hrO ?_)
    exact Metric.sphere_subset_closedBall hz
  have h1 := Real.circleAverage_mono hint (circleIntegrable_const _ z₁ r) hcirc
  rw [havg, Real.circleAverage_const, hG1] at h1
  have : 0 < ε * r ^ 2 := by positivity
  linarith

/-! ### The majorant -/

def majF (l : ℝ) (z : ℂ) : ℂ := Complex.sin (Real.pi / 4 - Complex.I / 2 * (Complex.log z - l))

theorem majF_re (l : ℝ) (z : ℂ) : (majF l z).re =
    Real.sin (Real.pi / 4 + z.arg / 2) * Real.cosh ((Real.log ‖z‖ - l) / 2) := by
  have h1 : (Real.pi / 4 - Complex.I / 2 * (Complex.log z - l) : ℂ) =
      ((Real.pi / 4 + z.arg / 2 : ℝ) : ℂ) + ((-((Real.log ‖z‖ - l) / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.log_im]
      ring
    · simp [Complex.log_re, Complex.log_im]
      ring
  rw [majF, h1, Complex.sin_add_mul_I, Complex.add_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_mul, Real.cosh_neg, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

theorem majF_harm (l : ℝ) : HarmonicOnNhd (fun z => (majF l z).re) H := fun z hz => by
  refine AnalyticAt.harmonicAt_re ?_
  have h1 : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (show 0 < z.im from hz).ne')
  have h2 : AnalyticAt ℂ Complex.log z := analyticAt_clog h1
  unfold majF
  fun_prop

theorem sin_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    Real.sqrt 2 / 2 ≤ Real.sin (Real.pi / 4 + t / 2) ∧ Real.sin (Real.pi / 4 + t / 2) ≤ 1 := by
  refine ⟨?_, Real.sin_le_one _⟩
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs, ← Real.cos_pi_div_four]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_le]
  constructor <;> linarith

theorem arg_mem {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ z.arg ∧ z.arg ≤ Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩

/-- **The maximum principle in a band.** -/
theorem band_max {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) {l R B : ℝ} (hB : 0 ≤ B)
    {u W : ℂ → ℝ} (hu : HarmonicOnNhd u O) (hband : ∀ z ∈ O, |Real.log ‖z‖ - l| < R)
    (hb : ∀ z ∈ O, u z ≤ B) (hW : HarmonicOnNhd W O) (hW0 : ∀ z ∈ O, 0 ≤ W z)
    (hbd : ∀ p ∈ frontier O, |Real.log ‖p‖ - l| < R → ∀ η : ℝ, 0 < η →
      ∀ᶠ z in 𝓝[O] p, u z ≤ W z + η) :
    ∀ z ∈ O, u z ≤ W z +
      Real.sqrt 2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2) := by
  set c := Real.sqrt 2 * B / Real.cosh (R / 2) with hc
  have hc0 : 0 ≤ c := by have := Real.cosh_pos (R / 2); positivity
  have hne : ∀ z ∈ O, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hOH hz
    rw [h] at this
    exact lt_irrefl _ this
  have hlow : ∀ z ∈ O, Real.exp (l - R) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (l + R) := fun z hz => by
    have h1 := abs_lt.1 (hband z hz)
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 (hne z hz)
    rw [← Real.exp_log h2]
    exact ⟨Real.exp_le_exp.2 (by linarith [h1.1]), Real.exp_le_exp.2 (by linarith [h1.2])⟩
  have hOb : Bornology.IsBounded O := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (l + R))).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hlow z hz).2
  have hclow : ∀ p ∈ closure O, Real.exp (l - R) ≤ ‖p‖ := fun p hp =>
    closure_minimal (fun z hz => (hlow z hz).1) (isClosed_le continuous_const continuous_norm) hp
  have hcim : ∀ p ∈ closure O, 0 ≤ p.im := fun p hp =>
    closure_minimal (t := {p : ℂ | 0 ≤ p.im}) (fun z hz => le_of_lt (show 0 < z.im from hOH hz))
      (isClosed_le continuous_const Complex.continuous_im) hp
  have hclog : ∀ p ∈ closure O, ContinuousAt (fun z : ℂ => Real.log ‖z‖) p := fun p hp =>
    (Real.continuousAt_log ((Real.exp_pos _).trans_le (hclow p hp)).ne').comp
      continuous_norm.continuousAt
  have hcband : ∀ p ∈ closure O, |Real.log ‖p‖ - l| ≤ R := fun p hp => by
    by_contra hcon
    push Not at hcon
    have h1 : ContinuousAt (fun z : ℂ => |Real.log ‖z‖ - l|) p :=
      ((hclog p hp).sub continuousAt_const).abs
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hp _ (h1.eventually (lt_mem_nhds hcon))
    exact absurd (hband z hz2) (not_lt.2 (le_of_lt hz1))
  have hharm : HarmonicOnNhd (fun z => u z - W z - c * (majF l z).re) O := fun z hz =>
    ((hu z hz).sub (hW z hz)).sub ((majF_harm l z (hOH hz)).const_smul (c := c))
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmaj0 : ∀ z ∈ O, 0 ≤ (majF l z).re := fun z hz => by
    rw [majF_re]
    have h1 := sin_bounds (arg_mem (hcim z (subset_closure hz))).1 (Complex.arg_le_pi z)
    exact mul_nonneg ((by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2).trans h1.1) (Real.cosh_pos _).le
  have key := harm_max hO hOb hharm fun p hp η hη => ?_
  · intro z hz
    have h1 := key z hz
    have h2 := sin_bounds (arg_mem (hcim z (subset_closure hz))).1 (Complex.arg_le_pi z)
    rw [majF_re] at h1
    have h3 : c * (Real.sin (Real.pi / 4 + z.arg / 2) * Real.cosh ((Real.log ‖z‖ - l) / 2)) ≤
        c * Real.cosh ((Real.log ‖z‖ - l) / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      exact mul_le_of_le_one_left (Real.cosh_pos _).le h2.2
    have h4 : c * Real.cosh ((Real.log ‖z‖ - l) / 2) =
        Real.sqrt 2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2) := by
      rw [hc]
      ring
    linarith
  · have hpc : p ∈ closure O := hp.1
    rcases lt_or_ge |Real.log ‖p‖ - l| R with h | h
    · filter_upwards [hbd p hp h η hη, self_mem_nhdsWithin] with z hz hzO
      have := mul_nonneg hc0 (hmaj0 z hzO)
      linarith
    · have hR : |Real.log ‖p‖ - l| = R := le_antisymm (hcband p hpc) h
      -- near the ends the majorant is at least `B`
      have h1 : ContinuousAt (fun z : ℂ => c * (Real.sqrt 2 / 2 *
          Real.cosh ((Real.log ‖z‖ - l) / 2))) p :=
        continuousAt_const.mul (continuousAt_const.mul
          (Real.continuous_cosh.continuousAt.comp (((hclog p hpc).sub continuousAt_const).div_const 2)))
      have h2 : c * (Real.sqrt 2 / 2 * Real.cosh ((Real.log ‖p‖ - l) / 2)) = B := by
        have h3 : Real.cosh ((Real.log ‖p‖ - l) / 2) = Real.cosh (R / 2) := by
          rw [← Real.cosh_abs, abs_div, hR, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h3, hc]
        have := (Real.cosh_pos (R / 2)).ne'
        field_simp
        nlinarith [hsq]
      have h4 : ∀ᶠ z in 𝓝[O] p, B - η < c * (Real.sqrt 2 / 2 *
          Real.cosh ((Real.log ‖z‖ - l) / 2)) :=
        nhdsWithin_le_nhds (h1.eventually (lt_mem_nhds (by beta_reduce; rw [h2]; linarith)))
      filter_upwards [h4, self_mem_nhdsWithin] with z hz hzO
      have h5 := sin_bounds (arg_mem (hcim z (subset_closure hzO))).1 (Complex.arg_le_pi z)
      have h6 : c * (Real.sqrt 2 / 2 * Real.cosh ((Real.log ‖z‖ - l) / 2)) ≤ c * (majF l z).re := by
        rw [majF_re]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5.1 (Real.cosh_pos _).le) hc0
      linarith [hb z hzO, hW0 z hzO]

end IGBlueprint.Lib.N11_1FinMax
