import IGBlueprint.Lib.N20_0Density
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real ENNReal

namespace IGBlueprint.Lib.N20_0

/-- A smooth test with compact support in the gap interior and zero integral
against the explicit density is the gap generator of a smooth bounded test.
Its first derivative is zero near both endpoints, so the singular drift
causes no boundary condition or integration issue. -/
theorem exists_gap_poisson_solution {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 2 * π) (hs : ∀ x ∉ Ioo a b, g x = 0)
    (hmean : ∫ x in a..b, g x * gapDensity q ρ μ x = 0) :
    ∃ f f1 f2 : ℝ → ℝ, ContDiff ℝ 3 f ∧
      (∀ x, HasDerivAt f (f1 x) x) ∧ (∀ x, HasDerivAt f1 (f2 x) x) ∧
      (∀ x ∈ Icc 0 (2 * π), q / 2 * f2 x + ((ρ + 2) / 2 * Real.cot (x / 2) - q * μ) * f1 x = g x) ∧
      ∀ x ∉ Icc a b, f1 x = 0 := by
  classical
  let D := gapDensity q ρ μ
  let G (x : ℝ) := g x * D x
  have hGc : ContDiff ℝ 2 G := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases h : x ∈ Ioo 0 (2 * π)
    · exact hg.contDiffAt.mul ((contDiffOn_gapDensity (q := q) (ρ := ρ) (μ := μ)).of_le (by norm_num)
        |>.contDiffAt (isOpen_Ioo.mem_nhds h))
    · have h' : x ∉ Icc a b := fun hx => h ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h'] with y hy
      dsimp [G]
      rw [hs y (fun hy' => hy (Ioo_subset_Icc_self hy')), zero_mul]
  let H (x : ℝ) := ∫ y in a..x, G y
  have hH' (x : ℝ) : HasDerivAt H (G x) x :=
    integral_hasDerivAt_right (hGc.continuous.intervalIntegrable _ _) hGc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hGc.continuous.continuousAt
  have hHc : ContDiff ℝ 3 H := by
    have he : deriv H = G := funext fun x => (hH' x).deriv
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv, he]
    exact ⟨fun x => (hH' x).differentiableAt, by simp, hGc⟩
  have hHlo {x : ℝ} (hx : x ≤ a) : H x = 0 := by
    change (∫ y in a..x, G y) = 0
    calc
      _ = ∫ _ in a..x, (0 : ℝ) := by
        apply integral_congr
        intro y hy
        rw [uIcc_of_ge hx] at hy
        dsimp [G]
        rw [hs y (fun h => not_lt_of_ge hy.2 h.1), zero_mul]
      _ = 0 := integral_zero
  have hHhi {x : ℝ} (hx : b ≤ x) : H x = 0 := by
    have he : (∫ y in b..x, G y) = 0 := by
      calc
        _ = ∫ _ in b..x, (0 : ℝ) := by
          apply integral_congr
          intro y hy
          rw [uIcc_of_le hx] at hy
          dsimp [G]
          rw [hs y (fun h => not_lt_of_ge hy.1 h.2), zero_mul]
        _ = 0 := integral_zero
    have h := integral_add_adjacent_intervals (μ := volume) (hGc.continuous.intervalIntegrable a b) (hGc.continuous.intervalIntegrable b x)
    change (∫ y in a..b, G y) + (∫ y in b..x, G y) = H x at h
    rw [show (∫ y in a..b, G y) = 0 from hmean, he, add_zero] at h
    exact h.symm
  let f1 (x : ℝ) := if x ∈ Ioo 0 (2 * π) then (2 / q) * H x / D x else 0
  have hf1zero {x : ℝ} (hx : x ∉ Icc a b) : f1 x = 0 := by
    by_cases hx' : x ∈ Ioo 0 (2 * π)
    · dsimp [f1]
      rw [if_pos hx']
      have hxs : x < a ∨ b < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
      rcases hxs with hlo | hhi
      · rw [hHlo hlo.le, mul_zero, zero_div]
      · rw [hHhi hhi.le, mul_zero, zero_div]
    · exact if_neg hx'
  have hf1c : ContDiff ℝ 2 f1 := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases h : x ∈ Ioo 0 (2 * π)
    · have hD := (contDiffOn_gapDensity (q := q) (ρ := ρ) (μ := μ)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)
      apply ((contDiffAt_const.mul (hHc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt).div
        (hD.contDiffAt (isOpen_Ioo.mem_nhds h)) (gapDensity_pos q ρ μ h).ne').congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
      exact if_pos hy
    · have h' : x ∉ Icc a b := fun hx => h ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h'] with y hy
      exact hf1zero hy
  let f (x : ℝ) := ∫ y in 0..x, f1 y
  let f2 := deriv f1
  have hf' (x : ℝ) : HasDerivAt f (f1 x) x :=
    integral_hasDerivAt_right (hf1c.continuous.intervalIntegrable _ _) hf1c.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hf1c.continuous.continuousAt
  have hf2 (x : ℝ) : HasDerivAt f1 (f2 x) x :=
    (hf1c.differentiable (by norm_num) x).hasDerivAt
  have hfc : ContDiff ℝ 3 f := by
    have he : deriv f = f1 := funext fun x => (hf' x).deriv
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv, he]
    exact ⟨fun x => (hf' x).differentiableAt, by simp, hf1c⟩
  refine ⟨f, f1, f2, hfc, hf', hf2, ?_, fun x hx => hf1zero hx⟩
  intro x hx
  by_cases h : x ∈ Ioo 0 (2 * π)
  · have hD := hasDerivAt_gapDensity (ρ := ρ) (μ := μ) hq h
    have hDx := (gapDensity_pos q ρ μ h).ne'
    have hder := ((hH' x).const_mul (2 / q)).div hD hDx
    have hder' := hder.congr_of_eventuallyEq (show f1 =ᶠ[𝓝 x] (fun y => (2 / q) * H y / D y) from
      (show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 (2 * π) from isOpen_Ioo.mem_nhds h).mono fun y hy => if_pos hy)
    rw [show f2 x = _ from hder'.deriv, show f1 x = (2 / q) * H x / D x from if_pos h]
    change q / 2 * ((2 / q * G x * D x - 2 / q * H x * (D x * ((ρ + 2) / q * Real.cot (x / 2) - 2 * μ))) / D x ^ 2) +
      ((ρ + 2) / 2 * Real.cot (x / 2) - q * μ) * (2 / q * H x / D x) = g x
    dsimp [G]
    have hDx' : D x ≠ 0 := hDx
    field_simp [hq.ne', hDx']
    ring
  · have h' : x ∉ Icc a b := fun hx' => h ⟨ha.trans_le hx'.1, hx'.2.trans_lt hb⟩
    have he : f1 =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ y in 𝓝 x, y ∉ Icc a b from isClosed_Icc.isOpen_compl.mem_nhds h').mono fun y hy => hf1zero hy
    have hd : f2 x = 0 := (he.deriv_eq).trans (deriv_const _ _)
    rw [hd, hf1zero h', hs x (fun hy => h' (Ioo_subset_Icc_self hy)), mul_zero, mul_zero, add_zero]

end IGBlueprint.Lib.N20_0
