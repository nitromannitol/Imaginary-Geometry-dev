import IGBlueprint.Lib.LbMeanC
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open LbHit LbMean

/-- On a finite-start gap, any smooth observable with bounded continuous
image under the gap generator satisfies the integrated expectation equation.
The existing localized martingale can be delocalized because the state is
in the compact sided gap interval and the generator is bounded there. -/
theorem integral_gap_generator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ} {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {E : Set Ω}
    (hH : LbHyp 𝓗 P κ m e x X B E) (hEa : ∀ᵐ ω ∂P, ω ∈ E)
    {f f1 f2 g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hf1 : ∀ y, HasDerivAt f (f1 y) y)
    (hf2 : ∀ y, HasDerivAt f1 (f2 y) y) (hg : Continuous g)
    (heq : ∀ y ∈ Icc 0 (2 * π), e ^ 2 / 2 * f2 y + (κ * Real.cot (y / 2) - m) * f1 y = g y)
    (T : ℝ≥0) : (∫ ω, (f (X T ω) - ∫ u in (0 : ℝ)..(T : ℝ), g (X u.toNNReal ω)) ∂P) = f x := by
  let b := 2 * π + 1
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hf.continuous.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hg.continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0 ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  have hL : LyD (e ^ 2) κ m f f1 f2 univ 0 (2 * π) (-Cg) (2 * Cf) := by
    refine ⟨isOpen_univ, subset_univ _, hf.contDiffOn, fun y _ => hf1 y, fun y _ => hf2 y, ?_, ?_⟩
    · intro y hy
      rw [heq y hy, neg_neg]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCg y hy)
    · intro y hy z hz
      linarith [le_abs_self (f y), neg_abs_le (f z), show |f y| ≤ Cf from hCf y hy,
        show |f z| ≤ Cf from hCf z hz]
  have hside : ∀ y ∈ Icc (0 : ℝ) (2 * π), (1 : ℝ) * (y - b) ≤ 0 → y ∈ Icc 0 (2 * π) := fun y hy _ => hy
  have hxs : (1 : ℝ) * (x - b) ≤ 0 := by dsimp [b]; linarith [hH.hx.2]
  let M (n : ℕ) := MH κ m e x X B E f 1 b n T T
  have hM (n : ℕ) : Martingale (MH κ m e x X B E f 1 b n T) 𝓗 P :=
    hH.martingale_MH hL hside hxs (Nat.cast_nonneg _) T
  have hmean (n : ℕ) : ∫ ω, M n ω ∂P = f x := by
    have hi := (hM n).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [setIntegral_univ] at hi
    have he : (MH κ m e x X B E f 1 b n T 0) = fun _ => f x := funext fun ω => hH.MH_zero f 1 b n T ω
    rw [he, integral_const, probReal_univ, one_smul] at hi
    exact hi.symm
  have hrep (n : ℕ) (ω : Ω) (hw : ω ∈ E) : M n ω =
      f (X (sigL X B E 1 b n T ω) ω) - ∫ u in (0 : ℝ)..(sigL X B E 1 b n T ω : ℝ≥0), g (X u.toNNReal ω) := by
    let σ := sigL X B E 1 b n T ω
    have hσle : σ ≤ T := hH.sigL_le _ _ _ _ _
    have hm : min T (sigL X B E 1 b n T ω) = sigL X B E 1 b n T ω := min_eq_right hσle
    simp only [M, MH, hm, ΛL, hw, if_true, Φ, sub_add_cancel]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [lamL, hw, if_true]
    rw [itoGen_Φ isOpen_univ hf.contDiffOn (fun y _ => hf1 y) (fun y _ => hf2 y) (by trivial), sub_add_cancel]
    rw [← heq (X u.toNNReal ω) (hH.hXI ω _)]
    ring
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖M n ω‖ ≤ Cf + Cg * (T : ℝ) := by
    filter_upwards [hEa] with ω hw
    rw [hrep n ω hw]
    let σ := sigL X B E 1 b n T ω
    have hσT : (σ : ℝ) ≤ T := NNReal.coe_le_coe.2 (hH.sigL_le _ _ _ _ _)
    have hi : ‖∫ u in (0 : ℝ)..(σ : ℝ), g (X u.toNNReal ω)‖ ≤ Cg * (σ : ℝ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (σ : ℝ)) (C := Cg) (f := fun u => g (X u.toNNReal ω))
        (fun u _ => hCg _ (hH.hXI ω _))
      simpa [abs_of_nonneg σ.2] using h
    exact (norm_sub_le _ _).trans (add_le_add (hCf _ (hH.hXI ω _))
      (hi.trans (mul_le_mul_of_nonneg_left hσT hCg0)))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop
      (𝓝 (f (X T ω) - ∫ u in (0 : ℝ)..(T : ℝ), g (X u.toNNReal ω))) := by
    filter_upwards [hEa] with ω hw
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn (hH.hBc ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (max R (Ic X T ω))
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have hσ : sigL X B E 1 b n T ω = T := by
      simp only [sigL, hw, if_true]
      rw [hittingBtwn, if_neg]
      rintro ⟨j, hj, hh⟩
      have hjB := hR j hj
      have hjX := (hH.hXI ω j).2
      have hjI : Ic X j ω ≤ Ic X T ω :=
        intervalIntegral.integral_mono_interval le_rfl j.2 (NNReal.coe_le_coe.2 hj.2)
          (ae_of_all _ fun _ => abs_nonneg _) (hH.intervalIntegrable_cot hw T T.2).abs
      rw [Real.norm_eq_abs] at hjB
      simp only [phiL, hw, if_true, mem_Ici, le_max_iff, one_mul] at hh
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      dsimp [b] at hh
      rcases hh with h | h | h <;> linarith [le_max_left R (Ic X T ω), le_max_right R (Ic X T ω)]
    change _ = M n ω
    rw [hrep n ω hw, hσ]
  have hdom := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => Cf + Cg * (T : ℝ))
    (fun n => ((hM n).integrable T).aestronglyMeasurable) (integrable_const _) hbound hlim
  change Tendsto (fun n => ∫ ω, M n ω ∂P) atTop _ at hdom
  rw [show (fun n => ∫ ω, M n ω ∂P) = fun _ => f x from funext hmean] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

end IGBlueprint.Lib.N20_0
