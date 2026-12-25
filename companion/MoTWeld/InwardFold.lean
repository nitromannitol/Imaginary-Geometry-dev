import MoTWeld.Defs
import IGBlueprint.Lib.N76_1ReflectionRead
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1FinGood
import MoT.S03A2B
import MoT.S03F4E

/-!
# The inward averages of a continuous function

The fold is `fold w = re w + i |im w|`. If `u` is continuous on the closed upper half of an open set which is folded into itself, then `u ∘ fold` is
continuous, and the inward limits of `u` at a real point are the ordinary circle limits of `u ∘ fold`. The rule for the sum of a field and `u`
(`inward_add`) is local: only the circle in question has to lie in the open set, which may be a strip or a disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Real ComplexConjugate

namespace MoT.Weld.StripSum

open Lib.N76_1CircleRead Lib.N76_1CirclePatch Lib.N76_1Fin

def fold (w : ℂ) : ℂ := ⟨w.re, |w.im|⟩

theorem continuous_fold : Continuous fold := by
  have e : fold = fun w : ℂ => (w.re : ℂ) + ((|w.im| : ℝ) : ℂ) * Complex.I := by
    funext w; apply Complex.ext <;> simp [fold]
  rw [e]; fun_prop

theorem fold_of_nonneg {w : ℂ} (h : 0 ≤ w.im) : fold w = w := by
  apply Complex.ext <;> simp [fold, abs_of_nonneg h]

theorem fold_conj (w : ℂ) : fold (conj w) = fold w := by
  apply Complex.ext <;> simp [fold]

theorem fold_real (y : ℝ) : fold (y : ℂ) = y := fold_of_nonneg (by simp)

/-- An open set which is folded into its closed upper half. -/
structure Folded (D : Window) (u : ℂ → ℝ) : Prop where
  maps : ∀ w ∈ points D, fold w ∈ points D
  cont : ContinuousOn u (points D ∩ {w | 0 ≤ w.im})

theorem Folded.fold_cont {D : Window} {u : ℂ → ℝ} (h : Folded D u) : ContinuousOn (fun w => u (fold w)) (points D) :=
  h.cont.comp continuous_fold.continuousOn fun w hw => ⟨h.maps w hw, abs_nonneg w.im⟩

/-- The integral of an even function is twice the integral over the upper half-plane. -/
theorem half_integral {F : ℂ → ℝ} (hF : Integrable F) (he : ∀ w, F (conj w) = F w) :
    2 * ∫ w, {w : ℂ | 0 < w.im}.indicator F w = ∫ w, F w := by
  have hm : MeasurableSet {w : ℂ | 0 < w.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hm' : MeasurableSet {w : ℂ | w.im < 0} := measurableSet_lt Complex.measurable_im measurable_const
  have h1 : ∫ w, {w : ℂ | w.im < 0}.indicator F w = ∫ w, {w : ℂ | 0 < w.im}.indicator F w := by
    rw [← MoT.S03F1.integral_star]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases h : 0 < w.im <;> simp [indicator, h, he]
  have h2 : ∫ w, F w = ∫ w, ({w : ℂ | 0 < w.im}.indicator F w + {w : ℂ | w.im < 0}.indicator F w) := by
    refine integral_congr_ae ?_
    filter_upwards [MoT.S03F4.ae_im_ne] with w hw
    rcases lt_or_gt_of_ne hw with h | h
    · simp [indicator, h, h.not_gt]
    · simp [indicator, h, h.not_gt]
  rw [h2, integral_add (hF.indicator hm) (hF.indicator hm'), h1, two_mul]

/-- The lower cutoff of Section 76. -/
def cut (j : ℕ) (w : ℂ) : ℝ := Real.smoothTransition ((j : ℝ) * w.im - 1)

theorem cut_low {j : ℕ} {w : ℂ} (h : w.im ≤ 0) : cut j w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) h])

theorem continuous_cut (j : ℕ) : Continuous (cut j) :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul Complex.continuous_im).sub continuous_const)

theorem cut_lim {w : ℂ} (h : 0 < w.im) : ∀ᶠ j : ℕ in atTop, cut j w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / w.im)
  filter_upwards [eventually_ge_atTop N] with j hj
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 2 / w.im ≤ j := hN.trans (Nat.cast_le.2 hj)
  rw [div_le_iff₀ h] at h1
  linarith

/-- `j → ∞`: twice the truncated integrals converge to the full integral of the folded function. -/
theorem cut_tendsto {D : Window} {u K : ℂ → ℝ} (hu : Folded D u) (hK : Continuous K) (hc : HasCompactSupport K)
    (hs : tsupport K ⊆ points D) (he : ∀ w, K (conj w) = K w) :
    Tendsto (fun j => 2 * ∫ w, u w * (cut j w * K w)) atTop (𝓝 (∫ w, u (fold w) * K w)) := by
  let F : ℂ → ℝ := fun w => u (fold w) * K w
  have hFc : Continuous F := MoT.S03A2.continuous_mul_supp hK D.isOpen hs hu.fold_cont
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hc.mul_left
  have e : ∀ j w, u w * (cut j w * K w) = cut j w * F w := fun j w => by
    rcases le_or_gt w.im 0 with h | h
    · rw [cut_low h]; ring
    · change _ = cut j w * (u (fold w) * K w)
      rw [fold_of_nonneg h.le]; ring
  rw [← half_integral hFi fun w => by change u _ * K _ = u _ * K _; rw [fold_conj, he]]
  simp only [e]
  refine Tendsto.const_mul 2 (tendsto_integral_of_dominated_convergence (fun w => ‖F w‖)
    (fun j => ((continuous_cut j).mul hFc).aestronglyMeasurable) hFi.norm (fun j => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_))
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [cut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · by_cases h : 0 < w.im
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_lim h] with j hj
      simp [indicator, h, hj]
    · simp [indicator, h, cut_low (not_lt.1 h)]

/-- The width of the mollifier. -/
def wd (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem wd_pos (n : ℕ) : 0 < wd n := by unfold wd; positivity

/-- The inward term is the pairing with a genuine test. -/
theorem term_test {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (n j : ℕ) : ∃ φ : Test quantumStrip,
    (∀ w, φ w = cut j w * circleKernel (wd n) ((y : ℂ), ε) w) ∧ ∀ g : Fld quantumStrip, inwardTerm g y ε n j = 2 * g φ := by
  obtain ⟨h1, h2, h3⟩ := Lib.N76_1InwardRead.inward_test_good n j (p := (y, ε)) hε
  have hsub : {w : ℂ | 0 < w.im ∧ w.im < π} ⊆ points quantumStrip := by
    have ho : IsOpen {w : ℂ | 0 < w.im ∧ w.im < π} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
    exact interior_maximal (Subset.refl _) ho
  let φ : Test quantumStrip := ⟨_, h1, h2, h3.trans hsub⟩
  refine ⟨φ, fun w => rfl, fun g => ?_⟩
  have e : (asTest quantumStrip fun w => Real.smoothTransition ((j : ℝ) * w.im - 1) * circleTest (U := ⊤) (y : ℂ) ε n w) = φ := by
    ext w
    rw [show asTest quantumStrip (fun w => Real.smoothTransition ((j : ℝ) * w.im - 1) * circleTest (U := ⊤) (y : ℂ) ε n w) w =
      Real.smoothTransition ((j : ℝ) * w.im - 1) * circleTest (U := ⊤) (y : ℂ) ε n w from
        Classical.epsilon_spec (show ∃ f : Test quantumStrip, ∀ w, f w = _ from
          ⟨φ, fun w => by rw [circleTest_apply hε.1 (subset_univ _)]; rfl⟩) w, circleTest_apply hε.1 (subset_univ _)]
    rfl
  unfold inwardTerm
  rw [ite_eq_left hε, e]

/-- **The inward limits after an addition**, local form: `g'` reads like `g + u` near the circle. -/
theorem inward_add {g g' : Fld quantumStrip} {D : Window} {u : ℂ → ℝ} (hu : Folded D u) {y ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hD : Metric.closedBall (y : ℂ) ε ⊆ points D)
    (hg : ∀ φ : Test quantumStrip, tsupport φ ⊆ points D → g' φ = g φ + ∫ w, u w * φ w) (H : InwardConverges g y ε) :
    InwardConverges g' y ε ∧ inwardAverage g' y ε = inwardAverage g y ε + Real.circleAverage (fun w => u (fold w)) y ε := by
  obtain ⟨H1, H2⟩ := H
  let I : ℕ → ℝ := fun n => ∫ w, u (fold w) * circleTest (U := D) (y : ℂ) ε n w
  have key : ∀ᶠ n : ℕ in atTop, Tendsto (inwardTerm g' y ε n) atTop (𝓝 (inwardInner g y ε n + I n)) := by
    filter_upwards [H1, eventually_ball hε.1 hD] with n h1 hn
    have hsup : tsupport (circleKernel (wd n) ((y : ℂ), ε)) ⊆ points D := by
      have h := circleKernel_support (wd_pos n) ((y : ℂ), ε)
      rw [abs_of_pos hε.1] at h
      exact h.trans hn
    have h2 := cut_tendsto hu (circleKernel_smooth (wd_pos n) ((y : ℂ), ε)).continuous (circleKernel_compact (wd_pos n) _) hsup
      (Lib.N76_1ReflectionRead.real_kernel_conj (wd n) y ε)
    have h3 : I n = ∫ w, u (fold w) * circleKernel (wd n) ((y : ℂ), ε) w := by
      simp only [I, circleTest_apply hε.1 hn]; rfl
    rw [h3]
    refine (h1.add h2).congr fun j => ?_
    obtain ⟨φ, hφ, ht⟩ := term_test (y := y) hε n j
    have hφs : tsupport φ ⊆ points D := by
      rw [show (φ : ℂ → ℝ) = fun w => cut j w * circleKernel (wd n) ((y : ℂ), ε) w from funext hφ]
      exact (tsupport_mul_subset_right).trans hsup
    rw [ht g, ht g', hg φ hφs]
    simp only [hφ]; ring
  have hin : ∀ᶠ n : ℕ in atTop, inwardInner g y ε n + I n = inwardInner g' y ε n := by
    filter_upwards [key] with n hn
    exact (scalarLimit_eq hn).symm
  obtain ⟨ρ, hρ, hρD⟩ := exists_larger (V := D) (z := (y : ℂ)) (r := ε) ⟨hε.1, hD⟩
  have h4 : Tendsto (inwardInner g' y ε) atTop
      (𝓝 (inwardAverage g y ε + Real.circleAverage (fun w => u (fold w)) y ε)) :=
    (H2.add (tendsto_average hu.fold_cont hε.1 hρ hρD)).congr' hin
  have h5 : inwardAverage g' y ε = _ := scalarLimit_eq h4
  refine ⟨⟨?_, by rw [h5]; exact h4⟩, h5⟩
  filter_upwards [key, hin] with n h6 h7
  rwa [← h7]

end MoT.Weld.StripSum
