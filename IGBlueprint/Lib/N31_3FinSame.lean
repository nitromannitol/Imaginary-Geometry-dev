import IGBlueprint.Lib.N31_3FinDet
import IGBlueprint.Lib.N30_2FinD

/-!
# Node 31.3: the difference of the integers does not depend on the window

`exists_profiles`: annulus tests of mass one about zero with errors at most `(1/2)^n`. `OneSeed` for two windows and the same
tests gives two limits of one sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {k θ : ℝ} {z : ℂ}
  {h₁ h₂ : Ω → Fld U} {γ₁ γ₂ : Ω → Ray}

theorem err_nonneg (q : LQGMetric.TestC) : 0 ≤ err q := Real.sqrt_nonneg _

/-- Annulus tests with small errors. -/
theorem exists_profile_err {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) : ∃ a : ℝ, 0 < a ∧ ∃ q : LQGMetric.TestC,
    tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a r} ∧ (∀ w, 0 ≤ q w) ∧ ∫ w, q w = 1 ∧ err q ≤ ε := by
  have hc : (0 : ℝ) < (2 * π) ^ 3 := by positivity
  obtain ⟨a, ha, -, q, h1, h2, h3, h4⟩ := N26_3Fin.exists_profile (η := ε ^ 2 / (2 * π) ^ 3) (by positivity) hr
  refine ⟨a, ha, q, h1, h2, h3, ?_⟩
  rw [err, Real.sqrt_le_left hε.le]
  rw [le_div_iff₀ hc] at h4
  linarith

theorem profile_norm_le {q : LQGMetric.TestC} {a r : ℝ} (h : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a r}) :
    ∀ w, q w ≠ 0 → ‖w‖ ≤ r := fun _ hw => (h (subset_tsupport _ hw)).2.le

/-- Small second moments give almost sure convergence. -/
theorem ae_tendsto_zero {Y : ℕ → Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P)
    (h : ∀ n, eLpNorm (Y n) 2 P ≤ ENNReal.ofReal ((1/2) ^ n)) : ∀ᵐ x ∂P, Tendsto (fun n => Y n x) atTop (𝓝 0) := by
  refine N30_2FinD.ae_zero hY (C := 1) zero_le_one fun n => ?_
  refine (N26_3Fin.sq_le_of_eLp (by positivity) (h n)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [one_mul, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

theorem period_pos (hk : flowing k) : 0 < period k := by
  rw [← N26_1Fin.flow_r k hk]
  exact N21_2.seed_r_pos (good hk)

/-- An exit window lies in a larger one, with a plateau. -/
theorem exists_outer {A V : Window} {m' : ℂ → ℝ} (hV : properData V m') (hA : exitWindow A V) :
    ∃ O : Window, exitWindow O V ∧ insideCompactly A O ∧ ∃ g, plateau (closure (points O)) V g 1 := by
  have hex : Exhausts V (exhauster V) := Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hV)
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hex hA.2.2
  exact ⟨exhauster V n, (hex.1 n).1, ⟨hA.2.2.1, hn⟩, N26_1Fin.exists_plateau (hex.1 n).1.2.2.1 (hex.1 n).1.2.2.2⟩

/-- **The difference of the integers does not depend on the window.** -/
theorem sameIndex_of (hO : OneSeed) : SameIndex := by
  intro Ω _ P U m k θ z h₁ h₂ γ₁ γ₂ H A hA
  have hV := sample_data H.mean H.one
  have hzU : z ∈ points U := H.one.1
  have hex := exhausts_around H.mean hzU
  set A₀ := exhauster (around U z) 0 with hA₀
  have hA0 : exitWindow A₀ (around U z) := (hex.1 0).1
  obtain ⟨O, hO1, hO2, g, hg⟩ := exists_outer hV hA
  obtain ⟨O', hO1', hO2', g', hg'⟩ := exists_outer hV hA0
  -- one ball in both windows
  obtain ⟨r, hr, hrA⟩ := nhds_basis_closedBall.mem_iff.1 ((A.isOpen.inter A₀.isOpen).mem_nhds ⟨hA.1, hA0.1⟩)
  have hrU : closedBall z r ⊆ points U := fun w hw => by
    have h1 : w - z ∈ closedBall (0 : ℂ) r := by
      rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    have h2 := N25_1Fin.mem_around.1 (hA.2.2.2 (subset_closure (hrA h1).1))
    rwa [sub_add_cancel] at h2
  choose a ha q hq hq0 hq1 hqe using fun n : ℕ =>
    exists_profile_err (ε := (1/2) ^ n * (1/2)) (r := r) (by positivity) hr
  choose t ht using fun n => N26_3Fin.translated U (q n) (profile_norm_le (hq n)) z hrU
  have ht' : ∀ n w, t n (w + z) = q n w := fun n w => by rw [ht, add_sub_cancel_right]
  choose u R hRm hRe hR using fun n => hO P U m k θ z h₁ h₂ γ₁ γ₂ H A O hA hO1 hO2 g hg (q n) (a n) r (ha n) (hq n)
    (hrA.trans inter_subset_left) (hq1 n) (t n) (ht' n)
  choose u' R' hRm' hRe' hR' using fun n => hO P U m k θ z h₁ h₂ γ₁ γ₂ H A₀ O' hA0 hO1' hO2' g' hg' (q n) (a n) r (ha n) (hq n)
    (hrA.trans inter_subset_right) (hq1 n) (t n) (ht' n)
  have he : ∀ n, 2 * err (q n) ≤ (1/2) ^ n := fun n => by linarith [hqe n]
  have hr0 := period_pos H.flow
  have herr : ∀ E : ℝ, Tendsto (fun n => err (q n) * E) atTop (𝓝 0) := fun E => by
    have h1 : Tendsto (fun n => err (q n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => err_nonneg _) (fun n => by linarith [he n, err_nonneg (q n)])
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
    simpa using h1.mul_const E
  have hlim : ∀ {v : ℕ → ℝ} {E : ℝ}, (∀ n, |v n - 1| ≤ err (q n) * E) → Tendsto v atTop (𝓝 1) := fun {v E} hv => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) hv (herr E)
  filter_upwards [ae_all_iff.2 hR, ae_all_iff.2 hR', sample_rg H.flow H.mean H.one, sample_rg H.flow H.mean H.two,
    ae_tendsto_zero hRm fun n => (hRe n).trans (ENNReal.ofReal_le_ofReal (he n)),
    ae_tendsto_zero hRm' fun n => (hRe' n).trans (ENNReal.ofReal_le_ofReal (he n))] with x x1 x2 x3 x4 x5 x6
  have l1 := ((hlim fun n => (x1 n).1).const_mul
    (period k * ((idxAt U A z (γ₁ x) - idxAt U A z (γ₂ x) : ℤ) : ℝ))).add x5
  have l2 := ((hlim fun n => (x2 n).1).const_mul
    (period k * ((idxAt U A₀ z (γ₁ x) - idxAt U A₀ z (γ₂ x) : ℤ) : ℝ))).add x6
  have l3 := tendsto_nhds_unique l1 (l2.congr fun n => ((x2 n).2.symm.trans (x1 n).2))
  rw [add_zero, add_zero, mul_one, mul_one] at l3
  have l4 := Int.cast_injective (mul_left_cancel₀ hr0.ne' l3)
  rw [l4, idxAt, idxAt, stop_level x3, stop_level x4]
  rfl

end IGBlueprint.Lib.N31_3Fin
