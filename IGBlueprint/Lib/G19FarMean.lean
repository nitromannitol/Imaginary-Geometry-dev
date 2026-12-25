import IGBlueprint.S30MarkedData
import IGBlueprint.SurveyKernels
import IGBlueprint.S25Germ
import IGBlueprint.Lib.G19Ae
import IGBlueprint.Lib.N27_1_EarlyHeight

/-!
G19: the mean field grows at most like a logarithm, near infinity and near the lines.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.G19

open IGBlueprint IGBlueprint.Lib.N29_7

/-- The dyadic growth bound, written with the logarithms of the point and of its distance. -/
theorem growth_log {S : Set ℂ} {f : ℂ → ℝ} (h : Lib.N29_7.Growth S f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ δ : ℝ, 0 < δ → δ ≤ infDist z Sᶜ →
      |f z| ≤ C * (1 + Real.log (2 + ‖z‖) + Real.posLog (1 / δ)) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨5 * C, by positivity, fun z hz δ hδ hle => ?_⟩
  set L : ℝ := Real.log (2 + ‖z‖) + Real.posLog (1 / δ) with hL
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hm1 : (1 : ℝ) ≤ max 1 (1 / δ) := le_max_left _ _
  have hm2 : 1 / δ ≤ max 1 (1 / δ) := le_max_right _ _
  have hm0 : (0 : ℝ) < max 1 (1 / δ) := lt_of_lt_of_le one_pos hm1
  set T : ℝ := 5 * (2 + ‖z‖) * max 1 (1 / δ) with hT
  have hT5 : 5 * (2 + ‖z‖) ≤ T := le_mul_of_one_le_right (by positivity) hm1
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog20 : (0 : ℝ) < Real.log 2 := by linarith
  set N : ℕ := ⌈Real.log T / Real.log 2⌉₊ with hN
  have hpow : T ≤ (2 : ℝ) ^ N := by
    refine (Real.log_le_log_iff hT0 (by positivity)).1 ?_
    rw [Real.log_pow]
    have h1 := Nat.le_ceil (Real.log T / Real.log 2)
    rwa [div_le_iff₀ hlog20] at h1
  have hzN : ‖z‖ ≤ (2 : ℝ) ^ N := le_trans (by linarith) hpow
  have h10 : 10 * (1 / δ) ≤ (2 : ℝ) ^ N := by
    refine le_trans ?_ hpow
    exact mul_le_mul (by linarith) hm2 (by positivity) (by positivity)
  have hfar : 4 / (2 : ℝ) ^ N < infDist z Sᶜ := by
    refine lt_of_lt_of_le ?_ hle
    rw [div_lt_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h10 hδ.le
    have h2 : δ * (10 * (1 / δ)) = 10 := by field_simp
    linarith
  have hlogT : Real.log T = Real.log 5 + L := by
    rw [hT, Real.log_mul (by positivity) hm0.ne', Real.log_mul (by norm_num) (by positivity), hL,
      Real.posLog_eq_log_max_one (by positivity)]
    ring
  have hlog5 : Real.log 5 ≤ 3 * Real.log 2 := by
    have h1 : Real.log 5 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h1
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.posLog (1 / δ) := Real.posLog_nonneg
    linarith
  have hNle : (N : ℝ) ≤ Real.log T / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hT1) hlog20.le)).le
  have hdiv : Real.log T / Real.log 2 ≤ 3 + 2 * L := by
    rw [div_le_iff₀ hlog20, hlogT]
    nlinarith
  refine (hb N z hz hzN hfar).trans ?_
  have h1 : 1 + (N : ℝ) ≤ 5 * (1 + L) := by linarith
  calc C * (1 + N) ≤ C * (5 * (1 + L)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = 5 * C * (1 + Real.log (2 + ‖z‖) + Real.posLog (1 / δ)) := by rw [hL]; ring

end IGBlueprint.Lib.G19

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The mean grows at most like a logarithm, near infinity and near the lines. -/
theorem mean_growth (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) (ho : d.ordinary)
    (M : Ω → Fld d.b.U) (hM : r.marked P M) :
    ∀ᵐ x ∂P.restrict r.positive, ∃ C : ℝ, ∀ z ∈ points (r.complement x),
      |hvalue (M x) z| ≤ C * (1 + Real.log (2 + ‖z‖) +
        Real.posLog (1 / Metric.infDist z (points (r.complement x))ᶜ)) := by
  obtain ⟨⟨Ub, mb, gb⟩, p, z0, θ⟩ := d
  obtain rfl : Ub = ⊤ := hU
  have h1 := Lib.G19.ae_growth_marked P r hr M hM
  have h2 : ∀ᵐ x ∂P.restrict r.positive, HarmonicDist (M x) (points (r.complement x)) :=
    hM.2.2.2.2.2.1
  filter_upwards [h1, h2] with x hx hH
  obtain ⟨g, hg, hrep⟩ := hH
  have hS : IsOpen (points (r.complement x)) := (r.complement x).isOpen
  obtain ⟨hharm, hrep', -⟩ := Lib.N27_1.Q025.Items.hvalue_of_rep (U := (⊤ : Window)) hS (fun _ _ => trivial) hg hrep
  set S := points (r.complement x) with hSdef
  have sub : ∀ A : Set ℂ, IsOpen A → A ⊆ S → Lib.N29_7.Growth A (hvalue (M x)) := fun A hA hAS =>
    hx A hA (hvalue (M x)) (fun w hw => hharm w (hAS hw)) fun ψ hψ => hrep' ψ (hψ.trans hAS)
  rcases Set.eq_empty_or_nonempty Sᶜ with he | hne
  · have hSu : S = univ := compl_empty_iff.1 he
    have key : ∀ q : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z - q‖ →
        |hvalue (M x) z| ≤ C * (1 + Real.log (2 + ‖z‖)) := by
      intro q
      obtain ⟨C, hC, hb⟩ := Lib.G19.growth_log
        (sub ({q}ᶜ) isOpen_compl_singleton (hSu ▸ subset_univ _))
      refine ⟨C, hC, fun z hz => ?_⟩
      have hzq : z ≠ q := by
        intro h
        rw [h, sub_self, norm_zero] at hz
        linarith
      have h3 := hb z hzq 1 one_pos (by rwa [compl_compl, infDist_singleton, dist_eq_norm])
      have h4 : Real.posLog (1 / (1 : ℝ)) = 0 := by rw [div_one]; exact Real.posLog_one
      rwa [h4, add_zero] at h3
    obtain ⟨C0, hC0, hb0⟩ := key 0
    obtain ⟨C3, hC3, hb3⟩ := key 3
    refine ⟨C0 + C3, fun z _ => ?_⟩
    have hlog : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have h0 : infDist z Sᶜ = 0 := by rw [he, infDist_empty]
    rw [h0, div_zero, Real.posLog_zero, add_zero]
    have hle : 0 ≤ 1 + Real.log (2 + ‖z‖) := by linarith
    by_cases hz : (3 / 2 : ℝ) ≤ ‖z‖
    · refine (hb0 z (by rw [sub_zero]; linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hle
    · refine (hb3 z ?_).trans (mul_le_mul_of_nonneg_right (by linarith) hle)
      have h5 := norm_sub_norm_le (3 : ℂ) z
      have h6 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [norm_sub_rev]
      linarith [not_le.1 hz]
  · obtain ⟨C, -, hb⟩ := Lib.G19.growth_log (sub S hS subset_rfl)
    refine ⟨C, fun z hz => ?_⟩
    have hpos : 0 < infDist z Sᶜ :=
      (hS.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hz)
    exact hb z hz _ hpos le_rfl

end IGBlueprint.PrintedIV
