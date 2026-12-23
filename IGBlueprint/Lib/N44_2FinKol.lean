import IGBlueprint.Lib.N21_3Mod

/-!
# Node 44.2, step `EdgeStep`: a continuous modification

`exists_cont_mod`: a bounded process on `[0, ∞)` whose increments have a fourth moment of the order of the square of the time has a
continuous modification.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin

theorem exists_cont_mod {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℝ≥0 → Ω → ℝ} {L κ : ℝ}
    (hm : ∀ r, AEMeasurable (ξ r) P) (hb : ∀ r ω, |ξ r ω| ≤ L) (hκ : 0 ≤ κ)
    (h4 : ∀ r s : ℝ≥0, r ≤ s → ∫ ω, (ξ s ω - ξ r ω) ^ 4 ∂P ≤ κ * ((s : ℝ) - r) ^ 2) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ r, Measurable (Y r)) ∧ (∀ r, Y r =ᵐ[P] ξ r) ∧ ∀ ω, Continuous fun r => Y r ω := by
  set X : ℝ → Ω → ℝ := fun u ω => ξ u.toNNReal ω with hX
  set M : ℝ≥0 := ⟨κ, hκ⟩ with hM
  have key : ∀ s t : ℝ, s.toNNReal ≤ t.toNNReal →
      ∫⁻ x, edist (X s x) (X t x) ^ (4 : ℝ) ∂P ≤ ENNReal.ofReal (κ * ((t.toNNReal : ℝ) - s.toNNReal) ^ 2) := by
    intro s t hst
    have hpt : ∀ x, edist (X s x) (X t x) ^ (4 : ℝ) = ENNReal.ofReal ((ξ t.toNNReal x - ξ s.toNNReal x) ^ 4) := fun x => by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_sub_comm, (by norm_num : Even 4).pow_abs]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => by positivity)]
    · exact ENNReal.ofReal_le_ofReal (h4 _ _ hst)
    · refine Integrable.of_bound (((hm _).sub (hm _)).pow_const 4).aestronglyMeasurable ((2 * L) ^ 4) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
      linarith [hb t.toNNReal x, hb s.toNNReal x]
  have hfin : ∀ s t : ℝ, ENNReal.ofReal (κ * ((t.toNNReal : ℝ) - s.toNNReal) ^ 2) ≤ (M : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
    intro s t
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((t.toNNReal : ℝ) - s.toNNReal) ^ 2 ≤ (s - t) ^ 2 := by
      rw [← sq_abs, ← sq_abs (s - t), abs_sub_comm s t]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simp only [Real.coe_toNNReal']
      exact (abs_max_sub_max_le_abs t s 0)
    exact mul_le_mul_of_nonneg_left h2 hκ
  have hkol : IsAEKolmogorovProcess X P 4 2 M := by
    refine ⟨fun u => (hm u.toNNReal).mk, ⟨fun s t => measurable_pair_of_measurable (fun u => (hm u.toNNReal).measurable_mk) s t,
      fun s t => ?_, by norm_num, by norm_num⟩, fun u => (hm u.toNNReal).ae_eq_mk⟩
    rw [lintegral_congr_ae (by
      filter_upwards [(hm s.toNNReal).ae_eq_mk, (hm t.toNNReal).ae_eq_mk] with ω h1 h2
      rw [← h1, ← h2])]
    rcases le_total s.toNNReal t.toNNReal with h | h
    · exact (key s t h).trans (hfin s t)
    · simp_rw [edist_comm (ξ s.toNNReal _)]
      rw [edist_comm s t]
      exact (key t s h).trans (hfin t s)
  obtain ⟨Z, hZm, hZe, hZH⟩ := exists_modification_holder_iSup
    (C := fun n : ℕ ↦ Set.Ioo (-((n : ℝ) + 1)) (n + 1)) (p := fun _ => 4) (q := fun _ => 2)
    (M := fun _ => M) (d := 1)
    InteractingSLE.Sec2.JacobiExists.isCoverWithBoundedCoveringNumber_Ioo_real
    (fun _ => hkol) (fun _ => by finiteness) one_pos (fun _ => by norm_num)
  have hZc : ∀ x, Continuous fun u => Z u x := fun x =>
    continuous_iff_continuousAt.2 fun t => by
      have hβ : ((1 / 8 : ℝ≥0) : ℝ) < ⨆ _n : ℕ, ((2 : ℝ) - 1) / 4 := by
        rw [ciSup_const]; norm_num
      obtain ⟨U, hU, C, hC⟩ := hZH x t (1 / 8) (by norm_num) hβ
      exact (hC.continuousOn (by norm_num)).continuousAt hU
  refine ⟨fun r => Z r, fun r => hZm r, fun r => ?_, fun ω => (hZc ω).comp NNReal.continuous_coe⟩
  have h1 := hZe (r : ℝ)
  simp only [hX, Real.toNNReal_coe] at h1
  exact h1

end IGBlueprint.Lib.N44_2Fin
