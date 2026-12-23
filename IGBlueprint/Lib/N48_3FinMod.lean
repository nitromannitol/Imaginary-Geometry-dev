import IGBlueprint.Lib.N48_3FinMom
import IGBlueprint.Lib.N21_3Mod

/-!
# Node 48.3, `StageStep`: conditional means without an a priori bound

The two statements `Kn.fourth` and `exists_cont_mod` of node 44.2 with the free fourth moment `fourth_free`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_2Fin

section
variable {Ω : Type} {𝓜 𝓜' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {f m v m' v' : Ω → ℝ}

/-- **The fourth moment of the difference of two conditional means.** -/
theorem kn_fourth [IsProbabilityMeasure P] (hf : AEStronglyMeasurable f P) (h : Kn P 𝓜 E f m v) (h' : Kn P 𝓜' E f m' v') (hle : 𝓜 ≤ mΩ)
    (hle' : 𝓜' ≤ mΩ) (hE : MeasurableSet[𝓜] E) (hsub : ∀ D, MeasurableSet[𝓜] D → D ⊆ E → MeasurableSet[𝓜'] D) {K c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ ω ∈ E, |v ω| ≤ K) (hv : ∀ ω ∈ E, 0 ≤ v ω - v' ω ∧ v ω - v' ω ≤ c) :
    ∫⁻ ω in E, ENNReal.ofReal ((m' ω - m ω) ^ 4) ∂P ≤ ENNReal.ofReal (8 * c ^ 2 * P.real E) := by
  classical
  have hEm := hle _ hE
  obtain ⟨m1, v1⟩ := h.meas hE
  obtain ⟨m2, v2⟩ := h'.meas (hsub _ hE subset_rfl)
  set D : Ω → ℝ := fun ω => E.indicator m' ω - E.indicator m ω with hD
  set Q : Ω → ℝ := fun ω => E.indicator v ω - E.indicator v' ω with hQ
  have hDE : ∀ ω ∈ E, D ω = m' ω - m ω := fun ω hω => by simp only [hD, indicator_of_mem hω]
  have hQE : ∀ ω ∈ E, Q ω = v ω - v' ω := fun ω hω => by simp only [hQ, indicator_of_mem hω]
  have hDm : AEStronglyMeasurable D P := (m2.mono hle').sub (m1.mono hle)
  have hQm : AEStronglyMeasurable Q P := (v1.mono hle).sub (v2.mono hle')
  have key := fourth_free (μ := P.restrict E) hc hDm.restrict hQm.restrict
    ((ae_restrict_iff' hEm).2 (ae_of_all _ fun ω hω => by rw [hQE ω hω]; exact hv ω hω)) (fun l => ?_)
  · rw [measureReal_restrict_apply_univ] at key
    refine (le_of_eq (setLIntegral_congr_fun hEm fun ω hω => ?_)).trans key
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [hDE ω hω]
  · -- both sides are `∫_E g cis(l f)`
    set F : ℝ × ℝ → ℂ := fun q => Complex.exp (-(Complex.I * (q.1 : ℂ) * l) + ((q.2 / 2 : ℝ) : ℂ) * l ^ 2) with hF
    have hFc : Continuous F := by fun_prop
    set g : Ω → ℂ := E.indicator fun ω => F (E.indicator m ω, E.indicator v ω) with hg
    have hg1 : AEStronglyMeasurable[𝓜] g P :=
      N21_3.aestronglyMeasurable_indicator_sub (N21_3.aestronglyMeasurable_comp_pair m1 v1 hFc) hE
    have hg2 : AEStronglyMeasurable[𝓜'] g P := known_on hE hsub hg1
    have hgb : ∀ ω, ‖g ω‖ ≤ Real.exp (K * l ^ 2 / 2) := fun ω => by
      by_cases hω : ω ∈ E
      · simp only [hg, indicator_of_mem hω, hF, Complex.norm_exp]
        refine Real.exp_le_exp.2 ?_
        simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, sub_zero, mul_zero, neg_zero, zero_add, Complex.mul_im]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have h1 := (abs_le.1 (hb ω hω)).2
        nlinarith [sq_nonneg l, mul_le_mul_of_nonneg_right h1 (sq_nonneg l)]
      · simp only [hg, indicator_of_notMem hω, norm_zero]; exact (Real.exp_pos _).le
    have hY := cis_int hf l
    have hpull : ∀ {𝓡 : MeasurableSpace Ω} (_ : 𝓡 ≤ mΩ), AEStronglyMeasurable[𝓡] g P →
        ∫ ω, g ω * cis (l * f ω) ∂P = ∫ ω, g ω * condExp 𝓡 P (fun ω => cis (l * f ω)) ω ∂P := fun {𝓡} hN hgN => by
      have h1 : Integrable (fun ω => g ω * cis (l * f ω)) P := hY.bdd_mul (hgN.mono hN) (Eventually.of_forall hgb)
      have h2 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgN h1 hY
      rw [← integral_condExp hN (f := fun ω => g ω * cis (l * f ω))]
      exact integral_congr_ae h2
    have hon : ∀ {G : Ω → ℂ}, ∫ ω, g ω * G ω ∂P = ∫ ω in E, F (m ω, v ω) * G ω ∂P := fun {G} => by
      rw [← integral_indicator hEm]
      congr 1; funext ω
      by_cases hω : ω ∈ E
      · simp only [hg, indicator_of_mem hω]
      · simp only [hg, indicator_of_notMem hω, zero_mul]
    have e1 := (hpull hle hg1).symm.trans (hpull hle' hg2)
    have e2 : ∫ ω in E, F (m ω, v ω) * condExp 𝓜 P (fun ω => cis (l * f ω)) ω ∂P =
        ∫ ω in E, F (m ω, v ω) * charGaussian (l * m ω) (l ^ 2 * v ω) ∂P :=
      setIntegral_congr_ae hEm ((h l).mono fun ω h1 h2 => by rw [h1 h2])
    have e3 : ∫ ω in E, F (m ω, v ω) * condExp 𝓜' P (fun ω => cis (l * f ω)) ω ∂P =
        ∫ ω in E, F (m ω, v ω) * charGaussian (l * m' ω) (l ^ 2 * v' ω) ∂P :=
      setIntegral_congr_ae hEm ((h' l).mono fun ω h1 h2 => by rw [h1 h2])
    rw [hon, hon, e2, e3] at e1
    rw [show (((P.restrict E).real univ : ℝ) : ℂ) = ∫ ω in E, (1 : ℂ) ∂P by simp]
    rw [setIntegral_congr_fun hEm (g := fun ω => F (m ω, v ω) * charGaussian (l * m' ω) (l ^ 2 * v' ω)) fun ω hω => ?_, ← e1]
    · refine setIntegral_congr_fun hEm fun ω _ => ?_
      simp only [hF, charGaussian]
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1; push_cast; ring
    · simp only [hF, charGaussian]
      rw [hDE ω hω, hQE ω hω, ← Complex.exp_add]
      congr 1; push_cast; ring

end

/-- **A continuous modification** from the fourth moments of the increments. -/
theorem cont_mod {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℝ≥0 → Ω → ℝ} {κ : ℝ}
    (hm : ∀ r, AEMeasurable (ξ r) P) (hκ : 0 ≤ κ)
    (h4 : ∀ r s : ℝ≥0, r ≤ s → ∫⁻ ω, ENNReal.ofReal ((ξ s ω - ξ r ω) ^ 4) ∂P ≤ ENNReal.ofReal (κ * ((s : ℝ) - r) ^ 2)) :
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
    exact h4 _ _ hst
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

end IGBlueprint.Lib.N48_3Fin
