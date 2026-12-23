import IGBlueprint.Lib.N53_3FinNoi
import IGBlueprint.Lib.N48_4FinInv
import IGBlueprint.Lib.N48_4FinWpf
import IGBlueprint.Lib.N31_7FinAsm
import IGBlueprint.Lib.N25_5FinMoment
import IGBlueprint.Lib.N40_4FinSvw

/-!
# Node 53.3: the conditional mean is locally in a negative Sobolev space

`res_sob`: a field with a Green conditional kernel and mean zero is almost surely in `NegSobolev (1/8)`. `mean_sob`: so is the mean at a visit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_2FinC1 (ctr nf nf_apply green_le planeCov_nonneg trig_cov sob_of reg_const)
open InteractingSLE.Sobolev (negSobolevSq negSobolevSq_add_le)

theorem green_smul_sq {W : Window} (hW : LQGMetric.ZBAdmissible W) (t : ℝ) (φ : PlaneTest) :
    greenCov (points W) (t • φ : PlaneTest) (t • φ : PlaneTest) = t ^ 2 * greenCov (points W) φ φ := by
  have h1 := N25_1Fin.norm_rv_sq (W := W) hW (t • φ)
  have h2 := N25_1Fin.norm_rv_sq (W := W) hW φ
  rw [N25_1Fin.rv_smul hW, norm_smul, mul_pow, h2, Real.norm_eq_abs, sq_abs] at h1
  exact h1.symm

theorem res_sob {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y : Ω → PlaneField} (hY : AEMeasurable Y P)
    {A : Ω → Window} (hc : GreenGiven P G Y (fun _ => 0) (points ∘ A)) (hA : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x)) :
    ∀ᵐ x ∂P, NegSobolev (1 / 8) (Y x) := by
  obtain ⟨N, hN, hNe⟩ := hY
  obtain ⟨ζ, hζ⟩ := N4_7Reg.exists_cutoffs ⊤
  have hap : ∀ φ : PlaneTest, Measurable fun x => nf (N x) φ := fun φ => by
    simp only [nf_apply]; exact (LQGMetric.measurable_distOn_apply _).comp hN
  have hsq : ∀ (φ : PlaneTest) (c : ℝ), planeCov (ctr φ).1 (ctr φ).1 ≤ c →
      ∫⁻ x, ENNReal.ofReal (nf (N x) φ ^ 2) ∂P ≤ ENNReal.ofReal c := fun φ c h => by
    have h1 := N25_5Fin.lintegral_sq_le hG hc (ctr φ).1 MeasurableSet.univ (planeCov_nonneg (ctr φ)) (by
      filter_upwards [hA] with x hx _ t
      rw [green_smul_sq hx]
      exact mul_le_mul_of_nonneg_left (green_le hx _) (sq_nonneg t))
    rw [Measure.restrict_univ, measure_univ, mul_one] at h1
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h1.trans (ENNReal.ofReal_le_ofReal h))
    filter_upwards [hNe] with x hx
    rw [nf_apply, hx]
  have h1 : ∀ᵐ x ∂P, ∀ n, negSobolevSq (1 / 8) (nf (N x)) (ζ n) < ⊤ := ae_all_iff.2 fun n => by
    obtain ⟨C, hC0, hC⟩ := trig_cov (ζ n)
    exact sob_of hap (ζ n) hC0 (by norm_num) fun ξ => ⟨hsq _ _ (hC ξ).1, hsq _ _ (hC ξ).2⟩
  filter_upwards [h1, hNe] with x h2 h3
  refine N4_7Reg.negSob_of_cutoffs (by norm_num) hζ fun n => ?_
  have e : Y x = nf (Y x) + regular ⊤ fun _ => Y x (unitTest ⊤) := by
    show Y x = shift (nf (Y x)) (Y x (unitTest ⊤))
    ext φ
    unfold nf
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  rw [e]
  exact lt_of_le_of_lt (negSobolevSq_add_le _ _ _ _) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) (h3 ▸ h2 n), ENNReal.mul_lt_top (by simp) (reg_const (by norm_num) _ _)⟩)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {M : WPField p.r → PlaneField}

/-- The field at a visit is in the space. -/
theorem real_sob (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, NegSobolev (1 / 8) ((lowVisits K G p z).realField i h) := by
  have hp := E.sector.2.2.1
  have hr := N21_2.seed_r_pos hp
  have := N42_4Fin.prob_wp E.sector
  have h1 : IsProbabilityMeasure ((wpField p.r).map fun x => x.rep) := (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 inferInstance
  have h2 := N48_4Fin.plane_sob hr (N28_3.plane_background_law hp).symm
  refine ae_restrict_of_ae ((ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h2).mono fun h h3 => ?_)
  exact N48_4Fin.sob_shift (by norm_num) h3 _

/-- **The mean at a visit is in the space.** -/
theorem mean_sob (E : Env K G p z) (ho : IsView K G p z i o) {X : Type} [MeasurableSpace X] {Z : WPField p.r → X} (hM : IsMean K G p z Z i M) :
    ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, NegSobolev (1 / 8) (M h) := by
  have := N42_4Fin.prob_wp E.sector
  set Q := (lowVisits K G p z).event (wpField p.r) i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold ConeVisits.event; infer_instance
  by_cases h0 : Q univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  obtain ⟨g1, g2⟩ := N62_2Fin.green_residual (N21_3.readSigma_le _ _) (hM.fld.mono_ac hac) (N46_3Fin.green_smul hc hc' hM.fld hM.green)
  have h1 := (N46_3Fin.ae_smul hc _).1 (res_sob (N21_3.readSigma_le _ _) g1 (A := fun h => (lowVisits K G p z).target h i) g2
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => (N46_3Fin.chart_adm h).1)))
  filter_upwards [h1, real_sob E i] with h a b
  have := N31_7Fin.sob_sub b a
  rwa [sub_sub_cancel] at this

end IGBlueprint.Lib.N53_3Fin
