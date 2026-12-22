import IGBlueprint.Lib.N30_4FinEneMem
import IGBlueprint.Lib.N26_3FinRay
import IGBlueprint.Lib.N26_3FinPropRec
import IGBlueprint.Lib.N30_2FinCond
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 30.4, energy away from the observed set: almost sure limits

* `second_moment_mean`: the pairings of the conditional mean minus `m` have second moment at most four times the variance of
  the field, also on an event which carries only a part of the mass.
* `ae_tendsto_mean`: hence they tend to zero almost surely along tests with geometrically small Dirichlet norm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N30_4FinEne

open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N22_1Fin LQGMetric N30_2MultiplierRiesz

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h M : Ω → Fld U}

/-- Conditional Gaussian laws do not see the total mass. -/
theorem green_scale [IsFiniteMeasure P] (hG : G ≤ mΩ) (hh : AEMeasurable h P) {A : Ω → Set ℂ} (hM : GreenGiven P G h M A)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) : GreenGiven (c • P) G h M A := by
  obtain ⟨h1, h2, h3⟩ := hM
  have hac : c • P ≪ P := Measure.smul_absolutelyContinuous
  refine ⟨h1.mono_ac hac, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, he⟩ := h2 B hB
    exact ⟨C, hC, hac.ae_le he⟩
  · exact hac.ae_le ((N30_2Fin.condExp_smul_measure' hG hc hc' (N30_2Fin.integrable_cis hh φ)).trans (h3 φ))

theorem second_moment_mean [IsProbabilityMeasure P] (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hh : HasLawOn P h (gffLaw U m)) {E : Set Ω} (hG : G ≤ mΩ) {C : Ω → Window} (hC : ∀ x, C x ≤ U)
    (hM : GreenGiven (P.restrict E) G h M fun x => points (C x)) (φ : Test U) :
    ∫⁻ x, ENNReal.ofReal ((M x - regular U m) φ ^ 2) ∂P.restrict E ≤ ENNReal.ofReal (4 * greenCov (points U) φ φ) := by
  set v := greenCov (points U) φ φ with hv
  have hv0 : 0 ≤ v := greenCov_nonneg hU le_rfl φ
  by_cases hE : P E = 0
  · rw [Measure.restrict_eq_zero.2 hE, lintegral_zero_measure]; exact zero_le
  -- the field
  have h1 : ∫⁻ x, ENNReal.ofReal ((h x φ - regular U m φ) ^ 2) ∂P ≤ ENNReal.ofReal v := by
    have hg := N25_2.gff_gffLaw hU hm
    have hms : Measurable fun x : ℝ => ENNReal.ofReal ((x - regular U m φ) ^ 2) :=
      ((measurable_id.sub_const _).pow_const 2).ennreal_ofReal
    rw [N26_3Fin.lintegral_law (f := fun T : Fld U => ENNReal.ofReal ((T φ - regular U m φ) ^ 2)) hh
      (hms.comp (measurable_distOn_apply φ)).aemeasurable]
    have e1 : ∫⁻ T, ENNReal.ofReal (((T : Fld U) φ - regular U m φ) ^ 2) ∂gffLaw U m =
        ∫⁻ x, ENNReal.ofReal ((x - regular U m φ) ^ 2) ∂(gffLaw U m).map (fun T : Fld U => T φ) :=
      (lintegral_map hms (measurable_distOn_apply φ)).symm
    have e2 : (gffLaw U m).map (fun T : Fld U => T φ) = gaussianReal (∫ z, m z * φ z) v.toNNReal := gff_law hg φ
    rw [e1, e2, N25_2.regular_apply hm φ]
    set a := ∫ z, m z * φ z
    have e3 : (gaussianReal a v.toNNReal).map (fun x => x - a) = gaussianReal 0 v.toNNReal := by
      rw [gaussianReal_map_sub_const, sub_self]
    have hms2 : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2) := (measurable_id.pow_const 2).ennreal_ofReal
    rw [show ∫⁻ x, ENNReal.ofReal ((x - a) ^ 2) ∂gaussianReal a v.toNNReal =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal a v.toNNReal).map (fun x => x - a) from
      (lintegral_map hms2 (measurable_id.sub_const a)).symm, e3, N26_3Fin.second_moment, Real.coe_toNNReal _ hv0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  -- the field minus the mean
  have h2 : ∫⁻ x, ENNReal.ofReal ((h x φ - M x φ) ^ 2) ∂P.restrict E ≤ ENNReal.ofReal v := by
    set c : ℝ≥0∞ := (P E)⁻¹ with hc
    have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P E)
    have hct : c ≠ ∞ := ENNReal.inv_ne_top.2 hE
    have : IsProbabilityMeasure (c • P.restrict E) := N30_2Fin.isProbability_cond hE
    have hA : ∀ x, points U \ (points (C x))ᶜ = points (C x) := fun x => by
      rw [Set.sdiff_compl]; exact inter_eq_right.2 (hC x)
    have h3 : GreenGiven (c • P.restrict E) G h M fun x => points U \ (points (C x))ᶜ := by
      simp only [hA]
      exact green_scale hG hh.1.restrict hM hc0 hct
    have h4 := N26_3Fin.cg_green hG hU (hh.1.restrict.mono_ac Measure.smul_absolutelyContinuous)
      (ae_of_all _ fun x => (C x).isOpen.isClosed_compl) h3 φ
    have h5 := N26_3Fin.moment_le hG h4 (C := v) (ae_of_all _ fun x => by
      show greenCov (points U \ (points (C x))ᶜ) φ φ ≤ v
      rw [hA]; exact greenCov_le hU (hC x) φ)
    rw [lintegral_smul_measure, smul_eq_mul] at h5
    refine le_trans ?_ h5
    have h6 : 1 ≤ c := by rw [hc]; exact ENNReal.one_le_inv.2 prob_le_one
    exact le_mul_of_one_le_left zero_le h6
  have h1' := (lintegral_mono' (Measure.restrict_le_self (s := E)) le_rfl).trans h1
  have hms : AEMeasurable (fun x => ENNReal.ofReal (2 * (h x φ - M x φ) ^ 2)) (P.restrict E) :=
    ((((N26_3Fin.apply_aemeasurable hh.1.restrict φ).sub (N26_3Fin.apply_aemeasurable hM.1 φ)).pow_const 2).const_mul 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((M x - regular U m) φ ^ 2) ∂P.restrict E
      ≤ ∫⁻ x, (ENNReal.ofReal (2 * (h x φ - M x φ) ^ 2) + ENNReal.ofReal (2 * (h x φ - regular U m φ) ^ 2)) ∂P.restrict E := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        show (M x φ - regular U m φ) ^ 2 ≤ _
        nlinarith [sq_nonneg ((h x φ - M x φ) + (h x φ - regular U m φ))]
    _ = 2 * (∫⁻ x, ENNReal.ofReal ((h x φ - M x φ) ^ 2) ∂P.restrict E) +
          2 * ∫⁻ x, ENNReal.ofReal ((h x φ - regular U m φ) ^ 2) ∂P.restrict E := by
        rw [lintegral_add_left' hms]
        simp only [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal v + 2 * ENNReal.ofReal v := by gcongr
    _ = ENNReal.ofReal (4 * v) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← add_mul]; norm_num

/-- **Almost sure convergence along small tests.** -/
theorem ae_tendsto_mean [IsProbabilityMeasure P] (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hh : HasLawOn P h (gffLaw U m)) {E : Set Ω} (hG : G ≤ mΩ) {C : Ω → Window} (hC : ∀ x, C x ≤ U)
    (hM : GreenGiven (P.restrict E) G h M fun x => points (C x)) {φ : ℕ → Test U} {D : ℝ}
    (hφ : ∀ n, ‖testVector (φ n)‖ ≤ D * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂P.restrict E, Tendsto (fun n => (M x - regular U m) (φ n)) atTop (𝓝 0) := by
  set A : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal ((M x - regular U m) (φ n) ^ 2) with hA
  have hAm : ∀ n, AEMeasurable (A n) (P.restrict E) := fun n =>
    (((N26_3Fin.apply_aemeasurable hM.1 (φ n)).sub_const (regular U m (φ n))).pow_const 2).ennreal_ofReal
  have hb : ∀ n, ∫⁻ x, A n x ∂P.restrict E ≤ ENNReal.ofReal (4 * D ^ 2 * (1 / 4 : ℝ) ^ n) := fun n => by
    refine (second_moment_mean hU hm hh hG hC hM (φ n)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← tv_sq hU]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hφ n) 2
    have h2 : (D * (1 / 2 : ℝ) ^ n) ^ 2 = D ^ 2 * (1 / 4 : ℝ) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h2] at h1
    linarith
  have hs : Summable fun n : ℕ => 4 * D ^ 2 * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hfin : ∫⁻ x, ∑' n, A n x ∂P.restrict E ≠ ∞ := by
    rw [lintegral_tsum hAm]
    refine ((ENNReal.tsum_le_tsum hb).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hAm) hfin] with x hx
  have h1 : Tendsto (fun n => A n x) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 : Tendsto (fun n => (M x - regular U m) (φ n) ^ 2) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h3.congr fun n => ?_
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h4
  refine tendsto_zero_iff_abs_tendsto_zero _ |>.2 (h4.congr fun n => ?_)
  exact Real.sqrt_sq_eq_abs _

end IGBlueprint.Lib.N30_4FinEne
