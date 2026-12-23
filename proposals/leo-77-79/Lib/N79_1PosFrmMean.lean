import IGBlueprint.Lib.N25_2FieldBasics
import InteractingSLE.GFF.LocalSets.BoundaryVanishing
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.MarkovWeyl3

/-!
# `RemainderStep` of 79.1: the mean of a random harmonic function

`harm_mean`: `G ω` is harmonic on `S` for almost every `ω`, jointly measurable, and `E |X G z| ≤ B` on `S`. Then `z ↦ E (X G z)` is harmonic
on `S`. The proof is Fubini and Weyl's lemma.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint LQGMetric InteractingSLE.GFF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem harm_mean {S : Window} {G : Ω × ℂ → ℝ} (hG : Measurable G) {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB0 : 0 ≤ B)
    (hh : ∀ᵐ ω ∂P, ∃ g, Harmonic (points S) g ∧ ∀ z ∈ points S, G (ω, z) = g z)
    (hB : ∀ z ∈ points S, ∫⁻ ω, ‖X ω * G (ω, z)‖ₑ ∂P ≤ ENNReal.ofReal B) :
    Harmonic (points S) (fun z => ∫ ω, X ω * G (ω, z) ∂P) := by
  set u : ℂ → ℝ := fun z => ∫ ω, X ω * G (ω, z) ∂P with hu
  have hSm : MeasurableSet (points S) := S.isOpen.measurableSet
  have hm : Measurable fun p : ℂ × Ω => X p.2 * G (p.2, p.1) := (hX.comp measurable_snd).mul (hG.comp measurable_swap)
  have hum : Measurable u := (hm.stronglyMeasurable.integral_prod_right').measurable
  have huB : ∀ z ∈ points S, ‖u z‖ ≤ B := fun z hz => by
    have h := (enorm_integral_le_lintegral_enorm (fun ω => X ω * G (ω, z)) (μ := P)).trans (hB z hz)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hB0] at h
  have hloc : LocallyIntegrableOn u (points S) := by
    refine (locallyIntegrableOn_iff S.isOpen.isLocallyClosed).2 fun K hK hKc => ?_
    exact Measure.integrableOn_of_bounded hKc.measure_lt_top.ne hum.aestronglyMeasurable
      ((ae_restrict_mem hKc.measurableSet).mono fun z hz => huB z (hK hz))
  -- Fubini
  have hfub : ∀ φ : Test S, ∫ z, u z * φ z = ∫ ω, X ω * (∫ z, G (ω, z) * φ z) ∂P := fun φ => by
    have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
    have h1 : Integrable (fun p : ℂ × Ω => X p.2 * G (p.2, p.1) * φ p.1) (volume.prod P) := by
      have hm3 : Measurable fun p : ℂ × Ω => X p.2 * G (p.2, p.1) * φ p.1 := hm.mul (hφm.comp measurable_fst)
      refine ⟨hm3.aestronglyMeasurable, ?_⟩
      show ∫⁻ p, _ ∂_ < ⊤
      rw [lintegral_prod _ hm3.enorm.aemeasurable]
      have h2 : ∀ z, ∫⁻ ω, ‖X ω * G (ω, z) * φ z‖ₑ ∂P ≤ ENNReal.ofReal B * ‖φ z‖ₑ := fun z => by
        by_cases hz : z ∈ points S
        · simp only [enorm_mul (X _ * _)]
          rw [lintegral_mul_const' _ _ enorm_ne_top]
          gcongr
          exact hB z hz
        · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
          simp [h0]
      refine (lintegral_mono h2).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).2
    calc ∫ z, u z * φ z = ∫ z, ∫ ω, X ω * G (ω, z) * φ z ∂P := by simp only [hu, integral_mul_const]
      _ = ∫ ω, ∫ z, X ω * G (ω, z) * φ z ∂volume ∂P := integral_integral_swap h1
      _ = _ := by simp only [mul_assoc, integral_const_mul]
  have hT : ∀ f : MarkovZB.zsSub (S : Set ℂ), regular S u (MarkovHarm.cmTestOn f) = 0 := fun f => by
    rw [N25_2.regular_apply hloc, hfub]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hh] with ω ⟨g, hg, hgG⟩
    have h1 : ∫ z, G (ω, z) * MarkovHarm.cmTestOn f z = ∫ z, g z * MarkovHarm.cmTestOn f z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points S
      · show G (ω, z) * _ = _; rw [hgG z hz]
      · have h0 : MarkovHarm.cmTestOn f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ((MarkovHarm.cmTestOn f).tsupport_subset h)
        show G (ω, z) * _ = g z * _; rw [h0, mul_zero, mul_zero]
    rw [h1]
    have h2 : ∫ z, g z * MarkovHarm.cmTestOn f z = 0 :=
      HarmLoc.integral_mul_cmTest_of_harmonic S.isOpen hg (MarkovZB.zsTest f.2) f.2.2.2
    rw [h2, mul_zero]; rfl
  obtain ⟨g, hg, hgu⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (regular S u) hT
  have he : ∀ z ∈ points S, u z = g z := fun z hz => by
    obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (S.isOpen.mem_nhds hz)
    have h1 := hgu (bumpTest z hδ hb)
    rw [N25_2.regular_apply hloc, hfub, coe_bumpTest, integral_mul_bumpFun_of_harmonic S.isOpen hg hδ hb] at h1
    have h2 : ∫ ω, X ω * (∫ w, G (ω, w) * bumpFun z δ w) ∂P = u z * (δ ^ 2 * bumpMass) := by
      rw [hu]
      simp only
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hh] with ω ⟨k, hk, hkG⟩
      have h3 : ∫ w, G (ω, w) * bumpFun z δ w = ∫ w, k w * bumpFun z δ w := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        by_cases hw : w ∈ closedBall z δ
        · show G (ω, w) * _ = _; rw [hkG w (hb hw)]
        · have h0 : bumpFun z δ w = 0 := bumpFun_eq_zero hδ (not_le.1 hw).le
          show G (ω, w) * _ = k w * _; rw [h0, mul_zero, mul_zero]
      rw [h3, integral_mul_bumpFun_of_harmonic S.isOpen hk hδ hb, hkG z hz, mul_assoc]
    rw [h2] at h1
    have hm0 : δ ^ 2 * bumpMass ≠ 0 := by have := bumpMass_pos; positivity
    exact mul_right_cancel₀ hm0 h1
  exact fun z hz => (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (S.isOpen.mem_nhds hz) he)).2 (hg z hz)

end IGBlueprint.Lib.N79_1Pos.Frm
