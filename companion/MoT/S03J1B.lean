import MoT.S03J1A
import MoT.S03F1
import MoT.S03F3
import MoT.S03F4O

/-!
# 3.J1, part B: the shift with its density written by the field

`X = h(-Δf/2π)` is the pairing `(h, f)_∇`; the law is `S03F4.law_field`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J1

open MoT.S03F1 MoT.S03F4 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h : Ω → Fld U}

theorem loc_sub (f : Test U) (c : ℝ) : LocallyIntegrableOn (fun z => f z - c) (points U) :=
  ((f.continuous.sub continuous_const).locallyIntegrable).locallyIntegrableOn _

/-- `∫ (f - c) (-Δf/2π) = ∫ f (-Δf/2π)`. -/
theorem int_energy (f : Test U) (c : ℝ) : ∫ z, (f z - c) * dirTest f z = ∫ z, f z * negLap f z := by
  have i1 : Integrable fun z => f z * dirTest f z := integrable_mul_test (f.continuous.locallyIntegrable.locallyIntegrableOn _) _
  simp only [sub_mul]
  rw [integral_sub i1 ((integrable_test _).const_mul c), integral_const_mul, int_dir, mul_zero, sub_zero]
  simp only [dirTest_neg]

/-- **The shift**, if `h(-Δf/2π)` has the covariance `∫ (f - c) φ` with `h(φ)`. -/
theorem shift_law (H : CG ⊤ P h) (hm : Measurable h) (f : Test U) (c : ℝ)
    (hc : ∀ φ : Test U, ∫ ω, h ω (dirTest f) * h ω φ ∂P = ∫ z, (f z - c) * φ z) :
    (P.map fun ω => h ω + regular U fun z => f z - c) =
      weight (P.map h) fun k => Real.exp (k (dirTest f) - (∫ z, f z * negLap f z) / 2) := by
  have hX : IsDir ⊤ P h (fun z => f z - c) fun ω => h ω (dirTest f) :=
    ⟨H.aem _, ⟨fun _ => dirTest f, fun _ => trivial, by simp⟩, fun φ _ => hc φ⟩
  have hE : ∫ ω, h ω (dirTest f) ^ 2 ∂P = ∫ z, f z * negLap f z := by
    rw [← int_energy f c, ← hc]
    exact integral_congr_ae (Eventually.of_forall fun ω => pow_two _)
  rw [← law_field H (loc_sub f c) hX, hE]
  have hd : Measurable fun k : Fld U => ENNReal.ofReal (Real.exp (k (dirTest f) - (∫ z, f z * negLap f z) / 2)) :=
    (Real.measurable_exp.comp ((measurable_eval _).sub_const _)).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (H.meas.mono_ac (tilt_ac _ _)) hs, tilt, withDensity_apply _ (hm hs), weight,
    withDensity_apply _ hs, setLIntegral_map hs hd hm]
  rfl

/-- The same for a Gaussian field with kernel `K`, if the potential of `-Δf/2π` is `f - c`. -/
theorem shift_gauss {K : ℂ → ℂ → ℝ} (hK : Ker U K) {μ : Measure (Fld U)} (hμ : IsGaussField U K μ) (f : Test U) (c : ℝ)
    (hp : ∀ᵐ z, z ∈ points U → potT K (dirTest f) z = f z - c) :
    (μ.map fun h => h + regular U fun z => f z - c) =
      weight μ fun k => Real.exp (k (dirTest f) - (∫ z, f z * negLap f z) / 2) := by
  have hg : IsGauss U K μ id := isGauss_id.2 hμ
  have h1 := shift_law (cg_of_gauss hg).1 measurable_id f c fun φ => by
    rw [(isGauss_iff_gau.1 hg).mul hK trivial trivial, pair_symm hK, ← integral_potT]
    refine integral_congr_ae (hp.mono fun z hz => ?_)
    by_cases h : z ∈ points U
    · simp only [hz h]; ring
    · simp only [test_off φ h]; ring
  rwa [Measure.map_id] at h1

/-- The zero boundary field. -/
theorem shift_zero (hU : ZBAdmissible U) (hZ : IGBlueprint.GFF P h fun _ => 0) (f : Test U) :
    (P.map fun ω => h ω + regular U f) =
      weight (P.map h) fun k => Real.exp (k (dirTest f) - (∫ z, f z * negLap f z) / 2) := by
  have hB : IsZeroBoundaryGFF U h P := ⟨hZ.2.1, by simpa only [zero_mul, integral_zero, sub_zero] using hZ.2.2⟩
  have H := zb_cg hB
  have := H.prob
  have h1 := shift_law H hZ.2.1 f 0 fun φ => by
    have e1 : cov[fun ω => h ω (dirTest f), fun ω => h ω φ; P] = _ := hB.process.covariance_eq (dirTest f) φ
    rw [covariance_eq_sub (H.memLp trivial) (H.memLp trivial), H.mean trivial, zero_mul, sub_zero,
      zeroGFFTestCov_eq_inner hU, dirTest_eq] at e1
    have e2 : zbRiesz U (cmTestOn (zs f)) = QuantumZipper.K3.gradFeat (U : Set ℂ) (zs f).1 :=
      congrArg Subtype.val (Lib.N79_1Markov.R_cmTestOn hU (zs f))
    rw [e2, real_inner_comm, Lib.N79_1Markov.pair_zbRiesz hU φ (zs f).2] at e1
    simp only [sub_zero]
    rw [dirTest_eq]
    exact e1
  simpa only [sub_zero] using h1

/-- **3.J1**, all four clauses. -/
theorem shift_dens_aux : (∀ (U : Window), Bornology.IsBounded (points U) ∨ U ≤ hWin → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld U),
      GFF P Z (fun _ => 0) → ∀ f : Test U, (P.map fun ω => Z ω + regular U f) =
        weight (P.map Z) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ (U : Window) (K : ℂ → ℂ → ℝ) (σ : Measure ℂ), S03F1.Flat U K → S03F1.IsPin U σ → ∀ f : Test U,
      (gaussField U (S03F1.pinKer K σ)).map (fun h => h + regular U fun z => f z - ∫ w, f w ∂σ) =
        weight (gaussField U (S03F1.pinKer K σ)) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    (∀ f : PlaneTest, (∀ r > 0, ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) = 0) →
      (gaussField ⊤ latC).map (fun h => h + regular ⊤ f) =
        weight (gaussField ⊤ latC) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2)) ∧
    ∀ f : HTest, (∀ r > 0, ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0) →
      (gaussField hWin latH).map (fun h => h + regular hWin f) =
        weight (gaussField hWin latH) fun h => Real.exp (h (dirTest f) - (∫ z, f z * negLap f z) / 2) := by
  refine ⟨fun U hU Ω _ P Z hZ f => ?_, fun U K σ hU hσ f => ?_, fun f h0 => ?_, fun f h0 => ?_⟩
  · refine shift_zero ?_ hZ f
    rcases hU with h | h
    · exact zbAdmissible_of_isBounded h
    · exact zbAdmissible_of_subset_H h
  · exact shift_gauss (ker_pin hU.model.ker (good_of_pin hU hσ)) (isGaussField_pin hU hσ) f _
      (Eventually.of_forall fun z hz => pot_pin hU hσ f hz)
  · have hg : IsGaussField ⊤ latC (gaussField ⊤ latC) := by
      unfold gaussField; rw [dite_eq_left S03F3.exists_latC]; exact S03F3.exists_latC.choose_spec
    have h1 := shift_gauss (ker_latC ⊤) hg f 0 (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))] with z hz _
      rw [pot_latC f h0 hz, sub_zero])
    simpa only [sub_zero] using h1
  · have hg : IsGaussField hWin latH (gaussField hWin latH) := by
      unfold gaussField; rw [dite_eq_left S03F3.exists_latH]; exact S03F3.exists_latH.choose_spec
    have h1 := shift_gauss (ker_latH hWin) hg f 0 (Eventually.of_forall fun z hz => by rw [pot_latH f h0 hz, sub_zero])
    simpa only [sub_zero] using h1

end MoT.S03J1
