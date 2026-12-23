import IGBlueprint.Lib.N30_2FinC1Reg
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N4_7Inv

/-!
# Node 48.4: two facts about the plane field

`wp_atom`: the law of the field modulo `r` has no atoms. `plane_sob`: the plane field is almost surely in the space of `inversionPair`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.Sobolev IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N30_2FinC1

variable {r : ℝ}

theorem wp_atom (hr : 0 < r) (c : WPField r) : wpField r {c} = 0 := by
  obtain ⟨Ω, mΩ, P, hP, hN, hhN⟩ := GFFExist.exists_normalizedWPGFF
  have := isProb_unif
  have h1 := isWPField_model hhN.1 hr
  have hR : Measurable (reduceField r ∘ model r hN) := (N21_2.measurable_reduce r).comp (measurable_model r hhN.1.measurable)
  rw [N21_2.isWPField_unique hr (N22_1Fin.isWPField_wpField hr) h1]
  have hu : mass (unitTest ⊤) = 1 := N25_2Pin.mass_unitTest ⟨0, trivial⟩
  set S : Set (Ω × ℝ) := {x | ∃ j : ℤ, hN x.1 (unitTest ⊤) + r * x.2 = c.rep (unitTest ⊤) + j * r} with hS
  have hSm : MeasurableSet S := by
    rw [hS, ofPred_exists]
    refine MeasurableSet.iUnion fun j => measurableSet_eq_fun ?_ measurable_const
    exact ((GFFInv.measurable_pair _).comp (hhN.1.measurable.comp measurable_fst)).add (measurable_const.mul measurable_snd)
  have h2 : (P.prod (volume.restrict (Icc (0 : ℝ) 1))) S = 0 := by
    rw [Measure.prod_apply hSm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω => ?_)
    have h3 : (Prod.mk ω ⁻¹' S).Countable := by
      have : Prod.mk ω ⁻¹' S ⊆ range fun j : ℤ => (c.rep (unitTest ⊤) + j * r - hN ω (unitTest ⊤)) / r := by
        rintro u ⟨j, hj⟩
        refine ⟨j, ?_⟩
        show _ / r = u
        rw [div_eq_iff hr.ne']
        have hj : hN ω (unitTest ⊤) + r * u = c.rep (unitTest ⊤) + j * r := hj
        linarith
      exact (countable_range _).mono this
    exact h3.measure_zero _
  have hTm : MeasurableSet {x : WPField r | x.rep (unitTest ⊤) = c.rep (unitTest ⊤)} :=
    measurableSet_eq_fun ((LQGMetric.measurable_distOn_apply _).comp (N21_2.measurable_rep hr)) measurable_const
  refine measure_mono_null (t := {x : WPField r | x.rep (unitTest ⊤) = c.rep (unitTest ⊤)}) (by rintro _ rfl; rfl) ?_
  rw [Measure.map_apply hR hTm]
  refine measure_mono_null (fun x hx => ?_) h2
  have h3 : (reduceField r (model r hN x)).rep (unitTest ⊤) = c.rep (unitTest ⊤) := hx
  obtain ⟨j, hj⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (reduceField r (model r hN x)))
  refine ⟨j, ?_⟩
  have h4 : model r hN x (unitTest ⊤) = hN x.1 (unitTest ⊤) + r * x.2 := by
    rw [model, GFFInv.addConst_apply, show ∫ z, unitTest ⊤ z = 1 from hu, one_mul]
  rw [← h4, hj, N25_2Pin.shift_apply, h3, hu, mul_one]

theorem plane_sob (hr : 0 < r) {μ : Measure PlaneField} [IsProbabilityMeasure μ] (hμ : μ = (Background.plane r).law) :
    ∀ᵐ h ∂μ, NegSobolev (1 / 8) h := by
  have hC : PlaneChar r μ id := planeChar_of_law hr measurable_id (Measure.map_id.trans hμ)
  obtain ⟨ζ, hζ⟩ := N4_7Reg.exists_cutoffs ⊤
  have hsq : ∀ (φ : PlaneTest) (c : ℝ), planeCov (ctr φ).1 (ctr φ).1 ≤ c →
      ∫⁻ x, ENNReal.ofReal (nf x φ ^ 2) ∂μ ≤ ENNReal.ofReal c := fun φ c hc => by
    have hl := plane_map measurable_id hC (ctr φ)
    have h0 : HasLaw (fun x : PlaneField => x (ctr φ).1) (gaussianReal 0 ((‖pr (ctr φ)‖ ^ 2).toNNReal)) μ :=
      ⟨(LQGMetric.measurable_distOn_apply _).aemeasurable, hl⟩
    have h1 := h0.hasGaussianLaw
    have h2 : ∫ x : PlaneField, x (ctr φ).1 ∂μ = 0 := by rw [h0.integral_eq, integral_id_gaussianReal]
    have h3 : Var[fun x : PlaneField => x (ctr φ).1; μ] = planeCov (ctr φ).1 (ctr φ).1 := by
      rw [h0.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), planeCov_eq_norm]
    simp only [nf_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal h1.memLp_two.integrable_sq (ae_of_all _ fun x => sq_nonneg _),
      ← variance_of_integral_eq_zero h1.aemeasurable h2, h3]
    exact ENNReal.ofReal_le_ofReal hc
  have hap : ∀ φ : PlaneTest, Measurable fun x : PlaneField => nf x φ := fun φ => by
    simp only [nf_apply]; exact LQGMetric.measurable_distOn_apply _
  have h1 : ∀ᵐ x ∂μ, ∀ n, negSobolevSq (1 / 8) (nf x) (ζ n) < ⊤ := ae_all_iff.2 fun n => by
    obtain ⟨C, hC0, hC⟩ := trig_cov (ζ n)
    exact sob_of hap (ζ n) hC0 (by norm_num) fun ξ => ⟨hsq _ _ (hC ξ).1, hsq _ _ (hC ξ).2⟩
  filter_upwards [h1] with h h2
  refine N4_7Reg.negSob_of_cutoffs (by norm_num) hζ fun n => ?_
  have e : h = nf h + regular ⊤ fun _ => h (unitTest ⊤) := by
    show h = shift (nf h) (h (unitTest ⊤))
    ext φ
    unfold nf
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring
  rw [e]
  exact lt_of_le_of_lt (negSobolevSq_add_le _ _ _ _) (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by simp) (h2 n), ENNReal.mul_lt_top (by simp) (reg_const (by norm_num) _ _)⟩)

end IGBlueprint.Lib.N48_4Fin
