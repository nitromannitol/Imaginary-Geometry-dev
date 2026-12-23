import IGBlueprint.Lib.N22_1FinGreen
import IGBlueprint.Lib.N25_1FinSplit
import LQGMetric.Field.MarkovGermVer3A

/-!
# Node 25.3: complements of closed sets with interior points are admissible

A function vanishing on a small disk is controlled in `L²` of every disk by its energy. Hence the
dual norm of every test function is finite on the complement of a closed set with an interior point
(`adm_off`). The plane itself is not admissible (`not_adm_top`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open LQGMetric QuantumZipper QuantumZipper.K3 LQGMetric.MarkovZB N25_1Fin N22_1Fin

theorem dual_lt_top {A : Opens ℂ} (hA : Anch A) {ρ : ℂ → ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ z, 0 ≤ ρ z) {R : ℝ} (hR : ∀ z ∉ closedBall (0 : ℂ) R, ρ z = 0) :
    dualNormSq (A : Set ℂ) (zeroSpace A) (volume.withDensity fun z => ENNReal.ofReal (ρ z)) < ⊤ := by
  obtain ⟨C, hC, hb⟩ := hA.local_bound R
  set B := closedBall (0 : ℂ) R
  have hB : IsCompact B := isCompact_closedBall 0 R
  set V := ∫ z in B, ρ z ^ 2
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine lt_of_le_of_lt (iSup₂_le fun f hf => ?_) (ENNReal.ofReal_lt_top (r := V * C))
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hf, hpos⟩ := hf
  have hfc : Continuous f := hf.1.continuous
  rw [div_le_iff₀ hpos]
  have e1 : ∫ x, f x ∂(volume.withDensity fun z => ENNReal.ofReal (ρ z)) = ∫ x in B, ρ x * f x := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hR z hz, zero_mul]).symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (ρ x)).toReal • f x = _
    rw [ENNReal.toReal_ofReal (hρ0 x), smul_eq_mul]
  rw [e1]
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict B) (ρ := ρ) (f := f)
    ((hρ.pow 2).continuousOn.integrableOn_compact hB)
    ((hfc.pow 2).continuousOn.integrableOn_compact hB)
    ((hρ.mul hfc).continuousOn.integrableOn_compact hB)
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb f hf) hV

theorem adm_of_anch {A : Opens ℂ} (hA : Anch A) : ZBAdmissible A := by
  have key : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ → tsupport ρ ⊆ A → (∀ z, 0 ≤ ρ z) →
      IsAdmissibleDual A (zeroSpace A) (volume.withDensity fun z => ENNReal.ofReal (ρ z)) := by
    intro ρ hρ hc hs hρ0
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨isFiniteMeasure_withDensity_ofReal (hρ.integrable_of_hasCompactSupport hc).2,
      ⟨_, hc.isCompact, hs.trans subset_closure, ?_⟩, dual_lt_top hA hρ hρ0 (R := R)
        fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hR h)⟩
    rw [withDensity_apply _ (isClosed_tsupport ρ).isOpen_compl.measurableSet]
    refine (setLIntegral_congr_fun (isClosed_tsupport ρ).isOpen_compl.measurableSet
      (g := fun _ => 0) fun z hz => ?_).trans (by simp)
    show ENNReal.ofReal (ρ z) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero]
  intro φ
  have hs : ∀ (g : ℝ → ℝ), g 0 = 0 → tsupport (fun z => g (φ z)) ⊆ tsupport (φ : ℂ → ℝ) :=
    fun g hg => closure_mono fun z hz h0 => hz (by show g (φ z) = 0; rw [h0, hg])
  have h1 := key (fun z => max (φ z) 0) (φ.continuous.max continuous_const)
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hs (fun t => max t 0) (by simp)))
    ((hs (fun t => max t 0) (by simp)).trans φ.tsupport_subset) fun z => le_max_right _ _
  have h2 := key (fun z => max (-φ z) 0) (φ.continuous.neg.max continuous_const)
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (hs (fun t => max (-t) 0) (by simp)))
    ((hs (fun t => max (-t) 0) (by simp)).trans φ.tsupport_subset) fun z => le_max_right _ _
  have e : ∀ t : ℝ, ENNReal.ofReal (max t 0) = ENNReal.ofReal t := fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  simp only [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **Complements of closed sets with interior points are admissible.** -/
theorem adm_off {T : Set ℂ} (hT : IsClosed T) (hi : (interior T).Nonempty) :
    ZBAdmissible (off (⊤ : Opens ℂ) T hT) := by
  obtain ⟨ρ, hρ, hρ1⟩ := LQGMetric.HarmLoc.exists_unit_test isOpen_interior hi
  refine adm_of_anch ⟨ρ, 0, le_rfl, hρ1, fun f hf => le_of_eq ?_⟩
  rw [zero_mul, sq_eq_zero_iff]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  show f z * ρ z = 0
  by_cases hz : z ∈ tsupport (ρ : ℂ → ℝ)
  · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      (hf.2.2 h).2 (interior_subset (hρ hz))
    rw [this, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- **The plane is not admissible.** -/
theorem not_adm_top : ¬ ZBAdmissible (⊤ : Opens ℂ) := by
  intro hA
  obtain ⟨ζ, c, hc, h1, hb⟩ := anch_of_adm hA ⟨0, trivial⟩
  obtain ⟨r₀, hr₀⟩ := ζ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set r := max r₀ 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  set a := c * logCutoffConst ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  -- a large radius
  set R := 2 * r * Real.exp (a + 1) with hR
  have he : 1 < Real.exp (a + 1) := Real.one_lt_exp_iff.2 (by linarith)
  have h2R : 2 * r < R := by
    rw [hR]; exact lt_mul_of_one_lt_right (by positivity) he
  have hlog : Real.log (R / (2 * r)) = a + 1 := by
    rw [hR, mul_div_cancel_left₀ _ (by positivity), Real.log_exp]
  have hmem := MarkovGermVer.logInf_mem_zeroSpace hr0 h2R
  have h2 := hb _ hmem
  have h3 : ∫ z, MarkovGermVer.logInf r R z * ζ z = 1 := by
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show _ * ζ z = ζ z
    by_cases hz : z ∈ tsupport (ζ : ℂ → ℝ)
    · have h4 := mem_closedBall_zero_iff.1 (hr₀ hz)
      rw [MarkovGermVer.logInf_eq_one hr0 h2R (by linarith [le_max_left r₀ 1]), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h4 : En ⊤ (MarkovGermVer.logInf r R) ≤ logCutoffConst ^ 2 / (a + 1) := by
    rw [en_eq_grad hmem, ← hlog]
    unfold gradEnergy
    have h5 := mul_le_mul_of_nonneg_left (MarkovGermVer.integral_norm_fderiv_logInf_sq_le hr0 h2R)
      (show 0 ≤ (2 * π)⁻¹ by positivity)
    refine h5.trans (le_of_eq ?_)
    have := Real.pi_pos
    field_simp
  rw [h3, one_pow] at h2
  have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 hc)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul] at h5
  linarith

end IGBlueprint.Lib.N25_3Fin
