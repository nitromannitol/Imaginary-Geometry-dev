import IGBlueprint.Lib.N1_1Runs
import InteractingSLE.Spec.Sec2.GirsanovDensity

/-! Deterministic gaps with positive drift have a stage realization with dummy noise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

theorem gap_eq_of_sq {X : ℝ≥0 → ℝ} {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (hn : ∀ t, 0 ≤ X t) (hsq : ∀ t, X t ^ 2 = x^2 + 2*b*(t : ℝ)) (t : ℝ≥0) :
    X t = x + ∫ s in (0 : ℝ)..t, b / X s.toNNReal := by
  let f := fun s : ℝ => Real.sqrt (x^2 + 2*b*s)
  have he (s : ℝ≥0) : X s = f s := by unfold f; rw [← hsq, Real.sqrt_sq (hn _)]
  have hc : ContinuousOn f (Icc 0 t) := by unfold f; fun_prop
  have hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f (b / f s) s := by
    intro s hs
    have hp : 0 < x^2 + 2*b*s := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
      (mul_pos two_pos hb) hs.1)
    have h1 : HasDerivAt (fun u => x^2 + 2*b*u) (2*b) s := by
      simpa using ((hasDerivAt_id s).const_mul (2*b)).const_add (x^2)
    unfold f
    convert h1.sqrt hp.ne' using 1
    field_simp
  have hi : IntervalIntegrable (fun s => b / f s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun _ _ => div_nonneg hb.le (Real.sqrt_nonneg _))
  have hI : (∫ s in (0 : ℝ)..t, b / X s.toNNReal) = f t - f 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2 hc hd hi)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    rw [he, Real.coe_toNNReal _ hs.1]
  rw [hI,he,show f 0 = x by simp [f,Real.sqrt_sq hx]]
  ring

theorem dummy_gap {μ : Measure Curve} {E : Set Curve} {x b : ℝ}
    (hb : 0 < b) (hx : 0 ≤ x)
    (hg : ∀ᵐ c ∂μ, c ∈ E ∧ Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤)
    (hdet : Deterministic μ)
    (hsq : ∀ᵐ c ∂μ, ∀ t : ℝ≥0, (VE E x c t - WE E c t)^2 = x^2 + 2*b*(t : ℝ)) :
    GapData μ E x 0 (b-2) := by
  obtain ⟨c,rfl⟩ := hdet
  obtain ⟨hm,hg,hd,hl⟩ := of_ae_dirac_curve hg
  have hs := of_ae_dirac_curve hsq
  obtain ⟨_,_,hle,_⟩ := mark_fields_stageE hm hg hd hl hx
  obtain ⟨Ω,mΩ,P,hP,F,B,hB,hc,h0⟩ := OneForce.exists_filteredBrownian
  have := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hM := ProbabilityTheory.IsPreBrownianReal.isMartingale B F P
  have hQ : Martingale (fun t ω => B t ω ^ 2 - (t : ℝ)) F P :=
    ProbabilityTheory.IsFilteredPreBrownian.squareSubTime_isMartingale
  refine ⟨Ω,mΩ,P,hP,F,fun _ => c,B,measurable_const,by rw [Measure.map_const,measure_univ,one_smul],
    fun _ => measurable_const,fun _ => measurable_const,hM.stronglyAdapted,hc,h0,
    ProbabilityTheory.Martingale.IsLocalMartingale hM (fun ω => (hc ω).isCadlag),
    ProbabilityTheory.Martingale.IsLocalMartingale hQ (fun ω => (((hc ω).pow 2).sub NNReal.continuous_coe).isCadlag),?_⟩
  filter_upwards with ω t
  simp only [zero_mul,sub_zero,sub_add_cancel]
  exact gap_eq_of_sq (X := fun u => VE E x c u - WE E c u) hb hx
    (fun u => sub_nonneg.mpr (hle u)) hs t

end IGBlueprint.Lib.N1_1
