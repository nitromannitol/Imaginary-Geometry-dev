import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.S03F1
import MoT.Anc6Def

/-!
# 11.M1, part D: the field given the driver, as an independent pinned field

`pinned_law`: if `h` is free with the mean `M` given `𝒟`, on the event `E ∈ 𝒟`, then on `E` the field `h - M`, pinned at a test `ρ` of mass one, is
independent of `𝒟` with the law `μρ ρ` of the pinned free field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerH IsFree IsGauss pinT Model)
open scoped NNReal ENNReal

namespace MoT.S11M1

/-- The law of the free field on `ℍ` pinned at `ρ`. -/
def pinLaw (ρ : Test hWin) : Measure HField := gaussField hWin (pinT kerH ρ)

/-- The field `h - M`, pinned at `ρ`. -/
def pinned (ρ : Test hWin) (M : ℂ → ℝ) (h : HField) : HField :=
  shift (h - regular hWin M) (-((h - regular hWin M) ρ))

theorem pinLaw_free {ρ : Test hWin} (hρ : ∫ z, ρ z = 1) : IsProbabilityMeasure (pinLaw ρ) ∧ IsFree hWin kerH (pinLaw ρ) id := by
  obtain ⟨P, hP⟩ := S03F1.exists_free .half
  have h1 := S03F1.free_pin_smooth .half ρ hρ hP
  have hp := hP.prob
  have e : P.map (fun ω => shift (id ω) (-(id ω ρ))) = pinLaw ρ := h1.map_eq
  have hp' : IsProbabilityMeasure (pinLaw ρ) := by
    rw [← e]; infer_instance
  refine ⟨hp', hp', measurable_id.aemeasurable, fun φ hφ => ?_⟩
  have h2 : Measurable fun h : HField => cis (h φ) := by
    have h1 : Measurable cis := by unfold cis; fun_prop
    exact h1.comp (LQGMetric.measurable_distOn_apply φ)
  have h3 := integral_map h1.meas (f := fun h : HField => cis (h φ)) h2.aestronglyMeasurable
  rw [e] at h3
  have h4 : ∀ h : HField, shift h (-(h ρ)) φ = h φ := fun h => by rw [S03F1.shift_eval, hφ, mul_zero, add_zero]
  refine h3.trans (Eq.trans ?_ (hP.char φ hφ))
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [id, h4])

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} {M : Ω → ℂ → ℝ} {h : Ω → HField}

/-- Known factors come out of a conditional expectation (complex valued). -/
theorem pull_out {f g : Ω → ℂ} (hg : Measurable[𝒟] g) (hfg : Integrable (f * g) P) (hf : Integrable f P) :
    P[f * g | 𝒟] =ᵐ[P] P[f | 𝒟] * g :=
  condExp_bilin_of_stronglyMeasurable_right (m := 𝒟) (ContinuousLinearMap.mul ℝ ℂ) hg.stronglyMeasurable hfg hf

theorem measurable_centered (hm : Measurable h) (hMl : ∀ ω, LocallyIntegrableOn (M ω) (points hWin))
    (hM : ∀ φ : Test hWin, Measurable fun ω => ∫ z, M ω z * φ z) : Measurable fun ω => h ω - regular hWin (M ω) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun ω => (h ω - regular hWin (M ω)) φ) = fun ω => h ω φ - ∫ z, M ω z * φ z := by
    funext ω; rw [← Lib.N25_2.regular_apply (hMl ω) φ]; rfl
  rw [e]
  exact ((LQGMetric.measurable_distOn_apply φ).comp hm).sub (hM φ)

theorem measurable_pinned (ρ : Test hWin) (hm : Measurable h) (hMl : ∀ ω, LocallyIntegrableOn (M ω) (points hWin))
    (hM : ∀ φ : Test hWin, Measurable fun ω => ∫ z, M ω z * φ z) : Measurable fun ω => pinned ρ (M ω) (h ω) := by
  have h1 := measurable_centered hm hMl hM
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun ω => pinned ρ (M ω) (h ω) φ) =
      fun ω => (h ω - regular hWin (M ω)) φ + -((h ω - regular hWin (M ω)) ρ) * ∫ z, φ z := by
    funext ω; exact S03F1.shift_eval _ _ _
  rw [e]
  exact ((LQGMetric.measurable_distOn_apply φ).comp h1).add (((LQGMetric.measurable_distOn_apply ρ).comp h1).neg.mul_const _)

/-- Given an event of `𝒟` the centered field is free. -/
theorem free_cond [IsProbabilityMeasure P] (hh : Anc6.FreeGivenOn 𝒟 P E hWin kerH M h) (hm : Measurable h)
    (hMl : ∀ ω, LocallyIntegrableOn (M ω) (points hWin)) (hM : ∀ φ : Test hWin, Measurable[𝒟] fun ω => ∫ z, M ω z * φ z)
    {A : Set Ω} (hA : MeasurableSet[𝒟] A) (hAE : A ⊆ E) (hA0 : P A ≠ 0) :
    IsFree hWin kerH (P[|A]) fun ω => h ω - regular hWin (M ω) := by
  have hle := hh.le
  have hcm : Measurable cis := by unfold cis; fun_prop
  have hAm : MeasurableSet A := hle _ hA
  have hp : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA0
  refine ⟨hp, (measurable_centered hm hMl fun φ => (hM φ).mono hle le_rfl).aemeasurable, fun φ hφ => ?_⟩
  set m : Ω → ℝ := fun ω => ∫ z, M ω z * φ z with hmdef
  have hmm : Measurable[𝒟] m := hM φ
  have e1 : ∀ ω, cis ((h ω - regular hWin (M ω)) φ) = cis (h ω φ) * cis (-m ω) := fun ω => by
    have : (h ω - regular hWin (M ω)) φ = h ω φ + -m ω := by
      show h ω φ - regular hWin (M ω) φ = _
      rw [Lib.N25_2.regular_apply (hMl ω) φ]; ring
    rw [this, Lib.cis_mul_cis]
  have hE : MeasurableSet E := hle _ hh.event
  have hhm : Measurable fun ω => cis (h ω φ) := hcm.comp ((LQGMetric.measurable_distOn_apply φ).comp hm)
  have hn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by rw [cis]; exact Complex.norm_exp_ofReal_mul_I x
  have hem : Measurable[𝒟] fun ω => cis (-m ω) := hcm.comp hmm.neg
  have hI : Integrable (E.indicator fun ω => cis (h ω φ)) P :=
    (Integrable.of_bound hhm.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hn _).le)).indicator hE
  have hI2 : Integrable ((E.indicator fun ω => cis (h ω φ)) * fun ω => cis (-m ω)) P := by
    refine Integrable.of_bound (hI.aestronglyMeasurable.mul (hem.mono hle le_rfl).aestronglyMeasurable) 1 (ae_of_all _ fun ω => ?_)
    rw [Pi.mul_apply, norm_mul, hn, mul_one]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]; exact (hn _).le
    · rw [indicator_of_notMem hω, norm_zero]; exact zero_le_one
  have h1 := pull_out hem hI2 hI
  have h2 : ∫ ω in A, cis ((h ω - regular hWin (M ω)) φ) ∂P = ∫ ω in A, charGaussian 0 (S03F1.pair kerH φ φ) ∂P := by
    have a1 : ∫ ω in A, cis ((h ω - regular hWin (M ω)) φ) ∂P =
        ∫ ω in A, ((E.indicator fun ω => cis (h ω φ)) * fun ω => cis (-m ω)) ω ∂P :=
      setIntegral_congr_fun hAm fun ω hω => by
        rw [Pi.mul_apply, indicator_of_mem (hAE hω)]; exact e1 ω
    rw [a1, ← setIntegral_condExp hle hI2 hA]
    refine setIntegral_congr_ae hAm ?_
    filter_upwards [h1, hh.char φ hφ] with ω b1 b2 hω
    rw [b1, Pi.mul_apply, b2 (hAE hω), cis, charGaussian, charGaussian, ← Complex.exp_add]
    congr 1
    simp only [hmdef]
    push_cast; ring
  rw [ProbabilityTheory.cond, integral_smul_measure, h2, setIntegral_const, smul_smul]
  have h3 : ((P A)⁻¹).toReal * P.real A = 1 := by
    rw [ENNReal.toReal_inv, measureReal_def]
    exact inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hA0, measure_ne_top _ _⟩)
  rw [h3, one_smul]

/-- **The pinned field is independent of `𝒟`.** -/
theorem pinned_law [IsProbabilityMeasure P] (hh : Anc6.FreeGivenOn 𝒟 P E hWin kerH M h) (hm : Measurable h)
    (hMl : ∀ ω, LocallyIntegrableOn (M ω) (points hWin)) (hM : ∀ φ : Test hWin, Measurable[𝒟] fun ω => ∫ z, M ω z * φ z)
    {ρ : Test hWin} (hρ : ∫ z, ρ z = 1) {α : Type} [MeasurableSpace α] {st : Ω → α} (hst : Measurable[𝒟] st) :
    (P.restrict E).map (fun ω => (st ω, pinned ρ (M ω) (h ω))) = ((P.restrict E).map st).prod (pinLaw ρ) := by
  have hle := hh.le
  have := (pinLaw_free hρ).1
  have hE : MeasurableSet E := hle _ hh.event
  have hsm : Measurable st := hst.mono hle le_rfl
  have hpm := measurable_pinned ρ hm hMl fun φ => (hM φ).mono hle le_rfl
  refine (Measure.prod_eq fun S R hS hR => ?_).symm
  have hA : MeasurableSet[𝒟] (st ⁻¹' S ∩ E) := (hst hS).inter hh.event
  have hAm : MeasurableSet (st ⁻¹' S ∩ E) := hle _ hA
  rw [Measure.map_apply (hsm.prodMk hpm) (hS.prod hR), Measure.map_apply hsm hS,
    Measure.restrict_apply ((hsm.prodMk hpm) (hS.prod hR)), Measure.restrict_apply (hsm hS)]
  have e : (fun ω => (st ω, pinned ρ (M ω) (h ω))) ⁻¹' (S ×ˢ R) ∩ E =
      (st ⁻¹' S ∩ E) ∩ (fun ω => pinned ρ (M ω) (h ω)) ⁻¹' R := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
  rw [e]
  rcases eq_or_ne (P (st ⁻¹' S ∩ E)) 0 with h0 | h0
  · rw [h0, zero_mul]; exact measure_mono_null inter_subset_left h0
  have h1 := (S03F1.free_pin_smooth .half ρ hρ (free_cond hh hm hMl hM hA inter_subset_right h0)).map_eq
  have h2 : (P[|st ⁻¹' S ∩ E]) ((fun ω => pinned ρ (M ω) (h ω)) ⁻¹' R) = pinLaw ρ R := by
    rw [← Measure.map_apply hpm hR]
    exact congrArg (fun μ : Measure HField => μ R) h1
  rw [cond_apply hAm] at h2
  rw [← h2, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-! ## The mean of Lemma 7.1 -/

theorem measurable_mean {γ r : ℝ} {Z : Ω → ℝ} (hZ : Measurable Z) (φ : Test hWin) :
    Measurable fun ω => ∫ z, Anc6.Frame.half.mean γ r 0 (Z ω : ℂ) z * φ z := by
  have h1 : Measurable fun p : ℝ × ℂ => Anc6.Frame.half.mean γ r 0 (p.1 : ℂ) p.2 * φ p.2 := by
    refine Measurable.mul ?_ (φ.continuous.measurable.comp measurable_snd)
    simp only [Anc6.Frame.mean]
    exact (((Real.measurable_log.comp (measurable_snd.sub measurable_const).norm).const_mul _).sub
      ((Real.measurable_log.comp (measurable_snd.sub (Complex.measurable_ofReal.comp measurable_fst)).norm).const_mul _)).sub measurable_const
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable.comp hZ

/-- An independent free field plus a mean which is known from `𝒟`. -/
theorem free_random_mean [IsProbabilityMeasure P] (hle : 𝒟 ≤ mΩ) {G : Ω → HField} (hG : IsFree hWin kerH P G) (hGm : Measurable G)
    (hi : Indep (MeasurableSpace.comap G inferInstance) 𝒟 P) (hMl : ∀ ω, LocallyIntegrableOn (M ω) (points hWin))
    (hM : ∀ φ : Test hWin, Measurable[𝒟] fun ω => ∫ z, M ω z * φ z) :
    Anc6.FreeGiven 𝒟 P hWin kerH M fun ω => G ω + regular hWin (M ω) := by
  have hcm : Measurable cis := by unfold cis; fun_prop
  have hn : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by rw [cis]; exact Complex.norm_exp_ofReal_mul_I x
  have ev : ∀ ω (φ : Test hWin), (G ω + regular hWin (M ω)) φ = G ω φ + ∫ z, M ω z * φ z := fun ω φ => by
    rw [← Lib.N25_2.regular_apply (hMl ω) φ]; rfl
  refine ⟨inferInstance, hle, MeasurableSet.univ, ?_, fun φ hφ => ?_⟩
  · refine (LQGMetric.measurable_distOn_iff.2 fun φ => ?_).aemeasurable
    simp only [ev]
    exact ((LQGMetric.measurable_distOn_apply φ).comp hGm).add ((hM φ).mono hle le_rfl)
  have hgm : Measurable fun h : HField => cis (h φ) := hcm.comp (LQGMetric.measurable_distOn_apply φ)
  have hem : Measurable[𝒟] fun ω => cis (∫ z, M ω z * φ z) := hcm.comp (hM φ)
  have hI : Integrable (fun ω => cis (G ω φ)) P :=
    Integrable.of_bound (hgm.comp hGm).aestronglyMeasurable 1 (ae_of_all _ fun ω => (hn _).le)
  have hI2 : Integrable ((fun ω => cis (G ω φ)) * fun ω => cis (∫ z, M ω z * φ z)) P := by
    refine Integrable.of_bound (hI.aestronglyMeasurable.mul (hem.mono hle le_rfl).aestronglyMeasurable) 1 (ae_of_all _ fun ω => ?_)
    rw [Pi.mul_apply, norm_mul, hn, hn, mul_one]
  have e : (univ.indicator fun ω => cis ((G ω + regular hWin (M ω)) φ)) = (fun ω => cis (G ω φ)) * fun ω => cis (∫ z, M ω z * φ z) := by
    funext ω
    rw [indicator_univ, Pi.mul_apply, Lib.cis_mul_cis, ev]
  have hs : StronglyMeasurable[MeasurableSpace.comap G inferInstance] fun ω => cis (G ω φ) :=
    Measurable.stronglyMeasurable (hgm.comp (comap_measurable G))
  rw [e]
  filter_upwards [pull_out hem hI2 hI,
    condExp_indep_eq hGm.comap_le hle hs hi] with ω h1 h2 _
  rw [h1, Pi.mul_apply, h2, hG.char φ hφ, cis, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1; push_cast; ring

end MoT.S11M1
