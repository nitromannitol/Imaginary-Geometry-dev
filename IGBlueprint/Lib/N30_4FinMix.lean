import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N25_4FinSel

/-!
# Node 30.4: the mixture over the integers

`condExp_mix`: if a conditional expectation given a record is a function of a shorter record and of a
countable value, then the one given the shorter record is the sum over the values. `mixtureOf`: hence the
characters of the field given the geometric record are mixtures over the integers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

section Mix

variable {Ω X Y C : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace C]
  [Countable C] [MeasurableSingletonClass C] [StandardBorelSpace C] [Nonempty C] {P : Measure Ω} [IsFiniteMeasure P]

/-- **Averaging over a countable value.** -/
theorem condExp_mix {Z : Ω → X} {J : Ω → C} {R : Ω → Y} (hZ : AEMeasurable Z P) (hJ : AEMeasurable J P)
    (hle : readSigma P Z ≤ readSigma P R) {g : Ω → ℂ} {q : X × C → ℂ} (hq : Measurable q)
    (h : P[g | readSigma P R] =ᵐ[P] fun x => q (Z x, J x)) :
    P[g | readSigma P Z] =ᵐ[P] fun x => ∑' a, ((condDistrib J Z P (Z x) {a}).toReal : ℂ) * q (Z x, a) := by
  have hqi : Integrable (fun x => q (Z x, J x)) P := integrable_condExp.congr h
  have e1 : (fun x => q (Z x, J x)) =ᵐ[P] fun x => q (hZ.mk Z x, J x) := by
    filter_upwards [hZ.ae_eq_mk] with x hx
    rw [← hx]
  have hqi' : Integrable (fun x => q (hZ.mk Z x, J x)) P := hqi.congr e1
  have hR : readSigma P Z = readSigma P (hZ.mk Z) := N42_1Fin.readSigma_congr hZ.ae_eq_mk
  have hK : condDistrib J Z P = condDistrib J (hZ.mk Z) P := condDistrib_congr_right hZ.ae_eq_mk
  have hi : ∀ᵐ x ∂P, Integrable (fun a => q (hZ.mk Z x, a)) (condDistrib J (hZ.mk Z) P (hZ.mk Z x)) :=
    Integrable.condDistrib_ae hZ.measurable_mk.aemeasurable hJ
      ((integrable_map_measure hq.aestronglyMeasurable (hZ.measurable_mk.aemeasurable.prodMk hJ)).2 hqi')
  have h2 : P[g | readSigma P Z] =ᵐ[P]
      fun x => ∫ a, q (hZ.mk Z x, a) ∂condDistrib J (hZ.mk Z) P (hZ.mk Z x) := by
    refine (condExp_condExp_of_le hle (N42_1Fin.readSigma_le R)).symm.trans
      ((condExp_congr_ae (h.trans e1)).trans ?_)
    rw [hR]
    exact (N42_1Fin.condExp_readSigma hZ.measurable_mk hqi').trans
      (condExp_prod_ae_eq_integral_condDistrib hZ.measurable_mk hJ hq.stronglyMeasurable hqi')
  filter_upwards [h2, hi, hZ.ae_eq_mk] with x h3 h4 h5
  rw [h3, integral_countable h4, hK, h5]
  exact tsum_congr fun a => Complex.real_smul

omit [Countable C] [MeasurableSingletonClass C] in
/-- The regular conditional law, for a finite measure. -/
theorem given_cond {Z : Ω → X} {J : Ω → C} (hZ : AEMeasurable Z P) (hJ : AEMeasurable J P) :
    Given P Z J (condDistrib J Z P) := by
  have hK := (condDistrib J Z P).measurable
  refine ⟨hZ, hJ, hK.aemeasurable, ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
  have h1 : P {ω | Z ω ∈ A ∧ J ω ∈ B} = P.map (fun ω => (Z ω, J ω)) (A ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hZ.prodMk hJ) (hA.prod hB)]; rfl
  have hB' : Measurable fun x => condDistrib J Z P x B := (Measure.measurable_coe hB).comp hK
  rw [h1, ← compProd_map_condDistrib hZ hJ, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA,
    lintegral_map' (hB'.indicator hA).aemeasurable hZ, ← lintegral_indicator₀ (hZ.nullMeasurableSet_preimage hA)]
  rfl

end Mix

variable {n m : ℕ}

theorem recovers_restrict {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {F : Ω → X} {G : Ω → Y} (h : Recovers P F G) (S : Set Ω) : Recovers (P.restrict S) F G := by
  obtain ⟨h1, f, hf, hfe⟩ := h
  exact ⟨h1.restrict, f, hf, ae_restrict_of_ae hfe⟩

theorem measurable_charGaussian {X : Type} [MeasurableSpace X] {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => charGaussian (a x) (b x) := by
  unfold charGaussian
  exact Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp ha)).sub
    ((Complex.measurable_ofReal.comp hb).div_const 2))

/-- **The mixture over the integers.** -/
theorem mixtureOf {d : Survey n} : MixtureOf d m := by
  intro Ω _ P r M hfit hM
  obtain ⟨c1, c2, c3, c4, c5, -, c7, -⟩ := hM
  have hP : IsProbabilityMeasure P := hfit.1.2.2.2.2.1
  set P₁ := P.restrict r.positive with hP₁
  have hZ : AEMeasurable r.Z P₁ := c1.restrict
  have hJ : AEMeasurable r.J P₁ := (measurable_snd.comp_aemeasurable c4.1).restrict
  obtain ⟨-, C, hC, hCe⟩ := recovers_restrict c2 r.positive
  obtain ⟨-, f, hf, hfe⟩ := recovers_restrict c3 r.positive
  obtain ⟨-, f', hf', hfe'⟩ := recovers_restrict c4 r.positive
  obtain ⟨-, N, hN, hNe⟩ := c5
  have hle : readSigma P₁ r.Z ≤ readSigma P₁ r.R :=
    N42_1Fin.readSigma_mono_of (measurable_fst.comp hf) (hfe.mono fun x hx => by
      show r.Z x = (f (r.R x)).1
      rw [hx])
  have hMN : ∀ᵐ x ∂P₁, M x = N (f' (r.Z x, r.J x)) := by
    filter_upwards [hNe, hfe'] with x h1 h2
    rw [h2, h1]
  refine ⟨condDistrib r.J r.Z P₁, N ∘ f', given_cond hZ hJ, hN.comp hf', hMN, fun φ => ?_⟩
  have hq : Measurable fun y : Reports n × Charges m =>
      charGaussian (N (f' y) φ) (greenCov (points (C y.1)) φ φ) :=
    measurable_charGaussian ((N30_2Ker.measurable_eval_fld φ).comp (hN.comp hf'))
      ((N25_4Fin.measurable_gc φ).comp (hC.comp measurable_fst))
  refine (condExp_mix hZ hJ hle hq ((c7.2.2 φ).trans ?_)).trans ?_
  · filter_upwards [hMN, hCe] with x h1 h2
    show charGaussian (M x φ) (greenCov (points (r.complement x)) φ φ) = _
    rw [h1, h2]
  · filter_upwards [hCe] with x h1
    simp only [h1]
    rfl

end IGBlueprint.Lib.N30_4Fin
