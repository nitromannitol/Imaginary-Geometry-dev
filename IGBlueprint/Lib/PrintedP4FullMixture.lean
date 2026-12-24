import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.CondDistrib

/-! A field which is Gaussian given a record is a mixture of Gaussians given a coarser record, as
soon as the record is recovered from the coarser one and a countable label. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

section Read

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The completed record of `F` gives the conditional expectations of any version of `F`. -/
theorem condExp_readSigma_version {F F' : Ω → H} (hF' : Measurable F') (hFF : F =ᵐ[P] F')
    {g : Ω → ℂ} (hg : Integrable g P) :
    condExp (readSigma P F) P g =ᵐ[P] condExp (observed F') P g := by
  have hle : observed F' ≤ readSigma P F := by
    rintro _ ⟨C, hC, rfl⟩
    exact N21_2FinK.mem_readSigma.2 ⟨hF' hC, C, hC, hFF.mono fun x hx => by rw [mem_preimage, hx]⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (N21_3.readSigma_le P F) hg
    (fun _ _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable
  obtain ⟨-, C, hC, h⟩ := N21_2FinK.mem_readSigma.1 hS
  have he : S =ᵐ[P] F' ⁻¹' C := by
    filter_upwards [h, hFF] with x h1 h2
    exact propext (h1.trans (by rw [h2]; rfl))
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact setIntegral_condExp hF'.comap_le hg ⟨C, hC, rfl⟩

end Read

/-- **The mixture.** `record` is what the Gaussian law is read from, `geo = T record` the coarser
record, `J` the countable label and `Λ` the recovery of `record`. -/
theorem mixture_of_labels {Ω G R A : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace R] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [StandardBorelSpace A] [Nonempty A]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {M : Ω → HField}
    {rest : Ω → Set ℂ} (record : Ω → R) (geo : Ω → G) (T : R → G) (hT : Measurable T)
    (hgeo : ∀ ω, geo ω = T (record ω)) (J : Ω → A) (hJ : AEMeasurable J P)
    (Λ : G × A → R) (hΛ : Measurable Λ) (hrec : AEMeasurable record P)
    (hlift : ∀ᵐ ω ∂P, Λ (geo ω, J ω) = record ω)
    (V : HTest → G → ℝ) (hV : ∀ ψ, Measurable (V ψ))
    (hVe : ∀ ψ : HTest, ∀ᵐ ω ∂P, greenCov (rest ω) ψ ψ = V ψ (geo ω))
    (hG : GreenGiven P (readSigma P record) h M rest) :
    ∃ (K : G → Measure A) (Mv : G × A → HField), Given P geo J K ∧ Measurable Mv ∧
      (∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω)) ∧
      ∀ ψ : HTest, condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
        fun ω => ∑' a : A, ((K (geo ω) {a}).toReal : ℂ) *
          charGaussian (Mv (geo ω, a) ψ) (greenCov (rest ω) ψ ψ) := by
  have hst : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  -- the mean is a measurable function of the record
  obtain ⟨Fm, hFm, hMF⟩ := N21_2FinK.known_factor (P := P) (F := record) (M := M) fun B hB => by
    obtain ⟨C, hC, hCe⟩ := hG.2.1 B hB
    exact (N21_2FinK.mem_readSigma.1 (show MeasurableSet[readSigma P record] C from hC)).2.imp
      fun D hD => ⟨hD.1, by filter_upwards [hCe, hD.2] with x h1 h2; exact h1.trans h2⟩
  set record' := hrec.mk record with hrecord'
  have hrr : record =ᵐ[P] record' := hrec.ae_eq_mk
  set geo' : Ω → G := fun ω => T (record' ω) with hgeo'
  have hgeo'm : Measurable geo' := hT.comp hrec.measurable_mk
  have hgg : geo =ᵐ[P] geo' := hrr.mono fun ω hω => by simp only [hgeo, hgeo', hω]
  have hgeom : AEMeasurable geo P := ⟨geo', hgeo'm, hgg⟩
  set Mv : G × A → HField := fun p => Fm (Λ p) with hMv
  have hMvm : Measurable Mv := hFm.comp hΛ
  have hM : ∀ᵐ ω ∂P, M ω = Mv (geo ω, J ω) := by
    filter_upwards [hMF, hlift] with ω h1 h2
    simp only [hMv, h1, h2]
  refine ⟨condDistrib J geo' P, Mv, ?_, hMvm, hM, fun ψ => ?_⟩
  · have h1 := N21_2.given_condDistrib hgeo'm.aemeasurable hJ
    refine ⟨hgeom, hJ, ?_, ?_, fun B C hB hC => ?_⟩
    · rw [Measure.map_congr hgg]
      exact h1.2.2.1
    · rw [Measure.map_congr hgg]
      exact h1.2.2.2.1
    have e1 : P {ω | geo ω ∈ B ∧ J ω ∈ C} = P {ω | geo' ω ∈ B ∧ J ω ∈ C} :=
      measure_congr (hgg.mono fun ω hω => by
        change (geo ω ∈ B ∧ J ω ∈ C) = (geo' ω ∈ B ∧ J ω ∈ C)
        rw [hω])
    have e2 : geo ⁻¹' B =ᵐ[P] geo' ⁻¹' B := hgg.mono fun ω hω => by
      change (geo ω ∈ B) = (geo' ω ∈ B)
      rw [hω]
    rw [e1, h1.2.2.2.2 B C hB hC, setLIntegral_congr e2.symm]
    exact lintegral_congr_ae (ae_restrict_of_ae (hgg.mono fun ω hω => by simp only [hω]))
  · set f : G × A → ℂ := fun p => charGaussian (Mv p ψ) (V ψ p.1) with hf
    have hfm : Measurable f := by
      have h1 : Measurable fun p : G × A => Mv p ψ := (LQGMetric.measurable_distOn_apply ψ).comp hMvm
      have h2 : Measurable fun p : G × A => V ψ p.1 := (hV ψ).comp measurable_fst
      simp only [hf, charGaussian]
      exact Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp h1)).sub ((Complex.measurable_ofReal.comp h2).div_const _))
    -- the integrand is integrable because its conditional expectation does not vanish
    have hci : Integrable (fun ω => cis (h ω ψ)) P := by
      by_contra hn
      have h0 := hG.2.2 ψ
      rw [condExp_of_not_integrable hn] at h0
      obtain ⟨ω, hω⟩ := h0.exists
      exact Complex.exp_ne_zero _ hω.symm
    have hZ : condExp (readSigma P record) P (fun ω => cis (h ω ψ)) =ᵐ[P]
        fun ω => f (geo' ω, J ω) := by
      filter_upwards [hG.2.2 ψ, hM, hVe ψ, hgg] with ω h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    have hfi : Integrable (fun ω => f (geo' ω, J ω)) P := integrable_condExp.congr hZ
    have hle : readSigma P geo ≤ readSigma P record := by
      intro S hS
      obtain ⟨hSm, C, hC, hCe⟩ := N21_2FinK.mem_readSigma.1 hS
      refine N21_2FinK.mem_readSigma.2 ⟨hSm, T ⁻¹' C, hT hC, hCe.mono fun ω hω => ?_⟩
      rw [mem_preimage, ← hgeo]
      exact hω
    have h1 : condExp (readSigma P geo) P (fun ω => cis (h ω ψ)) =ᵐ[P]
        condExp (readSigma P geo) P (fun ω => f (geo' ω, J ω)) :=
      (condExp_condExp_of_le hle (N21_3.readSigma_le P record)).symm.trans (condExp_congr_ae hZ)
    have h2 := condExp_readSigma_version hgeo'm hgg hfi
    have h3 := condExp_prod_ae_eq_integral_condDistrib (μ := P) (X := geo') (Y := J) (f := f)
      hgeo'm hJ hfm.stronglyMeasurable hfi
    have h4 : ∀ᵐ ω ∂P, Integrable (fun a => f (geo' ω, a)) (condDistrib J geo' P (geo' ω)) := by
      refine Integrable.condDistrib_ae (f := f) hgeo'm.aemeasurable hJ ?_
      exact (integrable_map_measure hfm.aestronglyMeasurable
        (hgeo'm.aemeasurable.prodMk hJ)).2 hfi
    refine h1.trans (h2.trans (h3.trans ?_))
    filter_upwards [h4, hgg, hVe ψ] with ω hω h5 h6
    rw [integral_countable hω]
    refine tsum_congr fun a => ?_
    rw [h5, Complex.real_smul]
    simp only [hf]
    rw [h6, h5]
    rfl

end IGBlueprint.PrintedIV
