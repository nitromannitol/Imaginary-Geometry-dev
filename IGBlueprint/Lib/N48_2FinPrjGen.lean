import IGBlueprint.Lib.N48_2FinPrjCrs
import IGBlueprint.Lib.N2_2PTest3

/-!
# Node 48.2, step 14: from character identities to the projection test

`proj_of`: the projection test of a record holds as soon as, for all events of the record and all tests `φ`, the integrals of the characters of
the coefficients against the characters of the remainder have the Gaussian value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_2Fin.Prj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin IGBlueprint.Lib.N32_3FinSp LQGMetric
open IGBlueprint.Lib.N2_2Integrand (psiT remainder_eq sum_add_remainder coefficients_eq)
open InteractingSLE (IsHarmonicDistOn)

variable {n : ℕ} {μ : Measure HField} [IsProbabilityMeasure μ] {m : ℂ → ℝ} {X : Type} [MeasurableSpace X] {Z : HField → X} {A : HField → Set ℂ}

/-- The event that all tests have their support in the random set. -/
def Sp (A : HField → Set ℂ) (v : Fin n → HTest) : Set HField := {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g}

/-- The difference of the character of the coefficients and its Gaussian value. -/
def Qf (m : ℂ → ℝ) (v : Fin n → HTest) (u : Fin n → ℝ) (g : HField) : ℂ := cis (∑ i, u i * coefficients v m g i) - ev (∑ i, u i ^ 2)

/-- The record together with the remainder. -/
@[instance_reducible] def Jf (μ : Measure HField) (Z : HField → X) (m : ℂ → ℝ) (v : Fin n → HTest) : MeasurableSpace HField :=
  readSigma μ Z ⊔ observed (remainder v m ∘ id)

/-- **From character identities to the projection test.** -/
theorem proj_of (hZ : AEMeasurable Z μ) (hmh : IsHarmonicDistOn (regular hWin m) H)
    (hA : ∀ v : HTest, Known μ (readSigma μ Z) {g | tsupport (v : ℂ → ℝ) ⊆ A g})
    (h : ∀ (n : ℕ) (v : Fin n → HTest), OrthonormalTests v → ∀ (u : Fin n → ℝ) (φ : HTest) (B : Set X), MeasurableSet B →
      ∫ g, wt (Z ⁻¹' B) g * (wt (Sp A v) g * Qf m v u g) * cis (g (psiT v 0 φ)) ∂μ = 0) :
    ProjectionTest μ (readSigma μ Z) id m A := by
  intro n v hv u
  show ∀ᵐ g ∂μ, (∀ i, tsupport (v i : ℂ → ℝ) ⊆ A g) →
    (μ[fun g => cis (∑ i, u i * coefficients v m g i) | Jf μ Z m v]) g = charGaussian 0 (∑ i, u i ^ 2)
  have hG := sig_le (P := μ) Z
  have hcm : ∀ i, Measurable fun g => coefficients v m g i := fun i => by
    simp_rw [coefficients_eq v m hmh]
    exact measurable_distOn_apply _
  have hθ : Measurable fun g => ∑ i, u i * coefficients v m g i := Finset.measurable_fun_sum _ fun i _ => (hcm i).const_mul _
  have hf : Wgt μ inferInstance fun g => cis (∑ i, u i * coefficients v m g i) := Wgt.char hθ.aestronglyMeasurable
  have hE : Known μ (readSigma μ Z) (Sp A v) := by
    choose D hD h3 using fun i => hA (v i)
    refine ⟨⋂ i, D i, @MeasurableSet.iInter _ _ (readSigma μ Z) _ _ hD, ?_⟩
    filter_upwards [ae_all_iff.2 h3] with x a2
    rw [mem_iInter]; exact forall_congr' a2
  have hS : Wgt μ (readSigma μ Z) (wt (Sp A v)) := Wgt.event hE
  have hq0 : Integrable (Qf m v u) μ := hf.int.sub (integrable_const _)
  have hq : Integrable (fun g => wt (Sp A v) g * Qf m v u g) μ := (hS.mono hG).int_mul hq0
  let Z' := hZ.mk Z
  have hZ' : Measurable Z' := hZ.measurable_mk
  let W : HField → HTest → ℝ := fun g χ => remainder v m g χ
  have hRm : Measurable (remainder v m) := measurable_distOn_iff.2 fun φ => by
    simp_rw [fun g => remainder_eq v m hmh g φ]
    exact measurable_distOn_apply _
  have hW : Measurable W := measurable_pi_iff.2 fun χ => (measurable_distOn_apply χ).comp hRm
  have hJle : Jf μ Z m v ≤ readSigma μ fun g => (Z g, W g) := by
    refine sup_le (sig_mono ⟨hZ.prodMk hW.aemeasurable, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩) ?_
    rintro _ ⟨C, hC, rfl⟩
    have h1 : MeasurableSet[observed W] (remainder v m ⁻¹' C) := by
      have h2 : @Measurable _ _ (observed W) _ (remainder v m) :=
        (@measurable_distOn_iff _ _ (observed W) _).2 fun φ => (measurable_pi_apply φ).comp (comap_measurable W)
      exact h2 hC
    obtain ⟨C', hC', h3⟩ := h1
    refine N22_1Fin.mem_readSigma.2 ⟨hRm hC, Prod.snd ⁻¹' C', measurable_snd hC', ae_of_all _ fun g => ?_⟩
    exact (Set.ext_iff.1 h3 g).symm
  have hJm := hJle.trans (sig_le (P := μ) fun g => (Z g, W g))
  have key : ∀ D, MeasurableSet[observed fun x => (Z' x, W x)] D → ∫ x in D, wt (Sp A v) x * Qf m v u x ∂μ = 0 := fun D hD => by
    refine zeroC hZ' hW (fun (p : Finset HTest × (HTest → ℝ)) w => cis (∑ i ∈ p.1, p.2 i * w i)) (fun p => ?_)
      (fun p w => (norm_cis _).le) (fun p => ⟨(p.1, fun i => -p.2 i), fun w => ?_⟩) (fun μ ν _ _ h => law_reads h) hq
      (fun B hB p => ?_) hD
    · exact measurable_cis.comp (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      unfold cis
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    · rw [← h n v hv u (∑ i ∈ p.1, p.2 i • i) B hB]
      refine integral_congr_ae ?_
      filter_upwards [hZ.ae_eq_mk] with g b1
      have b4 : wt (Z' ⁻¹' B) g = wt (Z ⁻¹' B) g := by
        show wt B (Z' g) = wt B (Z g)
        rw [b1]
      have b3 : ∑ i ∈ p.1, p.2 i * W g i = g (psiT v 0 (∑ i ∈ p.1, p.2 i • i)) := by
        rw [← remainder_eq v m hmh, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      show wt (Z' ⁻¹' B) g * _ * cis (∑ i ∈ p.1, p.2 i * W g i) = _
      rw [b3, b4]
  have h1 : μ[fun g => wt (Sp A v) g * Qf m v u g | Jf μ Z m v] =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hJm hq (fun _ _ _ => integrableOn_zero) (fun D hD _ => ?_) aestronglyMeasurable_zero).symm
    obtain ⟨-, C, hC, h2⟩ := N22_1Fin.mem_readSigma.1 (hJle _ hD)
    have h3 : D =ᵐ[μ] (fun g => (Z' g, W g)) ⁻¹' C := by
      filter_upwards [h2, hZ.ae_eq_mk] with g a b
      refine propext (a.trans ?_)
      show (Z g, W g) ∈ C ↔ (Z' g, W g) ∈ C
      rw [b]
    refine (integral_zero _ _).trans ?_
    rw [setIntegral_congr_set h3, key _ ⟨C, hC, rfl⟩]
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (μ := μ) (m := Jf μ Z m v) (ContinuousLinearMap.mul ℝ ℂ)
    (hS.mono (le_sup_left : readSigma μ Z ≤ Jf μ Z m v)).1 hq hq0
  have h3 := condExp_sub hf.int (integrable_const (ev (∑ i, u i ^ 2))) (Jf μ Z m v)
  have h4 : μ[fun _ : HField => ev (∑ i, u i ^ 2) | Jf μ Z m v] = fun _ => ev (∑ i, u i ^ 2) := condExp_const hJm _
  filter_upwards [h1, h2, h3] with g a1 a2 a3 hx
  have b1 : wt (Sp A v) g * (μ[Qf m v u | Jf μ Z m v]) g = 0 := a2.symm.trans a1
  have b2 : (μ[Qf m v u | Jf μ Z m v]) g = (μ[fun g => cis (∑ i, u i * coefficients v m g i) | Jf μ Z m v]) g - ev (∑ i, u i ^ 2) := by
    refine a3.trans ?_
    rw [Pi.sub_apply, h4]
  rw [wt_mem (show g ∈ Sp A v from hx), one_mul, b2, sub_eq_zero] at b1
  refine b1.trans ?_
  rw [char_ev 0 (Finset.sum_nonneg fun i _ => sq_nonneg _), show cis 0 = 1 by simp [cis], one_mul]

end IGBlueprint.Lib.N48_2Fin.Prj
