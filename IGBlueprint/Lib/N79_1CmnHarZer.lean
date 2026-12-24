import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N37_4FinTipHar
import Mathlib.Probability.ConditionalExpectation
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-!
# `HarmonicPart` of 79.1: the Laplacian of a test is not seen from outside

For the field of `U` with a harmonic mean and a test `ψ` with support in `C`, the value on the Laplacian of `ψ` is
independent of the field off `C` and has mean zero (`condExp_lap`). Also the moments of the field (`memLp_apply`,
`sr1`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1CmnHar

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N37_4Fin

variable {U : Window} {m : ℂ → ℝ}

theorem loc_harmonic (hm : Harmonic (points U) m) : LocallyIntegrableOn m (points U) :=
  ContinuousOn.locallyIntegrableOn (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) U.isOpen.measurableSet

theorem centred_apply (hm : LocallyIntegrableOn m (points U)) (T : Fld U) (φ : Test U) :
    (T - regular U m) φ = T φ - ∫ z, m z * φ z := by
  rw [show (T - regular U m) φ = T φ - regular U m φ from rfl, N25_2.regular_apply hm]

theorem memLp_apply (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (φ : Test U) :
    MemLp (fun h : Fld U => h φ) 2 (gffLaw U m) := by
  have hP := N25_2.isProbabilityMeasure_gffLaw hU (loc_harmonic hm)
  have hZ := (N25_2.isZeroBoundaryGFF_gffLaw hU (loc_harmonic hm)).process
  have h1 : MemLp (fun h : Fld U => (h - regular U m) φ) 2 (gffLaw U m) :=
    (hZ.gaussian.hasGaussianLaw_eval φ).memLp_two
  have h2 := h1.add (memLp_const (∫ z, m z * φ z))
  refine h2.ae_eq (Eventually.of_forall fun h => ?_)
  show (h - regular U m) φ + ∫ z, m z * φ z = h φ
  rw [centred_apply (loc_harmonic hm), sub_add_cancel]

/-- The local Sobolev moments of the field. -/
theorem sr1 (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (ζ : Test U) :
    ∫⁻ h : Fld U, InteractingSLE.Sobolev.negSobolevSq (1 / 2) h ζ ∂gffLaw U m < ⊤ := by
  have hP := N25_2.isProbabilityMeasure_gffLaw hU (loc_harmonic hm)
  have h := InteractingSLE.Sobolev.aux11_sr1 hU (N25_2.isZeroBoundaryGFF_gffLaw hU (loc_harmonic hm)) hm
    (ε := 1 / 2) (by norm_num) ζ
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun T => ?_)) h
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  show T φ = (T - regular U m) φ + Distribution.ofFun U m volume ⊤ φ
  rw [centred_apply (loc_harmonic hm), Distribution.ofFun_apply (loc_harmonic hm)]
  have e : ∫ z, φ z • m z = ∫ z, m z * φ z := integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [e, sub_add_cancel]

theorem integral_lap (hm : Harmonic (points U) m) (ψ : Test U) : ∫ z, m z * lapT U ψ z = 0 := by
  rw [lapT_eq]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm (zsTest (zsT ψ).2) ψ.tsupport_subset

/-- **The conditional mean of the Laplacian of a test given the field off its support vanishes.** -/
theorem condExp_lap (hU : ZBAdmissible U) (hm : Harmonic (points U) m) {C : Set ℂ} (ψ : Test U)
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ C) :
    (gffLaw U m)[fun h : Fld U => h (lapT U ψ) | observed fun (h : Fld U)
      (φ : {φ : Test U // Disjoint (tsupport (φ : ℂ → ℝ)) C}) => h φ.1] =ᵐ[gffLaw U m] fun _ => 0 := by
  have hP := N25_2.isProbabilityMeasure_gffLaw hU (loc_harmonic hm)
  have hl := loc_harmonic hm
  have hZ := (N25_2.isZeroBoundaryGFF_gffLaw hU hl).process
  set P := gffLaw U m with hPdef
  set J := {φ : Test U // Disjoint (tsupport (φ : ℂ → ℝ)) C} with hJ
  set Z : Test U → Fld U → ℝ := fun φ h => (h - regular U m) φ with hZd
  have hZm : ∀ φ, Measurable (Z φ) := fun φ => hZ.measurable φ
  have hX0 : ∀ h : Fld U, Z (lapT U ψ) h = h (lapT U ψ) := fun h => by
    show (h - regular U m) _ = _
    rw [centred_apply hl, integral_lap hm, sub_zero]
  have hG : IsGaussianProcess (Sum.elim (fun _ : Unit => Z (lapT U ψ)) fun j : J => Z j.1) P := by
    have h1 := hZ.gaussian.comp_right (Sum.elim (fun _ : Unit => lapT U ψ) fun j : J => j.1)
    have e : (Sum.elim (fun _ : Unit => Z (lapT U ψ)) fun j : J => Z j.1) =
        Z ∘ Sum.elim (fun _ : Unit => lapT U ψ) fun j : J => j.1 := by
      funext s
      cases s <;> rfl
    rw [e]
    exact h1
  have hind := hG.indepFun_of_covariance_eq_zero (fun _ => (hZm _).aemeasurable) (fun j => (hZm j.1).aemeasurable)
    fun _ j => by
      refine (hZ.covariance_eq (lapT U ψ) j.1).trans ?_
      have h1 := N26_1Fin.greenCov_lap hU le_rfl (θ := ψ) ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩ j.1
      rw [lapT_eq, N26_1Fin.coe_cmTestOn]
      refine h1.trans ?_
      have h2 : ∀ z, ψ z * j.1 z = 0 := fun z => by
        by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
        · rw [image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 j.2 h (hψ hz), mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      simp [h2]
  set S : (J → ℝ) → J → ℝ := fun v j => v j + ∫ z, m z * j.1 z with hS
  have hSm : Measurable S := measurable_pi_iff.2 fun j => (measurable_pi_apply j).add_const _
  have hev : Measurable fun v : Unit → ℝ => v () := measurable_pi_apply ()
  have hind2 := hind.comp hev hSm
  have e1 : (fun v : Unit → ℝ => v ()) ∘ (fun (h : Fld U) (_ : Unit) => Z (lapT U ψ) h) = fun h => h (lapT U ψ) :=
    funext hX0
  have e2 : S ∘ (fun (h : Fld U) (j : J) => Z j.1 h) = fun h j => h j.1 := by
    funext h j
    show (h - regular U m) j.1 + ∫ z, m z * j.1 z = h j.1
    rw [centred_apply hl, sub_add_cancel]
  rw [e1, e2, IndepFun_iff_Indep] at hind2
  have hXm : Measurable fun h : Fld U => h (lapT U ψ) := measurable_distOn_apply _
  have h3 := condExp_indep_eq hXm.comap_le
    (Measurable.comap_le (measurable_pi_iff.2 fun _ => measurable_distOn_apply _))
    (Measurable.stronglyMeasurable (comap_measurable fun h : Fld U => h (lapT U ψ))) hind2
  have h4 : ∫ h : Fld U, h (lapT U ψ) ∂P = 0 := by
    rw [← hZ.centered (lapT U ψ)]
    exact integral_congr_ae (Eventually.of_forall fun h => (hX0 h).symm)
  refine h3.trans (Eventually.of_forall fun _ => ?_)
  exact h4

end IGBlueprint.Lib.N79_1CmnHar
