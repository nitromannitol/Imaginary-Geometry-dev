import IGBlueprint.Lib.N25_3FinCore
import IGBlueprint.Lib.N25_1FinFd
import IGBlueprint.Lib.N2_3Patch

/-!
# `LocStep`: an event read off the field away from every compact set outside `T` does not react to translations off `T`

`char_zero`: a weight with vanishing characters has integral zero on every event of the observation.
`far_of_known`: the weight of an event has the property `FarG` of 25.3 for `T` if, for each compact set `K` in the window which misses
`T`, the event is almost surely an event of the field off `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Loc

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt
  LQGMetric.MarkovGerm QuantumZipper QuantumZipper.K3 N30_2ZeroBoundaryIso N21_2Fin N25_1Fin N25_3Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem char_zero {O : Window} {X : Ω → Fld O} (hX : Measurable X) {u : Ω → ℂ} (hu : Integrable u P)
    (h0 : ∀ ψ : Test O, ∫ x, u x * cis (X x ψ) ∂P = 0) {S : Set (Fld O)} (hS : MeasurableSet S) : ∫ x in X ⁻¹' S, u x ∂P = 0 := by
  have hle : observed X ≤ mΩ := hX.comap_le
  have hci : ∀ ψ : Test O, ∀ g : Ω → ℂ, Integrable g P → Integrable (fun x => g x * cis (X x ψ)) P := fun ψ g hg => by
    simp_rw [mul_comm (g _)]
    exact hg.bdd_mul (c := 1) ((measurable_cis_pair ψ).comp hX).aestronglyMeasurable (ae_of_all _ fun x => (norm_cis _).le)
  have hcu : Integrable (fun x => starRingEnd ℂ (u x)) P := (Complex.conjCLE.toContinuousLinearMap).integrable_comp hu
  have hconj : ∀ ψ : Test O, ∫ x, starRingEnd ℂ (u x) * cis (X x ψ) ∂P = 0 := fun ψ => by
    have h1 := congrArg (starRingEnd ℂ) (h0 (-ψ))
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = starRingEnd ℂ (u x * cis (X x (-ψ)))
    rw [map_mul, map_neg, N22_1Fin.cis_neg', Complex.conj_conj]
  have half : ∀ v : Ω → ℝ, Integrable v P → (∀ ψ : Test O, ∫ x, (v x : ℂ) * cis (X x ψ) ∂P = 0) → ∫ x in X ⁻¹' S, v x ∂P = 0 := by
    intro v hv hv0
    have h1 := condExp_zero_of_char hX (fun (ψ : Test O) g => cis (g ψ)) (fun ψ => measurable_cis_pair ψ)
      (fun ψ g => (norm_cis _).le) (fun μ ν _ _ he => finite_law_fld he) hv hv0
    rw [← setIntegral_condExp hle hv ⟨S, hS, rfl⟩, integral_congr_ae (ae_restrict_of_ae h1)]
    simp
  have hre := half (fun x => (u x).re) hu.re fun ψ => by
    have e : ∀ x, ((u x).re : ℂ) * cis (X x ψ) = (1/2 : ℂ) * (u x * cis (X x ψ) + starRingEnd ℂ (u x) * cis (X x ψ)) := fun x => by
      rw [← add_mul, Complex.add_conj]; push_cast; ring
    simp only [e]
    rw [integral_const_mul, integral_add (hci ψ _ hu) (hci ψ _ hcu), h0, hconj, add_zero, mul_zero]
  have him := half (fun x => (u x).im) hu.im fun ψ => by
    have e : ∀ x, ((u x).im : ℂ) * cis (X x ψ) =
        (-Complex.I/2 : ℂ) * (u x * cis (X x ψ) - starRingEnd ℂ (u x) * cis (X x ψ)) := fun x => by
      rw [← sub_mul, Complex.sub_conj]
      push_cast
      linear_combination (((u x).im : ℂ) * cis (X x ψ)) * Complex.I_sq
    simp only [e]
    rw [integral_const_mul, integral_sub (hci ψ _ hu) (hci ψ _ hcu), h0, hconj, sub_zero, mul_zero]
  have h2 := integral_re_add_im (μ := P.restrict (X ⁻¹' S)) (𝕜 := ℂ) hu.integrableOn
  rw [← h2]
  have h3 : ∫ x in X ⁻¹' S, RCLike.re (u x) ∂P = 0 := hre
  have h4 : ∫ x in X ⁻¹' S, RCLike.im (u x) ∂P = 0 := him
  rw [h3, h4]; simp

/-- **Events read off the field away from compact sets.** -/
theorem far_of_known {U : Window} {m : ℂ → ℝ} {h : Ω → Fld U} (C : Core (Background.proper U m) P h) {T : Set ℂ} (hT : IsClosed T)
    {E : Set Ω} (hk : ∀ K : Set ℂ, IsCompact K → K ⊆ points U \ T → ∃ S : Set (Fld (win (points U \ K))), MeasurableSet S ∧
      ∀ᵐ x ∂P, restrictField (win (points U \ K)) (h x) ∈ S ↔ x ∈ E) :
    FarG (Background.proper U m) P h T hT (E.indicator fun _ => (1 : ℝ)) := by
  intro f χ hχ
  change Test U at χ
  set K : Set ℂ := tsupport f.1 with hK
  let O : Window := win (points U \ K)
  obtain ⟨S, hS, hSE⟩ : ∃ S : Set (Fld O), MeasurableSet S ∧ ∀ᵐ x ∂P, restrictField O (h x) ∈ S ↔ x ∈ E :=
    hk K f.2.2.1.isCompact f.2.2.2
  have hOU : O ≤ U := interior_subset.trans sdiff_subset
  have hOK : ∀ z ∈ points O, z ∉ K := fun z hz => (interior_subset hz : z ∈ points U \ K).2
  set c : ℂ := ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC U χ z * f.1 z) : ℝ) : ℂ) with hc
  have hev : ∀ φ : Test U, Measurable fun x => cis (h x φ) := fun φ => (measurable_cis_pair φ).comp C.meas
  have hin : ∀ φ : Test U, Integrable (fun x => cis (h x φ)) P := fun φ =>
    Integrable.of_bound (hev φ).aestronglyMeasurable 1 (ae_of_all _ fun x => (norm_cis _).le)
  have hin2 : ∀ φ : Test U, Integrable (fun x => cis (h x φ) * cis (h x (cmTestOn (upU f)))) P := fun φ =>
    Integrable.of_bound ((hev φ).mul (hev _)).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [norm_mul, norm_cis, norm_cis, one_mul])
  have hX : Measurable fun x => restrictField O (h x) := (N2_3R.measurable_restrictField hOU).comp C.meas
  have key := char_zero (P := P) hX (u := fun x => cis (h x χ) * cis (h x (cmTestOn (upU f))) - c * cis (h x χ))
    ((hin2 χ).sub ((hin χ).const_mul c)) (fun ψ => by
      have h1 := C.far T hT f (χ + asTest U ψ) trivial
      have e0 : ⇑(asTest U ψ) = ψ := N2_3.coe_asTest ψ (ψ.tsupport_subset.trans hOU)
      have e1 : ∫ z, extC U (χ + asTest U ψ) z * f.1 z = ∫ z, extC U χ z * f.1 z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show extC U (χ + asTest U ψ) z * f.1 z = extC U χ z * f.1 z
        rw [coe_extC, coe_extC]
        show (χ z + asTest U ψ z) * f.1 z = χ z * f.1 z
        by_cases hz : z ∈ K
        · have : asTest U ψ z = 0 := by
            rw [e0]; exact image_eq_zero_of_notMem_tsupport fun h' => hOK z (ψ.tsupport_subset h') hz
          rw [this, add_zero]
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      have e2 : ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, extC U (χ + asTest U ψ) z * f.1 z) : ℝ) : ℂ) = c := by rw [e1]
      replace h1 : ∫ x, ((1 : ℝ) : ℂ) * (cis (h x (χ + asTest U ψ)) * cis (h x (cmTestOn (upU f)))) ∂P =
        c * ∫ x, ((1 : ℝ) : ℂ) * cis (h x (χ + asTest U ψ)) ∂P := by rw [← e2]; exact h1
      simp only [Complex.ofReal_one, one_mul] at h1
      have e3 : ∀ x, (cis (h x χ) * cis (h x (cmTestOn (upU f))) - c * cis (h x χ)) * cis (restrictField O (h x) ψ) =
          cis (h x (χ + asTest U ψ)) * cis (h x (cmTestOn (upU f))) - c * cis (h x (χ + asTest U ψ)) := fun x => by
        rw [N2_3R.restrictField_apply hOU, map_add, cis_add]; ring
      simp only [e3]
      rw [integral_sub (hin2 _) ((hin _).const_mul c), integral_const_mul, h1, sub_self]) hS
  have hEn : NullMeasurableSet E P := (hX hS).nullMeasurableSet.congr (eventuallyEqSet_iff.2 hSE)
  have hEe : (fun x => restrictField O (h x)) ⁻¹' S =ᵐ[P] E := eventuallyEqSet_iff.2 hSE
  rw [setIntegral_congr_set hEe, integral_sub (hin2 χ).integrableOn ((hin χ).const_mul c).integrableOn, integral_const_mul, sub_eq_zero] at key
  have hw : ∀ g : Ω → ℂ, ∫ x, ((E.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * g x ∂P = ∫ x in E, g x ∂P := fun g => by
    rw [← integral_indicator₀ hEn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ E <;> simp [hx]
  show ∫ x, ((E.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * (cis (h x χ) * cis (h x (cmTestOn (upU f)))) ∂P =
    c * ∫ x, ((E.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * cis (h x χ) ∂P
  rw [hw, hw, key]

end IGBlueprint.Lib.N79_1Rul.Loc
