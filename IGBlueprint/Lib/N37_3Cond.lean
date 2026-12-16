import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N37_3Active
import InteractingSLE.GFF.PushforwardLaw

/-!
# Node 37.3, Core part 2, item 3: the active field given the past

Leo's `Chart.condExp_cexp_pullField_random_of_subset` (`GFF/PushforwardLaw`) passes a frozen
conditional characteristic functional on the tests supported off the hull, through a random
conformal chart, to every test on `H`. For the Loewner chart `lchart W s` of a random stage the
active field is that pullback plus the past-measurable log-derivative term (`active_apply`), so:

* `condExp_phase_mul`: a past-measurable phase `exp(i L)` comes out of the conditional expectation
  (no integrability hypothesis; both sides vanish when the other factor is not integrable);
* **`condExp_cexp_active`**: given the frozen form with a mean distribution `M ω` that is
  `∫ m ω · φ` on the tests supported off the hull, the conditional characteristic function of
  `active(h)(φ)` is `exp(i (∫ (m ω ∘ unzip) φ + ∫ χ_q Im log g' ∘ unzip · φ) − ½ ‖φ‖²_H)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE (Chart upperHalfPlaneOpens)
open LQGMetric (TestOn DistOn)
open QuantumZipper (zeroGFFTestCov)

namespace IGBlueprint.Lib.N37_3

variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **A past-measurable phase comes out of the conditional expectation.** -/
theorem condExp_phase_mul (h𝒢 : 𝒢 ≤ mΩ) {L : Ω → ℝ} (hL : Measurable[𝒢] L) (g : Ω → ℂ) :
    P[fun ω => Complex.exp (Complex.I * (L ω : ℂ)) * g ω | 𝒢] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * (L ω : ℂ)) * P[g | 𝒢] ω := by
  set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * (L ω : ℂ)) with hfdef
  have hfm𝒢 : Measurable[𝒢] f :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hL))
  have hfm : Measurable f := hfm𝒢.mono h𝒢 le_rfl
  have hnorm : ∀ ω, ‖f ω‖ = 1 := fun ω => by
    rw [hfdef, Complex.norm_exp]
    simp
  by_cases hg : Integrable g P
  · have hfg : Integrable (fun ω => f ω * g ω) P :=
      hg.bdd_mul hfm.aestronglyMeasurable (Eventually.of_forall fun ω => (hnorm ω).le)
    exact condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      (hfm𝒢.stronglyMeasurable.aestronglyMeasurable) hfg hg
  · have hfg : ¬ Integrable (fun ω => f ω * g ω) P := by
      intro hi
      apply hg
      have hc : Integrable (fun ω => (starRingEnd ℂ) (f ω) * (f ω * g ω)) P :=
        hi.bdd_mul (Complex.continuous_conj.measurable.comp hfm).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Complex.norm_conj, hnorm ω])
      refine hc.congr (Eventually.of_forall fun ω => ?_)
      show (starRingEnd ℂ) (f ω) * (f ω * g ω) = g ω
      rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm ω]
      simp
    rw [condExp_of_not_integrable hfg, condExp_of_not_integrable hg]
    exact Eventually.of_forall fun ω => by simp

/-- **Item 3: the conditional characteristic function of the active field at a random time.** -/
theorem condExp_cexp_active [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {A : Ω → Stage} {s : Ω → NNReal}
    (hW : ∀ ω, Continuous (A ω).toDrive.realDriver) (hW0 : ∀ ω, (A ω).toDrive.realDriver 0 = 0)
    (hdom : ∀ z, MeasurableSet[𝒢] {ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom})
    (hfwd : ∀ z, Measurable[𝒢] ({ω | z ∈ (lchart (A ω).toDrive.realDriver (s ω)).dom}.indicator
      fun ω => (lchart (A ω).toDrive.realDriver (s ω)).1 z))
    {h M : Ω → DistOn upperHalfPlaneOpens} (hh : Measurable h)
    (hcond : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
      tsupport φ ⊆ (lchart (A ω).toDrive.realDriver (s ω)).dom →
      P[fun ω => Complex.exp (Complex.I * (h ω φ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * (M ω φ : ℂ) - (((1 / 2 : ℝ) *
          zeroGFFTestCov ((lchart (A ω).toDrive.realDriver (s ω)).dom : Set ℂ) φ φ : ℝ) : ℂ)))
    {m : Ω → ℂ → ℝ}
    (hM : ∀ ω, ∀ φ : TestOn upperHalfPlaneOpens,
      tsupport φ ⊆ (lchart (A ω).toDrive.realDriver (s ω)).dom → M ω φ = ∫ z, m ω z * φ z)
    (q : ℝ) (φ : HTest)
    (hL : Measurable[𝒢] fun ω =>
      ∫ w, chi q * logTerm (A ω).toDrive.realDriver (s ω) w * φ w) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active q (h ω) (s ω) φ : ℂ)) | 𝒢] =ᵐ[P]
      fun ω => Complex.exp (Complex.I *
        ((∫ w, m ω ((lchart (A ω).toDrive.realDriver (s ω)).2.1 w) * φ w) +
          ∫ w, chi q * logTerm (A ω).toDrive.realDriver (s ω) w * φ w : ℝ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) := by
  have hc := fun ω => isConformal_lchart (hW ω) (hW0 ω) (s ω).2
  set L : Ω → ℝ := fun ω => ∫ w, chi q * logTerm (A ω).toDrive.realDriver (s ω) w * φ w
    with hLdef
  have key := Chart.condExp_cexp_pullField_random_of_subset (P := P) h𝒢 hc hdom hfwd hh hcond φ
  have e1 : (fun ω => Complex.exp (Complex.I * ((A ω).active q (h ω) (s ω) φ : ℂ))) =
      fun ω => Complex.exp (Complex.I * (L ω : ℂ)) *
        Complex.exp (Complex.I * (Chart.pullField (hc ω) (h ω) φ : ℂ)) := by
    funext ω
    rw [← Complex.exp_add, active_apply (A ω) (hW ω) (hW0 ω), Chart.pullField_apply]
    congr 1
    push_cast
    ring
  rw [e1]
  refine (condExp_phase_mul h𝒢 hL _).trans ?_
  filter_upwards [key] with ω hω
  rw [hω, ← Complex.exp_add, Chart.pullField_apply_of_eq_integral (hc ω) (hM ω) φ]
  simp only [hLdef]
  congr 1
  push_cast
  ring_nf
  rfl

end IGBlueprint.Lib.N37_3
