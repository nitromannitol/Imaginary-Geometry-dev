import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneChar
import IGBlueprint.Lib.N25_3_PinExt

/-! 25.3: cosine estimates for the field and for its local residual. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem frequencies_of_mass_zero {g : Gauge} (hg : g.plane) {W : Window} {φ : Test W}
    (h : IGBlueprint.mass φ = 0) : g.frequencies φ := by
  cases g with
  | absolute => exact absurd hg id
  | constants => exact h
  | turns r => exact ⟨0, by rw [h, mul_zero, Int.cast_zero, mul_zero]⟩

theorem planeCov_smul (t : ℝ) (φ : PlaneTest) :
    planeCov (t • φ) (t • φ) = t ^ 2 * planeCov φ φ := by
  unfold planeCov
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change -Real.log ‖z - w‖ * (t * φ z) * (t * φ w) =
    t ^ 2 * (-Real.log ‖z - w‖ * φ z * φ w)
  ring

theorem re_charGaussian_zero (v : ℝ) : (charGaussian 0 v).re = Real.exp (-(v / 2)) := by
  have e : charGaussian 0 v = ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [e, Complex.ofReal_re]

theorem CosPair {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    (hb : ∀ φ : PlaneTest, ∀ᵐ x ∂P, 0 ≤ greenCov (points (A x)) φ φ ∧
      (IGBlueprint.mass φ = 0 → greenCov (points (A x)) φ φ ≤ planeCov φ φ)) :
    (∀ φ : PlaneTest, IGBlueprint.mass φ = 0 → ∀ t : ℝ,
      1 - t ^ 2 * planeCov φ φ / 2 ≤ ∫ x, Real.cos (t * F x φ) ∂P) ∧
    ∀ φ : PlaneTest, IGBlueprint.mass φ = 0 → ∀ t : ℝ,
      1 - t ^ 2 * planeCov φ φ / 2 ≤ ∫ x, Real.cos (t * (F x - M x) φ) ∂P := by
  have hre : ∀ a : ℝ, (IGBlueprint.cis a).re = Real.cos a := fun a =>
    Complex.exp_ofReal_mul_I_re a
  have hmass : ∀ (t : ℝ) (φ : PlaneTest), IGBlueprint.mass φ = 0 →
      IGBlueprint.mass (t • φ) = 0 := by
    intro t φ h
    rw [N21_2.mass_eq_window, map_smul, ← N21_2.mass_eq_window, h, smul_zero]
  have hcint : ∀ u : Ω → ℝ, Measurable u → Integrable (fun x => IGBlueprint.cis (u x)) P := by
    intro u hu
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((continuous_cis'.measurable).comp hu).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  refine ⟨fun φ h0 t => ?_, fun φ h0 t => ?_⟩
  · have h1 := (PlaneChar hg hm hl).2 (t • φ)
      (frequencies_of_mass_zero hg (hmass t φ h0))
    rw [if_pos (hmass t φ h0), planeCov_smul] at h1
    have h2 := congrArg Complex.re h1
    have hu : Measurable fun x => F x (t • φ) := (measurable_distOn_apply _).comp hm
    have h3 : (∫ x, IGBlueprint.cis (F x (t • φ)) ∂P).re = ∫ x, Real.cos (t * F x φ) ∂P := by
      refine (integral_re (hcint _ hu)).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      change (IGBlueprint.cis (F x (t • φ))).re = Real.cos (t * F x φ)
      rw [hre, map_smul, smul_eq_mul]
    rw [h3, re_charGaussian_zero] at h2
    rw [h2]
    have h4 := Real.add_one_le_exp (-(t ^ 2 * planeCov φ φ / 2))
    linarith
  · have hgreen := hs.2.2.2.2.2.2 (t • φ)
    have hu : Measurable fun x => (F x - M x) (t • φ) :=
      ((measurable_distOn_apply _).comp hm).sub ((measurable_distOn_apply _).comp hM)
    set G := readSigma P (fun x => (A x, g.pin (M x))) with hG
    letI : MeasurableSpace Ω := mΩ
    have hGle : G ≤ mΩ := N21_3.readSigma_le P _
    have h1 : (∫ x, IGBlueprint.cis ((F x - M x) (t • φ)) ∂P) =
        ∫ x, charGaussian 0 (greenCov (points (A x)) (t • φ) (t • φ)) ∂P :=
      (integral_condExp hGle).symm.trans (integral_congr_ae hgreen)
    have hint : Integrable
        (fun x => charGaussian 0 (greenCov (points (A x)) (t • φ) (t • φ))) P :=
      integrable_condExp.congr hgreen
    have h2 := congrArg Complex.re h1
    have h3 : (∫ x, IGBlueprint.cis ((F x - M x) (t • φ)) ∂P).re =
        ∫ x, Real.cos (t * (F x - M x) φ) ∂P := by
      refine (integral_re (hcint _ hu)).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      change (IGBlueprint.cis ((F x - M x) (t • φ))).re = Real.cos (t * (F x - M x) φ)
      rw [hre, map_smul, smul_eq_mul]
    rw [h3] at h2
    rw [h2]
    have h5 : ∀ᵐ x ∂P, 1 - t ^ 2 * planeCov φ φ / 2 ≤
        (charGaussian 0 (greenCov (points (A x)) (t • φ) (t • φ))).re := by
      filter_upwards [hb (t • φ)] with x hx
      have h6 := hx.2 (hmass t φ h0)
      rw [planeCov_smul] at h6
      have h6' : greenCov (points (A x)) (t • ⇑φ) (t • ⇑φ) ≤ t ^ 2 * planeCov φ φ := h6
      rw [re_charGaussian_zero]
      have h4 := Real.add_one_le_exp
        (-(greenCov (points (A x)) (t • ⇑φ) (t • ⇑φ) / 2))
      linarith
    have h7 := integral_mono_ae (integrable_const _) hint.re h5
    rw [integral_const, probReal_univ, one_smul] at h7
    exact h7.trans_eq (integral_re hint)

end IGBlueprint.Lib.N25_3
