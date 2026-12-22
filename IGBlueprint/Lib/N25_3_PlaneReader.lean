import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_ProfileChar
import IGBlueprint.Lib.N25_3_PinReal

/-! 25.3: the conditional probability of the event is a local reading. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PlaneReader {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {D : Ω₀ → Window} (hd : AEMeasurable D Q)
    (he : P.map A = Q.map D) (had : ∀ᵐ x ∂Q, ZBAdmissible (D x)) {O : Window}
    (ho : (points O).Nonempty) {B : Set Window} (hB : MeasurableSet B)
    (hcover : ∀ W ∈ B, (Set.univ : Set ℂ) ⊆ points W ∪ points O) :
    ∃ p : Fld O → ℝ, Measurable p ∧ Integrable (p ∘ (g.localize O ∘ F)) P ∧
      ∀ T : Set (Fld ⊤), MeasurableSet T →
        (∫ x in F ⁻¹' T, p (g.localize O (F x)) ∂P) =
          ∫ x in F ⁻¹' T, (A ⁻¹' B).indicator (1 : Ω → ℝ) x ∂P := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hres : Measurable fun x => restrictField O (F x) :=
    (N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top)).comp hm
  set L : Ω → Fld O := g.localize O ∘ F with hL
  have hLm : Measurable L := (N25_2Pin.measurable_pin ho hg).comp hres
  have hσ : observed L ≤ mΩ := hLm.comap_le
  set E := A ⁻¹' B with hE
  have hEm : MeasurableSet E := ha hB
  set Y : Ω → ℝ := E.indicator (1 : Ω → ℝ) with hY
  have hYm : Measurable Y := (measurable_const (a := (1 : ℝ))).indicator hEm
  have hYi : Integrable Y P := (integrable_const (1 : ℝ)).indicator hEm
  set q : Ω → ℝ := P[Y|observed L] with hq
  have hqσ : Measurable[observed L] q := stronglyMeasurable_condExp.measurable
  have hqm : Measurable q := hqσ.mono hσ le_rfl
  have hqi : Integrable q P := integrable_condExp
  have hq1 : ∀ᵐ x ∂P, ‖q x‖ ≤ 1 := by
    have h0 : 0 ≤ᵐ[P] q := condExp_nonneg (ae_of_all _ fun x =>
      indicator_nonneg (fun _ _ => zero_le_one) x)
    have h1 : q ≤ᵐ[P] P[fun _ => (1 : ℝ)|observed L] :=
      condExp_mono hYi (integrable_const _) (ae_of_all _ fun x =>
        indicator_le_self' (fun _ _ => zero_le_one) x)
    rw [condExp_const hσ (1 : ℝ)] at h1
    filter_upwards [h0, h1] with x a b
    rw [Real.norm_of_nonneg a]
    exact b
  obtain ⟨p, hpm, hpq⟩ := hqσ.exists_eq_measurable_comp
  set u : Ω → ℝ := fun x => Y x - q x with hu
  have hcis : ∀ φ : PlaneTest, AEStronglyMeasurable (fun x => IGBlueprint.cis (F x φ)) P :=
    fun φ => ((continuous_cis'.measurable).comp
      ((measurable_distOn_apply φ).comp hm)).aestronglyMeasurable
  have hprod : ∀ (w : Ω → ℝ), Integrable w P → ∀ φ : PlaneTest,
      Integrable (fun x => (w x : ℂ) * IGBlueprint.cis (F x φ)) P := by
    intro w hw φ
    refine Integrable.mono' hw.norm
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable).mul (hcis φ))
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, show ‖IGBlueprint.cis (F x φ)‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _, mul_one, Complex.norm_real]
  have hc : ∀ φ : Test ⊤, g.frequencies φ →
      ∫ x, (u x : ℂ) * IGBlueprint.cis (F x φ) ∂P = 0 := by
    intro φ hφ
    have h1 := ProfileChar hg hm hl ha hM hs hd he had ho hB hcover hqσ hq1
      Filter.EventuallyEq.rfl hφ
    have e : (fun x => (u x : ℂ) * IGBlueprint.cis (F x φ)) =
        fun x => (Y x : ℂ) * IGBlueprint.cis (F x φ) - (q x : ℂ) * IGBlueprint.cis (F x φ) := by
      funext x
      simp only [hu, Complex.ofReal_sub]
      ring
    have e2 : (∫ x, (Y x : ℂ) * IGBlueprint.cis (F x φ) ∂P) =
        ∫ x in E, IGBlueprint.cis (F x φ) ∂P := by
      rw [← integral_indicator hEm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ E
      · simp [hY, hx]
      · simp [hY, hx]
    rw [e, integral_sub (hprod Y hYi φ) (hprod q hqi φ), e2, h1, sub_self]
  have hmain : ∀ T : Set (Fld ⊤), MeasurableSet T →
      ∫ x in (g.pin ∘ F) ⁻¹' T, u x ∂P = 0 := fun T hT =>
    PinReal hg htop hm (hYm.sub hqm) (hYi.sub hqi) hc hT
  refine ⟨p, hpm, hpq ▸ hqi, fun T hT => ?_⟩
  have hfix := (PlaneChar hg hm hl).1
  have hsets : ((g.pin ∘ F) ⁻¹' T : Set Ω) =ᵐ[P] (F ⁻¹' T : Set Ω) := by
    filter_upwards [hfix] with x hx
    exact propext (by
      change g.pin (F x) ∈ T ↔ F x ∈ T
      rw [hx])
  have h1 := hmain T hT
  rw [setIntegral_congr_set hsets] at h1
  change (∫ x in F ⁻¹' T, u x ∂P) = 0 at h1
  rw [hu, integral_sub hYi.restrict hqi.restrict, sub_eq_zero] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change p (L x) = q x
  exact (congrFun hpq x).symm

end IGBlueprint.Lib.N25_3
