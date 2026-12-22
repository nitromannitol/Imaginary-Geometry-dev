import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinCharacter
import IGBlueprint.Lib.N25_3_CosPair
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: the conditional characteristic identity with a tilted recorded mean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem TiltMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {S : Set Ω} (hS : MeasurableSet[(readSigma P (fun x => (A x, g.pin (M x))))] S)
    {θ : PlaneTest} (hp : g.frequencies θ) (φ : PlaneTest) :
    (∫ x in S, IGBlueprint.cis ((F x - M x) φ + M x θ) ∂P) =
      ∫ x in S, IGBlueprint.cis (M x θ) *
        charGaussian 0 (greenCov (points (A x)) φ φ) ∂P := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  set L : Ω → Window × Fld ⊤ := fun x => (A x, g.pin (M x)) with hL
  have hLm : Measurable L := ha.prodMk ((N25_2Pin.measurable_pin htop hg).comp hM)
  set J := readSigma P L with hJ
  letI : MeasurableSpace Ω := mΩ
  have hJle : J ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient L
  set u : Ω → ℂ := fun x => IGBlueprint.cis (M x θ) with hu
  set v : Ω → ℂ := fun x => IGBlueprint.cis ((F x - M x) φ) with hv
  have hum : Measurable[J] u := by
    have e : u = (fun p : Window × Fld ⊤ => IGBlueprint.cis (p.2 θ)) ∘ L := by
      funext x
      exact ((PinCharacter hg htop hp (M x)).1).symm
    rw [e]
    exact ((continuous_cis'.measurable).comp
      ((measurable_distOn_apply θ).comp measurable_snd)).comp
      (N30_2ReadIndependence.measurable_readSigma hLm)
  have hvm : Measurable v := (continuous_cis'.measurable).comp
    (((measurable_distOn_apply φ).comp hm).sub ((measurable_distOn_apply φ).comp hM))
  have hvi : Integrable v P := Integrable.mono' (integrable_const (1 : ℝ))
    hvm.aestronglyMeasurable (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have huvi : Integrable (fun x => u x * v x) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((hum.mono hJle le_rfl).aestronglyMeasurable).mul hvm.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, show ‖u x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      show ‖v x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  have e1 : (fun x => IGBlueprint.cis ((F x - M x) φ + M x θ)) = fun x => u x * v x := by
    funext x
    rw [cis_add', mul_comm]
  have hpull : P[fun x => u x * v x|J] =ᵐ[P] fun x => u x * (P[v|J]) x :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hum.stronglyMeasurable huvi hvi
  have hgreen := hs.2.2.2.2.2.2 φ
  rw [e1, ← setIntegral_condExp hJle huvi hS]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hpull, hgreen] with x h1 h2
  rw [h1]
  exact congrArg (u x * ·) h2

end IGBlueprint.Lib.N25_3
