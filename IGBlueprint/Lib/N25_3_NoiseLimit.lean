import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_TiltMean
import IGBlueprint.Lib.N25_3_FreeLimit

/-! 25.3: the residual limit has the invisible Gaussian factor on every recorded event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem NoiseLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {O : Window} (ho : (points O).Nonempty) {B : Set Window} (hB : MeasurableSet B)
    {ξ : ℕ → TestC0} {s : ℝ} (hs0 : 0 ≤ s) {k : ℕ → ℕ} (hk : StrictMono k)
    (hb : ∀ φ : PlaneTest, ∀ᵐ x ∂P, 0 ≤ greenCov (points (A x)) φ φ ∧
      (IGBlueprint.mass φ = 0 → greenCov (points (A x)) φ φ ≤ planeCov φ φ))
    (hlm : ∀ θ : PlaneTest, tsupport θ ⊆ points O → ∀ t : ℝ,
      ∀ᵐ x ∂P, A x ∈ B →
        Tendsto (fun n => greenCov (points (A x)) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ))
          atTop (𝓝 (t ^ 2 * s + greenCov (points (A x)) θ θ)))
    {Y : Ω → ℝ} (hy : Measurable Y)
    (hY : ∀ᵐ x ∂P, Tendsto (fun n => (F x - M x) (ξ (k n)).1) atTop (𝓝 (Y x))) :
    ∀ S : Set Ω, MeasurableSet[(readSigma P (fun x => (A x, g.pin (M x))))] S →
      ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (t * Y x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) *
          ∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (F x θ) ∂P := by
  intro S hS θ hθ hp t
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  set L : Ω → Window × Fld ⊤ := fun x => (A x, g.pin (M x)) with hL
  have hLm : Measurable L := ha.prodMk ((N25_2Pin.measurable_pin htop hg).comp hM)
  set D := S ∩ (A ⁻¹' B) with hD
  have hDJ : MeasurableSet[readSigma P L] D :=
    MeasurableSet.inter (m := readSigma P L) hS
      (N30_2ReadIndependence.measurable_readSigma hLm (measurable_fst hB))
  have hDm : MeasurableSet D := N30_2ReadIndependence.readSigma_le_ambient L _ hDJ
  set φ : ℕ → PlaneTest := fun n => t • (ξ (k n)).1 + θ with hφ
  have hev : ∀ ψ : PlaneTest, Measurable fun x => F x ψ := fun ψ =>
    (measurable_distOn_apply ψ).comp hm
  have hevM : ∀ ψ : PlaneTest, Measurable fun x => M x ψ := fun ψ =>
    (measurable_distOn_apply ψ).comp hM
  have htilt : ∀ ψ : PlaneTest, (∫ x in D, IGBlueprint.cis ((F x - M x) ψ + M x θ) ∂P) =
      ∫ x in D, IGBlueprint.cis (M x θ) * charGaussian 0 (greenCov (points (A x)) ψ ψ) ∂P :=
    fun ψ => TiltMean hg hm hl ha hM hs hDJ hp ψ
  have hL1 : Tendsto (fun n => ∫ x in D, IGBlueprint.cis ((F x - M x) (φ n) + M x θ) ∂P) atTop
      (𝓝 (∫ x in D, IGBlueprint.cis (t * Y x + F x θ) ∂P)) := by
    refine tendsto_integral_cis (fun n => ((hev (φ n)).sub (hevM (φ n))).add (hevM θ)) ?_
    filter_upwards [ae_restrict_of_ae hY] with x hx
    refine ((hx.const_mul t).add_const (F x θ)).congr fun n => ?_
    change t * (F x - M x) (ξ (k n)).1 + F x θ =
      (F x - M x) (t • (ξ (k n)).1 + θ) + M x θ
    rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.sub_apply (F x) (M x) θ]
    ring
  set c : ℂ := (Real.exp (-(t ^ 2 * s) / 2) : ℂ) with hc
  have hR : Tendsto (fun n => ∫ x in D, IGBlueprint.cis (M x θ) *
        charGaussian 0 (greenCov (points (A x)) (φ n) (φ n)) ∂P) atTop
      (𝓝 (∫ x in D, c * (IGBlueprint.cis (M x θ) *
        charGaussian 0 (greenCov (points (A x)) θ θ)) ∂P)) := by
    have hcM : Measurable fun x => IGBlueprint.cis (M x θ) :=
      (continuous_cis'.measurable).comp (hevM θ)
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ae_restrict_of_ae ?_) ?_
    · have hint : Integrable
          (fun x => charGaussian 0 (greenCov (points (A x)) (φ n) (φ n))) P :=
        integrable_condExp.congr (hs.2.2.2.2.2.2 (φ n))
      exact hcM.aestronglyMeasurable.mul hint.aestronglyMeasurable.restrict
    · filter_upwards [hb (φ n)] with x hx
      rw [norm_mul, show ‖IGBlueprint.cis (M x θ)‖ = 1 from
        Complex.norm_exp_ofReal_mul_I _, one_mul]
      have e : charGaussian 0 (greenCov (points (A x)) (φ n) (φ n)) =
          ((Real.exp (-(greenCov (points (A x)) (φ n) (φ n) / 2)) : ℝ) : ℂ) := by
        unfold charGaussian
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith [hx.1])
    · filter_upwards [ae_restrict_of_ae (hlm θ hθ t), ae_restrict_mem hDm] with x hx hxD
      have h1 := (hx hxD.2).comp hk.tendsto_atTop
      have hcont : Continuous fun v : ℝ => charGaussian 0 v := by
        unfold charGaussian; fun_prop
      have h2 := ((hcont.tendsto _).comp h1).const_mul (IGBlueprint.cis (M x θ))
      rw [charGaussian_add_var] at h2
      have e : c * (IGBlueprint.cis (M x θ) * charGaussian 0 (greenCov (points (A x)) θ θ)) =
          IGBlueprint.cis (M x θ) * ((Real.exp (-(t ^ 2 * s) / 2) : ℂ) *
            charGaussian 0 (greenCov (points (A x)) θ θ)) := by
        rw [hc]; ring
      rw [e]
      exact h2
  have h1 := tendsto_nhds_unique (hL1.congr fun n => htilt (φ n)) hR
  rw [h1, integral_const_mul, ← htilt θ]
  refine congrArg (c * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
  change IGBlueprint.cis ((F x - M x) θ + M x θ) = IGBlueprint.cis (F x θ)
  rw [ContinuousLinearMap.sub_apply (F x) (M x) θ, sub_add_cancel]

end IGBlueprint.Lib.N25_3
