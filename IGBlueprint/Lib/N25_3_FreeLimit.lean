import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneChar
import IGBlueprint.Lib.N25_3_CosPair
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-! 25.3: the invisible limit is Gaussian and independent of the local characters. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem frequencies_of_mass {g : Gauge} (hg : g.plane) {V W : Window} {φ : Test V} {ψ : Test W}
    (h : IGBlueprint.mass ψ = IGBlueprint.mass φ) (hp : g.frequencies φ) : g.frequencies ψ := by
  cases g with
  | absolute => exact absurd hg id
  | constants =>
    change IGBlueprint.mass ψ = 0
    rw [h]; exact hp
  | turns r =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨n, by rw [h]; exact hn⟩

theorem mass_smul_add {χ θ : PlaneTest} (h0 : IGBlueprint.mass χ = 0) (t : ℝ) :
    IGBlueprint.mass (t • χ + θ) = IGBlueprint.mass θ := by
  rw [N21_2.mass_eq_window, map_add, map_smul, ← N21_2.mass_eq_window,
    ← N21_2.mass_eq_window, h0, smul_zero, zero_add]

theorem tendsto_integral_cis {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ} (hu : ∀ n, Measurable (u n))
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, IGBlueprint.cis (u n x) ∂μ) atTop
      (𝓝 (∫ x, IGBlueprint.cis (v x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((continuous_cis'.measurable).comp (hu n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le) ?_
  filter_upwards [h] with x hx
  exact (continuous_cis'.tendsto _).comp hx

theorem charGaussian_add_var (a c : ℝ) :
    charGaussian 0 (a + c) = (Real.exp (-a / 2) : ℂ) * charGaussian 0 c := by
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem FreeLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {O : Window} (ho : (points O).Nonempty) {ξ : ℕ → TestC0}
    {s : ℝ} (hs0 : 0 ≤ s) {k : ℕ → ℕ} (hk : StrictMono k) {Z : Ω → ℝ} (hz : Measurable Z)
    (hZ : ∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x)))
    (hu : ∀ (θ : PlaneTest), tsupport θ ⊆ points O → ∀ t : ℝ, IGBlueprint.mass θ = 0 →
      Tendsto (fun n => planeCov (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)) atTop
        (𝓝 (t ^ 2 * s + planeCov θ θ))) :
    (P.map Z = gaussianReal 0 s.toNNReal) ∧
    ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x, IGBlueprint.cis (t * Z x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) * ∫ x, IGBlueprint.cis (F x θ) ∂P := by
  have hev : ∀ φ : PlaneTest, Measurable fun x => F x φ := fun φ =>
    (measurable_distOn_apply φ).comp hm
  have part2 : ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x, IGBlueprint.cis (t * Z x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) * ∫ x, IGBlueprint.cis (F x θ) ∂P := by
    intro θ hθ hp t
    set φ : ℕ → PlaneTest := fun n => t • (ξ (k n)).1 + θ with hφ
    have hmass : ∀ n, IGBlueprint.mass (φ n) = IGBlueprint.mass θ := fun n =>
      mass_smul_add (show IGBlueprint.mass (ξ (k n)).1 = 0 from (ξ (k n)).2) t
    have hch : ∀ n, (∫ x, IGBlueprint.cis (F x (φ n)) ∂P) =
        (if IGBlueprint.mass θ = 0 then charGaussian 0 (planeCov (φ n) (φ n)) else 0) := by
      intro n
      have h := (PlaneChar hg hm hl).2 (φ n) (frequencies_of_mass hg (hmass n) hp)
      rwa [hmass n] at h
    have hlim : Tendsto (fun n => ∫ x, IGBlueprint.cis (F x (φ n)) ∂P) atTop
        (𝓝 (∫ x, IGBlueprint.cis (t * Z x + F x θ) ∂P)) := by
      refine tendsto_integral_cis (fun n => hev _) ?_
      filter_upwards [hZ] with x hx
      refine ((hx.const_mul t).add_const (F x θ)).congr fun n => ?_
      change t * F x (ξ (k n)).1 + F x θ = F x (t • (ξ (k n)).1 + θ)
      rw [map_add, map_smul, smul_eq_mul]
    have hθch := (PlaneChar hg hm hl).2 θ hp
    by_cases h0 : IGBlueprint.mass θ = 0
    · have h1 : Tendsto (fun n => ∫ x, IGBlueprint.cis (F x (φ n)) ∂P) atTop
          (𝓝 (charGaussian 0 (t ^ 2 * s + planeCov θ θ))) := by
        have hc : Continuous fun v : ℝ => charGaussian 0 v := by
          unfold charGaussian; fun_prop
        have h2 := (hc.tendsto _).comp ((hu θ hθ t h0).comp hk.tendsto_atTop)
        refine h2.congr fun n => ?_
        rw [hch n, if_pos h0]
        rfl
      rw [tendsto_nhds_unique hlim h1, hθch, if_pos h0, charGaussian_add_var]
    · have h1 : Tendsto (fun n => ∫ x, IGBlueprint.cis (F x (φ n)) ∂P) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => ?_
        rw [hch n, if_neg h0]
      rw [tendsto_nhds_unique hlim h1, hθch, if_neg h0, mul_zero]
  refine ⟨?_, part2⟩
  refine N21_2.gaussian_of_rational_chars hz 0 s hs0 fun q => ?_
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) ⊆ points O := by
    have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _
  have hm0 : IGBlueprint.mass (0 : PlaneTest) = 0 := by
    rw [N21_2.mass_eq_window, map_zero]
  have h := part2 h0 (frequencies_of_mass_zero hg hm0) q
  have e : ∀ x, F x (0 : PlaneTest) = 0 := fun x => map_zero (F x)
  simp only [e, add_zero] at h
  have h1 : (∫ _ : Ω, IGBlueprint.cis 0 ∂P) = 1 := by
    simp [IGBlueprint.cis]
  rw [h1, mul_one] at h
  change (∫ x, IGBlueprint.cis ((q : ℝ) * Z x) ∂P) = _
  rw [h]
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N25_3
