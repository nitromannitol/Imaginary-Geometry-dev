import IGBlueprint.Lib.N24_4PhaseExtend
import IGBlueprint.Lib.N24_4PhaseTest

/-! A bounded observation of the past is asymptotically independent
of any phase event. First use linearity, then stationary approximation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem angular_span {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → AddCircle fullTurn} (hg : ∀ i, MeasurePreserving (G i) P circleAngleLaw)
    {A : Set Ω} (hmix : ∀ k : ℤ, Tendsto (fun i => ∫ p in A, fourier k (G i p) ∂P)
      atTop (𝓝 ((P.real A : ℂ) * ∫ x, fourier k x ∂circleAngleLaw)))
    {g : C(AddCircle fullTurn,ℂ)} (hg' : g ∈ Submodule.span ℂ (range (@fourier fullTurn))) :
    Tendsto (fun i => ∫ p in A, g (G i p) ∂P) atTop
      (𝓝 ((P.real A : ℂ) * ∫ x, g x ∂circleAngleLaw)) := by
  have := circleAngleLaw_probability
  have hi (f : C(AddCircle fullTurn,ℂ)) : Integrable f circleAngleLaw :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  induction hg' using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact hmix k
  | zero => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℝ≥0)))
  | add f g _ _ hf hj =>
    have he (i : ℝ≥0) : (∫ p in A, (f+g) (G i p) ∂P) =
        (∫ p in A, f (G i p) ∂P) + (∫ p in A, g (G i p) ∂P) :=
      integral_add ((hg i).integrable_comp_of_integrable (hi f)).integrableOn
        ((hg i).integrable_comp_of_integrable (hi g)).integrableOn
    simp_rw [he]
    simp only [ContinuousMap.add_apply,integral_add (hi f) (hi g),mul_add]
    exact hf.add hj
  | smul c f _ hf =>
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
    rw [mul_left_comm]
    exact hf.const_mul c

theorem angular_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → AddCircle fullTurn} (hg : ∀ i, MeasurePreserving (G i) P circleAngleLaw)
    {A : Set Ω} (hA : MeasurableSet A)
    (hmix : ∀ k : ℤ, Tendsto (fun i => ∫ p in A, fourier k (G i p) ∂P)
      atTop (𝓝 ((P.real A : ℂ) * ∫ x, fourier k x ∂circleAngleLaw)))
    {B : Set (AddCircle fullTurn)} (hB : MeasurableSet B) :
    Tendsto (fun i => P.real (A ∩ G i ⁻¹' B)) atTop (𝓝 (P.real A * circleAngleLaw.real B)) := by
  have := circleAngleLaw_probability
  have hf : Integrable (B.indicator fun _ => (1 : ℂ)) circleAngleLaw :=
    (integrable_const _).indicator hB
  have hh := extend_mix_test A hA hg hf fun ε hε => by
    obtain ⟨g,hg',he⟩ := phase_L1_dense hf hε
    exact ⟨g,g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g),he,angular_span hg hmix hg'⟩
  have he (i : ℝ≥0) :
      (∫ p in A, B.indicator (fun _ => (1 : ℂ)) (G i p) ∂P) =
        (P.real (A ∩ G i ⁻¹' B) : ℂ) := by
    change (∫ p in A, (G i ⁻¹' B).indicator (fun _ => (1 : ℂ)) p ∂P) = _
    rw [integral_indicator ((hg i).measurable hB),Measure.restrict_restrict ((hg i).measurable hB),
      inter_comm,setIntegral_const]
    simp
  simp_rw [he,integral_indicator hB,setIntegral_const] at hh
  simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp hh)

end IGBlueprint.Lib.N24_4
