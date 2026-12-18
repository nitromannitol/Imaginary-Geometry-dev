import IGBlueprint.Lib.N30_2PlateAnnulusLimit
import IGBlueprint.Lib.N30_2CommonSeedLimit

/-! The fixed positive-stub common-seed analytic argument for proper
absolute fields. The two individual conditional kernels, geometric
zero-index means, and carried plateau increments give recovery of the
actual relative integer from the geometric record alone. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open IGBlueprint QuantumZipper LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CommonSeedAnalytic

open N30_2AnnulusSequence N30_2PlateAnnulusLimit N30_2VarianceMoment N30_2CommonSeedLimit

/-- Given both genuine individual Gaussian kernels and their proper
plateau shift formulas on the included fixed positive stubs, the
geometric record recovers their actual relative mark. The geometry
input requires each stub to contain its common seed and reach the
fixed radius. -/
theorem recovers_relative_mark_of_stubs {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {R : Ω → X} (hR : AEMeasurable R P) {p : ℝ} (hp : 0 < p) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hB : closedBall z r ⊆ U) {h : Ω → Fld U} (hh : AEMeasurable h P)
    {M₁ M₂ : Ω → Fld U} (hM₁ : AEMeasurable M₁ P) (hM₂ : AEMeasurable M₂ P)
    {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    {A₁ A₂ : Ω → Window} {K₁ K₂ : Ω → Set ℂ} {g₁ g₂ : Ω → zsSub U} {k₁ k₂ : Ω → ℤ}
    (hgeo₁ : ∀ᵐ ω ∂P, points (A₁ ω) = points U \ K₁ ω ∧ IsCompact (K₁ ω) ∧ IsPreconnected (K₁ ω) ∧ z ∈ K₁ ω ∧
      (∃ w ∈ K₁ ω, r ≤ dist w z) ∧ plateau (K₁ ω) U (g₁ ω).1 1)
    (hgeo₂ : ∀ᵐ ω ∂P, points (A₂ ω) = points U \ K₂ ω ∧ IsCompact (K₂ ω) ∧ IsPreconnected (K₂ ω) ∧ z ∈ K₂ ω ∧
      (∃ w ∈ K₂ ω, r ≤ dist w z) ∧ plateau (K₂ ω) U (g₂ ω).1 1)
    (hc₁ : letI := mΩ; GreenGiven P G₁ (fun ω => h ω-M₁ ω) (fun _ => 0) (points ∘ A₁))
    (hc₂ : letI := mΩ; GreenGiven P G₂ (fun ω => h ω-M₂ ω) (fun _ => 0) (points ∘ A₂))
    {m₁ m₂ : X → Fld U} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hshift₁ : ∀ᵐ ω ∂P, M₁ ω = m₁ (R ω) + (p*(k₁ ω:ℝ)) • plateU U (K₁ ω) (g₁ ω).1)
    (hshift₂ : ∀ᵐ ω ∂P, M₂ ω = m₂ (R ω) + (p*(k₂ ω:ℝ)) • plateU U (K₂ ω) (g₂ ω).1) :
    letI := mΩ; Recovers P R (fun ω => k₁ ω-k₂ ω) := by
  letI := mΩ
  obtain ⟨φ,hφS,_,hφM,hφV⟩ := exists_annulus_test_sequence hU z hr hB
  have hinput {A : Ω → Window} {K : Ω → Set ℂ} {g : Ω → zsSub U}
      (hgeo : ∀ᵐ ω ∂P, points (A ω) = points U \ K ω ∧ IsCompact (K ω) ∧ IsPreconnected (K ω) ∧ z ∈ K ω ∧
        (∃ w ∈ K ω, r ≤ dist w z) ∧ plateau (K ω) U (g ω).1 1)
      {M : Ω → Fld U} (hM : AEMeasurable M P) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
      (hc : letI := mΩ; GreenGiven P G (fun ω => h ω-M ω) (fun _ => 0) (points ∘ A)) :
      letI := mΩ; TendstoInMeasure P (fun n ω => (h ω-M ω) (φ n)) atTop (fun _ => 0) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n => plateU U (K ω) (g ω).1 (φ n)) atTop (𝓝 1)) := by
    letI := mΩ
    have hA : ∀ᵐ ω ∂P, A ω ≤ U := hgeo.mono fun ω hω => by
      change points (A ω) ⊆ points U
      rw [hω.1]
      exact sdiff_subset
    have hv (n : ℕ) : ∀ᵐ ω ∂P, greenCov (points (A ω)) (φ n) (φ n) ≤ annulusVarianceBound n := by
      filter_upwards [hgeo,hA] with ω ⟨he,hcomp,hcon,hz,hex,hg⟩ hAU
      have hKA : K ω ⊆ (A ω : Set ℂ)ᶜ := fun w hw hAw => by
        change w ∈ points (A ω) at hAw
        rw [he] at hAw
        exact hAw.2 hw
      exact hφV n (A ω) hAU (K ω) hKA hcon hz hex
    have hYm (n : ℕ) : AEMeasurable (fun ω => (h ω-M ω) (φ n)) P :=
      ((measurable_distOn_apply (φ n)).comp_aemeasurable hh).sub ((measurable_distOn_apply (φ n)).comp_aemeasurable hM)
    have hmoment (n : ℕ) := residual_sqMoment_le hU hG hA hc (φ n) (hYm n) (hv n)
    refine ⟨tendstoInMeasure_zero_of_sqMoment hYm tendsto_annulusVarianceBound (fun n => (hmoment n).1) (fun n => (hmoment n).2),?_⟩
    have hvall := ae_all_iff.2 hv
    filter_upwards [hgeo,hvall] with ω ⟨he,hcomp,_,hz,_,hg⟩ hvar
    exact tendsto_plateU_annulus hUne hU hcomp.isClosed hz (g ω) hg hφS hφM (fun n => by rw [← he]; exact hvar n)
  obtain ⟨hy₁,hu₁⟩ := hinput hgeo₁ hM₁ hG₁ hc₁
  obtain ⟨hy₂,hu₂⟩ := hinput hgeo₂ hM₂ hG₂ hc₂
  let F (n : ℕ) (s : X) := m₂ s (φ n) - m₁ s (φ n)
  have hF (n : ℕ) : Measurable (F n) := ((measurable_distOn_apply (φ n)).comp hm₂).sub ((measurable_distOn_apply (φ n)).comp hm₁)
  refine recovers_relative_integer hR hp hy₁ hy₂ hu₁ hu₂ hF (fun n => ?_)
  filter_upwards [hshift₁,hshift₂] with ω h₁ h₂
  change m₂ (R ω) (φ n)-m₁ (R ω) (φ n) = (h ω-M₁ ω) (φ n)-(h ω-M₂ ω) (φ n)+
    p*(k₁ ω:ℝ)*plateU U (K₁ ω) (g₁ ω).1 (φ n)-p*(k₂ ω:ℝ)*plateU U (K₂ ω) (g₂ ω).1 (φ n)
  rw [h₁,h₂]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end IGBlueprint.Lib.N30_2CommonSeedAnalytic
