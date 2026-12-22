import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_AnchorBall
import IGBlueprint.Lib.N25_3_GermApprox
import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N21_2WindowUnique

/-! 25.3: the part of a test variable which is invisible on the observed window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem InvisibleSequence {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Fld ⊤} (hf : IsNormalizedWPGFF f P) {O : Window} (ho : (points O).Nonempty) (ψ : PlaneTest) :
    ∃ (ξ : ℕ → TestC0) (X : Lp ℝ 2 P),
      X ∈ gaussSpace (pairProc f) (memLp_pair hf.1) ∧
      (∀ u ∈ germSpan hf.1 (points O), ⟪u, X⟫ = (0 : ℝ)) ∧
      (∀ n, tsupport (ψ - (ξ n).1) ⊆ points O) ∧
      Tendsto (fun n => (memLp_pair hf.1 (ξ n)).toLp (pairProc f (ξ n))) atTop (𝓝 X) := by
  obtain ⟨V, ε, α, _, _, _, hα, _, hαn, hnO⟩ := AnchorBall ho
  have hαO : tsupport (α : ℂ → ℝ) ⊆ points O := hαn.trans hnO
  set δ : PlaneTest := ψ - IGBlueprint.mass ψ • α with hδ
  have hδ0 : IGBlueprint.mass δ = 0 := by
    rw [hδ, N21_2.mass_sub_smul, hα, mul_one, sub_self]
  set δ0 : TestC0 := ⟨δ, hδ0⟩ with hδ0def
  set D : Lp ℝ 2 P := (memLp_pair hf.1 δ0).toLp (pairProc f δ0) with hD
  set G := germSpan hf.1 (points O) with hG
  have hGc : IsClosed (G : Set (Lp ℝ 2 P)) := by
    rw [hG]; exact Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace G := hGc.completeSpace_coe
  set Z := G.starProjection D with hZ
  have hZG : Z ∈ germSpan hf.1 (points O) := G.starProjection_apply_mem D
  obtain ⟨β, hβs, hβt⟩ := GermApprox hf hZG
  have hξ : ∀ n, IGBlueprint.mass (δ - (β n).1 : PlaneTest) = 0 := by
    intro n
    have h1 := N21_2.mass_sub_smul δ (β n).1 1
    rw [one_smul, hδ0, one_mul] at h1
    rw [h1, zero_sub, neg_eq_zero]
    exact (β n).2
  refine ⟨fun n => ⟨δ - (β n).1, hξ n⟩, D - Z, ?_, fun u hu => ?_, fun n => ?_, ?_⟩
  · exact sub_mem (toLp_mem_gaussSpace (memLp_pair hf.1) δ0)
      (germSpan_le_gaussSpace hf.1 _ hZG)
  · exact G.sub_starProjection_mem_orthogonal D u hu
  · have e : ψ - (δ - (β n).1 : PlaneTest) = IGBlueprint.mass ψ • α + (β n).1 := by
      rw [hδ]; abel
    change tsupport ((ψ - (δ - (β n).1 : PlaneTest) : PlaneTest) : ℂ → ℝ) ⊆ points O
    rw [e]
    have h1 : tsupport ((IGBlueprint.mass ψ • α + (β n).1 : PlaneTest) : ℂ → ℝ) ⊆
        tsupport (α : ℂ → ℝ) ∪ tsupport ((β n).1 : ℂ → ℝ) := by
      refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
      by_contra hcon
      rw [mem_union, not_or] at hcon
      apply hx
      change IGBlueprint.mass ψ * α x + ((β n).1 : ℂ → ℝ) x = 0
      rw [image_eq_zero_of_notMem_tsupport hcon.1, image_eq_zero_of_notMem_tsupport hcon.2,
        mul_zero, add_zero]
    exact h1.trans (union_subset hαO (hβs n))
  · refine ((tendsto_const_nhds (x := D)).sub hβt).congr fun n => (Lp.ext ?_).symm
    filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨δ - (β n).1, hξ n⟩),
      Lp.coeFn_sub D ((memLp_pair hf.1 (β n)).toLp (pairProc f (β n))),
      MemLp.coeFn_toLp (memLp_pair hf.1 δ0), MemLp.coeFn_toLp (memLp_pair hf.1 (β n))]
      with ω a b c d
    rw [a, b, Pi.sub_apply, hD, c, d]
    exact map_sub (f ω) _ _

end IGBlueprint.Lib.N25_3
