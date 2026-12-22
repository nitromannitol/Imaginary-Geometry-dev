import IGBlueprint.Lib.N27_1_FiniteCollar
import IGBlueprint.Lib.N27_1_CutLimit
import IGBlueprint.Lib.N27_1_BankWindow
import IGBlueprint.Lib.N9_8D

/-! Node 27.1, card 245: the boundary near the origin goes to the trace. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open Q025
open TipCut

theorem TraceContact {b : PlaneRay} {s : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H)
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet (frontAt b s) q d) U) (hf : Extended F half U)
    (hx : F (realPt 0) = pt (above b s)) (ha : above b s ∉ seg q d '' Icc 0 1) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ p ∈ b.trace s,
      Tendsto (fun z => localCoord F z - Complex.I) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p) := by
  have hseg : IsCompact (seg q d '' Icc 0 1) :=
    isCompact_Icc.image (by unfold seg; fun_prop)
  have hcol := FiniteCollar hf hx hseg ha
  have hA : above b s ∈ frontAt b s :=
    ⟨b.η s, Or.inr ⟨s, Set.mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  have hhalf : ∀ᶠ t : ℝ in 𝓝 0, F (realPt t) ∈ half := by
    have hcont : ContinuousOn F (closure half) := hf.2
    have h0 : ContinuousWithinAt F (closure half) (realPt 0) :=
      hcont _ (N9_8.realPt_mem_closure_half 0)
    have ht : Tendsto (fun t : ℝ => realPt t) (𝓝 0) (𝓝[closure half] (realPt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall N9_8.realPt_mem_closure_half⟩
      exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0
    have hopen : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt continuous_const Complex.continuous_im)
    have hmem : F (realPt 0) ∈ half := by
      rw [hx]
      exact ⟨_, hh hA, rfl⟩
    exact (h0.tendsto.comp ht).eventually (hopen.mem_nhds hmem)
  obtain ⟨_, _, hbw, hbw'⟩ := BankWindow hk hh
  filter_upwards [hcol, hhalf] with t h1 h2
  obtain ⟨z, hz, e⟩ := h1
  have hzH : z ∈ IGBlueprint.H := by
    rw [e] at h2
    obtain ⟨z', hz', e'⟩ := h2
    exact (OnePoint.coe_injective e') ▸ hz'
  obtain ⟨hnot, hlim⟩ := CutLimit hu hf hbw' e hz
  refine ⟨z - Complex.I, ?_, hlim⟩
  by_contra h
  refine hnot ?_
  rw [hbw]
  refine ⟨mem_aroundI.2 ?_, h⟩
  have h' : 0 < z.im := hzH
  rw [Complex.sub_im, Complex.I_im]
  linarith

end IGBlueprint.Lib.N27_1
