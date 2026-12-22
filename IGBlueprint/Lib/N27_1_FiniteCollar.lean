import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_ComponentAvoid

/-! Node 27.1, card 76: nearby boundary values stay outside a compact set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem FiniteCollar {U : Set Sph} {F : SphereMap} (hf : Extended F half U)
    {x : ℝ} {p : ℂ} (hx : F (realPt x) = pt p)
    {C : Set ℂ} (hc : IsCompact C) (hp : p ∉ C) :
    ∀ᶠ t in 𝓝 x, ∃ z ∉ C, F (realPt t) = pt z := by
  have hr : Continuous realPt :=
    show Continuous (fun t : ℝ => pt (t : ℂ)) from
      OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hmem : ∀ t : ℝ, realPt t ∈ closure half :=
    fun t => frontier_subset_closure (N17_2Far.pt_real_mem t)
  have hFr : Continuous (F ∘ realPt) := hf.2.comp_continuous hr hmem
  have hop : IsOpen (pt '' Cᶜ) := OnePoint.isOpenMap_coe _ hc.isClosed.isOpen_compl
  have h0 : (F ∘ realPt) x ∈ pt '' Cᶜ := ⟨p, hp, hx.symm⟩
  filter_upwards [hFr.continuousAt.preimage_mem_nhds (hop.mem_nhds h0)] with t ht
  obtain ⟨z, hz, he⟩ := ht
  exact ⟨z, hz, he.symm⟩

end IGBlueprint.Lib.N27_1
