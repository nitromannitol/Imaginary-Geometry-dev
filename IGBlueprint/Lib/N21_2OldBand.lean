import IGBlueprint.Lib.N21_2Passive

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- A surviving old point stays uniformly away from either endpoint on
its entire compact protected interval. -/
theorem oldPoint_band {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    {g : ℝ→ℝ} (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    ∃ δ : ℝ, 0<δ ∧ δ<π ∧ ∀ u∈Icc s t,g u+e.U u∈Icc δ (fullTurn-δ) := by
  let D (u : ℝ) := min (g u+e.U u) (fullTurn-(g u+e.U u))
  have hgc : ContinuousOn g (Icc s t) := fun u hu=>(hg u hu).2.continuousWithinAt
  have hc : ContinuousOn (fun u=>g u+e.U u) (Icc s t) :=
    hgc.add hU.continuousOn
  have hD : ContinuousOn D (Icc s t) := continuous_min.comp_continuousOn (hc.prodMk (continuousOn_const.sub hc))
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,le_rfl,hst⟩ hD
  have hpos : 0<D u := lt_min (hg u hu).1.1 (sub_pos.mpr (hg u hu).1.2)
  let δ := min (D u) (π/2)
  have hδ : 0<δ := lt_min hpos (by positivity)
  refine ⟨δ,hδ,lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),?_⟩
  intro v hv
  have hh : δ≤D v := (min_le_left _ _).trans (hmin hv)
  exact ⟨hh.trans (min_le_left _ _),by have := hh.trans (min_le_right (g v+e.U v) _); linarith⟩

end IGBlueprint.Lib.N21_2
