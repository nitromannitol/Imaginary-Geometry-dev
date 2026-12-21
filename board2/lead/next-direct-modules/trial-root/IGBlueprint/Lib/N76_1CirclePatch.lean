import IGBlueprint.S76Quantum
import IGBlueprint.Lib.N76_1ReadBasics
import Mathlib.Topology.MetricSpace.Thickening

/-! A continuous physical circle-field version with the exact raw
mollifier limits supplies the frozen local patch at every center, on a
common positive radius range for every compact set of centers. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1CirclePatch

/-- The actual available circle data are the centers and positive radii
whose entire closed ball lies in the original window. -/
def circleDomain (U : Window) : Set (ℂ × ℝ) :=
  {p | 0<p.2 ∧ closedBall p.1 p.2⊆points U}

/-- The literal scalar choice keeps any genuine finite sequential limit. -/
theorem scalarLimit_eq {a : ℕ→ℝ} {v : ℝ} (h : Tendsto a atTop (𝓝 v)) : scalarLimit a=v := by
  unfold scalarLimit
  rw [dif_pos ⟨v,h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec (show ∃ u,Tendsto a atTop (𝓝 u) from ⟨v,h⟩)) h

/-- The polynomial scales in the frozen encoding tend to zero. -/
theorem scales_limit : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  convert (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1) using 1
  funext n
  simp [Function.comp_apply]

/-- Exact raw convergence on the available ball domain and continuity
there imply the fully quantified frozen `CirclePatch`. The guard is
proven eventually true, so the actual raw pairings are preserved. -/
theorem circlePatch_of_raw {U : Window} {h : Fld U} {Z : Set ℂ} {F : ℂ × ℝ→ℝ}
    (hZ : Z⊆points U) (hF : ContinuousOn F (circleDomain U))
    (hRaw : ∀ z r, (z,r)∈circleDomain U →
      Tendsto (fun n=>h (circleTest (U:=U) z r n)) atTop (𝓝 (F (z,r)))) : CirclePatch h Z := by
  intro K hKZ hK
  obtain ⟨ρ,hρ,hthick⟩ := hK.exists_thickening_subset_open U.isOpen (hKZ.trans hZ)
  let δ := ρ/2
  have hδ : 0<δ := half_pos hρ
  have hball (z : ℂ) (hz : z∈K) {r : ℝ} (hr : r<ρ) : closedBall z r⊆points U := by
    intro w hw
    exact hthick (mem_thickening_iff.2 ⟨z,hz,(mem_closedBall.1 hw).trans_lt hr⟩)
  have hdom : K ×ˢ Ioo 0 δ⊆circleDomain U := by
    rintro ⟨z,r⟩ ⟨hz,hr⟩
    exact ⟨hr.1,hball z hz (hr.2.trans (half_lt_self hρ))⟩
  have hEq (z : ℂ) (hz : z∈K) (r : ℝ) (hr : r∈Ioo 0 δ) : quantumCircle h z r=F (z,r) := by
    have he : (circleTerm h z r)=ᶠ[atTop] fun n=>h (circleTest (U:=U) z r n) := by
      filter_upwards [scales_limit.eventually (Iio_mem_nhds hδ)] with n hn
      unfold circleTerm
      exact if_pos ⟨hr.1,hball z hz (by change ((n:ℝ)+1)⁻¹<δ at hn;dsimp [δ] at hr hn;linarith [hr.2])⟩
    exact scalarLimit_eq ((hRaw z r (hdom ⟨hz,hr⟩)).congr' he.symm)
  refine ⟨δ,hδ,?_ ,?_⟩
  · exact (hF.mono hdom).congr fun p hp=>(hEq p.1 hp.1 p.2 hp.2)
  · intro z hz r hr
    refine ⟨(hdom (show (z,r)∈K ×ˢ Ioo 0 δ from ⟨hz,hr⟩)).2,?_⟩
    rw [hEq z hz r hr]
    exact hRaw z r (hdom ⟨hz,hr⟩)

end IGBlueprint.Lib.N76_1CirclePatch

#print axioms IGBlueprint.Lib.N76_1CirclePatch.circlePatch_of_raw
