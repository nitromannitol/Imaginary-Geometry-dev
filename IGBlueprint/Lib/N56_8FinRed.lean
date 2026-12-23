import IGBlueprint.Lib.N56_8FinDefs
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 56.8: from `BoundaryLine` to the line which is read from the field

`lineStep`: a `BoundaryLine` is almost surely `b.line` of its field. `deadStep`: when the word is not legal the flow line has lifetime zero,
its completed trace is the start point, which is not in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2

/-- The line is read from the field. -/
theorem lineStep : LineStep := by
  intro Ω _ P hP x θ b hb h hh A ⟨_, η, ζ, hF, hA⟩ _
  have hk : (0 : ℝ) < 2 := two_pos
  obtain ⟨h', hT, -, hP'⟩ := N5_2Fin.flow_path hk hF hA
  filter_upwards [N6_3Fin.ae_graph hk (word_ordered b 2 x θ) hP'] with ω h1
  show A ω = (graphPath 2 (b.word 2 x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi 2) (h ω))).map (translate x)
  have h2 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi 2) (h ω) = h' ω := N27_4Fin.translate_eq (hT ω)
  rw [h2, h1, N6_3Fin.map_translate_back]

/-- A line with an illegal word does not move. -/
theorem deadStep : DeadStep := by
  intro Ω _ P hP x θ b hb h hh A ⟨_, η, ζ, hF, hA⟩ hr
  obtain ⟨h', X, -, -, -, -, -, h1⟩ := N5_2Fin.flow_stage two_pos hF
  filter_upwards [hA, h1] with ω h2 ⟨_, hg, hl, hη, β, hpath⟩
  have hz : (X ω).life = 0 := by
    by_contra hne
    obtain ⟨hw0, hL, hR, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := id hpath
    refine hr ⟨word_ordered b 2 x θ, ?_⟩
    have h3 := hn 0 (by simpa using pos_iff_ne_zero.2 hne)
    simp only [hw0, hL, hR] at h3
    exact h3
  have hζ : ζ ω = 0 := hl ▸ hz
  have h0 : η ω 0 = x := by
    have h3 := hη 0 (by simp)
    obtain ⟨⟨h4, -, -⟩, -⟩ := hg
    have h5 : (X ω).η 0 = 0 := by simpa using h4
    rw [h5] at h3
    exact (sub_eq_zero.1 h3.symm)
  have hc : A ω = Curve.ofFun fun _ => pt x := by
    rw [h2, hζ]
    unfold completedTrace
    congr 1
    funext t
    simp [h0]
  refine eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ => ?_
  have h6 : pt z ∈ (A ω).trace := hz2
  rw [hc, N30_2Trace.trace_ofFun continuousOn_const] at h6
  obtain ⟨_, _, h7⟩ := h6
  have h8 : (x : ℂ) = z := OnePoint.coe_injective h7
  have h9 : 0 < z.im := hz1
  rw [← h8] at h9; simp at h9

end IGBlueprint.Lib.N56_8Fin
