import IGBlueprint.Lib.N78_MzeEdg
import IGBlueprint.Lib.N78_MzeGo
import IGBlueprint.Lib.N78_Myx
import IGBlueprint.Lib.N78_Mxf
import IGBlueprint.Lib.N78_MudWid

/-!
# Node 78.1, `cx_mass`: `EdgeStepJ` and `ChamberStepJ`

`edgeStepJ`: on a witness of a field with `Joined` the seed line goes on to infinity (`goes_on`) and the edge of the observation is read on the three lines (`edge_ok`).
`chamberStepJ`: so the last chamber is the domain at the tip (`N78_Myx.chamber_wit`), without a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mze
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Myx (goodSet goodSet_conull chamber_wit lens_spec)

attribute [-instance] IGBlueprint.curveTopology

/-- A path of the pair does not end the junk curve: it misses a fixed point. -/
theorem junk_off {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) :
    ∀ᵐ x ∂P, junk.finish ∉ (pr x j).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole := by
  by_cases h1 : junk.finish = pole
  · exact ae_of_all _ fun x => Or.inr (Or.inr h1)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
  by_cases h0 : z = 0
  · exact ae_of_all _ fun x => Or.inr (Or.inl (by rw [← hz, h0]; rfl))
  · filter_upwards [N78_Mud.pair_miss hp hP h0] with x hx
    refine Or.inl ?_
    rw [← hz]
    cases j
    · exact hx.1
    · exact hx.2

/-- **`EdgeStepJ`.** -/
theorem edgeStepJ : N78_Myu.EdgeStepJ := by
  intro p P hp hP u hu δ hm hf ht e D j
  refine ⟨goodSet p u j, goodSet_conull hp hP hu j e, ?_⟩
  filter_upwards [junk_off hp hP j] with x hx hs Cn hCn
  have hzm : zM e j x ∈ H := N78_Mxf.point_mem hs.1
  have hzh : zH e j x ∈ H := N78_Mxf.point_mem hs.2.1
  filter_upwards [goes_on hp j (e.side j) hzm hCn, N78_Myu.ae_ln (θ := 0) hp.1 hzm, N78_Myu.ae_ln (θ := turn p j (e.side j)) hp.1 hzh,
    N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j), hCn.2.1] with h g1 g2 g3 g4 g5 hJ x' γ hW
  refine ⟨g1 hJ, ?_⟩
  obtain ⟨hG, hsuc, hq, -, htr, ha, hah⟩ := hW
  have hB := hsuc.1
  have hO : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x' j, pr x' (!j)) := by
    rw [← hq]; exact (hG 0).ord
  have hl := (lens_spec hs.1).1
  have hlh := (lens_spec hs.2.1).1
  have hlk : look (lensAtSeed (pr x j) (e.seed j)) = look (lensM e j x) :=
    N78_Myw.look_congr (N78_Mlp.chart_same hO hlh.1 hl.1 hlh.2.1 hl.2.1 hs.2.2.symm)
  exact edge_ok hB hO hl.1 hlh.1 hlk (aux_junk hB (hq ▸ hx)) g2 g3 g4.1 g4.2.1 g4.2.2 hJ (g5 (N78_Myu.Joined.merged g4.1 hJ)) htr ha hah

/-- **`ChamberStepJ`.** -/
theorem chamberStepJ : N78_Myu.ChamberStepJ := by
  intro p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := edgeStepJ p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ goodSet p u j, conull_inter c₁ (goodSet_conull hp hP hu j e), ?_⟩
  filter_upwards [o₁] with x a₁ hs Cn hCn S _
  filter_upwards [a₁ hs Cn hCn] with h b₁ hJ x' γ hW w E r hal hft D₀ hlast hed
  exact chamber_wit hs (witness_mono (fun _ h => h.2) hW) (b₁ hJ x' γ (witness_mono (fun _ h => h.1) hW)).2 hal hft hlast hed

end IGBlueprint.Lib.N78_Mze
