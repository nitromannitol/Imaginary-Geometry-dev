import IGBlueprint.Lib.N78_MzhRow
import IGBlueprint.Lib.N78_MzhFre
import IGBlueprint.Lib.N78_MyzOpn
import IGBlueprint.Lib.N78_MzbAgr
import IGBlueprint.Lib.N78_Myx
import IGBlueprint.Lib.N15_5FinContact
import IGBlueprint.Lib.N78_MvcAsm

/-!
# Node 78.1, `cx_mass`: `WalkStep` from `N78_Mzo.FarStep`

`edgeMean_of`: `EdgeMeanStepC joinedH` from the one open part `N78_Mzo.FarStep`, with no exceptional points. `walkStep_of`, `walkStepB_of`: the steps in the words of `N78_Mzd`, `N78_Mzg`.
`readStepH_far`: the assembly above with `N78_Mzo.FarStep` in place of `LineStep` and `WalkStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzb
open IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

theorem moving_marks (p : PairParameters) (j : Bool) {y : ℝ} (h : y ≠ 0) : y ∉ (movingWord p j).marks := fun hy => by
  cases j <;> exact h (N15_5Fin.adjacent_marks _ _ hy)

section Pair
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Lift

/-- **`EdgeMeanStepC joinedH` from `N78_Mzo.FarStep`.** -/
theorem edgeMean_of (hFar : N78_Mzo.FarStep) : EdgeMeanStepC joinedH := by
  intro p P hp hP u hu δ hm hf ht e D j
  refine ⟨N78_Myx.goodSet p u j, N78_Myx.goodSet_conull hp hP hu j e, ?_⟩
  filter_upwards with x hs
  intro Cn hCn S hS g hg
  have hzm : zM e j x ∈ H := N78_Mxf.point_mem hs.1
  have hzh : zH e j x ∈ H := N78_Mxf.point_mem hs.2.1
  filter_upwards [hFar p hp j (e.side j) _ _ hzm hzh Cn hCn S hS g hg, N78_Myu.ae_ln (θ := 0) hp.1 hzm, N78_Myu.ae_ln (θ := turn p j (e.side j)) hp.1 hzh,
    N78_Mom.ae_chordX hp.1 (N78_Mpk.moving_legal hp j), hCn.2.1, ae_inner hp j, hg.2, N79_1PosSta.ae_graph hp.1 (N78_Mst.moving_ready p hp j)] with h g0 g2 g3 g4 g5 g6 g7 g8
  rintro ⟨hJ, hyh⟩ x' γ hW w E r hgo hed hal hT D₀ hD₀ hne v hv F hF
  intro tab a ha E₀ hoff _
  refine ⟨∅, fun t h0 _ hte b hb => ?_⟩
  obtain ⟨hG, hsuc, hpr, -, -, -, -⟩ := hW
  have hO := (hG 0).ord
  have hFu := (hG 0).whole
  rw [hpr] at hO hFu
  have hEc : IsClosed E := edge_closed hO hFu hs.1 _
  have hy : r.2 = S.head (lineAt p j h) := N6_3Box.through_eq_self ((head_off hal).mono_right hed.1)
  have hdis : Disjoint r.2.trace E := hy ▸ head_off hal
  have hEp : pole ∈ E := by
    rcases hgo with h1 | ⟨-, -, h1⟩
    · exact hed.1 (.inl (.inl (h1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)))
    · exact hed.1 (.inl (.inr (h1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)))
  obtain ⟨z₀, hz₀, hExt⟩ := hF.ext
  have hE' : ∀ t : ℝ, F (realPt t) ∈ E ↔ D₀.chart (realPt t) ∈ w.1.oneEdge := fun t => hF.edge _ (N9_8.realPt_mem_closure_half t)
  have P : Fr F (recSet (zM e j x) (zH e j x) r) z₀ E r.2.trace a E₀ := by
    refine ⟨hz₀, hExt, hEc, N78_Myx.closed_tr _, hdis, fun z hz => ?_, hEp, fun h1 => ?_, hed.2.2, ha, fun x hx hx' hxE hw => (hoff x hx hx' fun h1 => hxE ((hE' x).2 h1)).2 hw⟩
    · constructor
      · rintro (h1 | h1)
        · exact .inl (hed.1 h1)
        · exact .inr h1
      · rintro (h1 | h1)
        · exact .inl (hed.2.1 ⟨h1, ⟨z, hz, rfl⟩⟩)
        · exact .inr h1
    · have h2 : F (realPt 0) = r.2.finish := by rw [← hF.start]; exact congrArg F N78_Myp.zero_eq.symm
      exact disjoint_left.1 hdis ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (show r.2.finish ∈ E from h2 ▸ h1)
  have f0 := g0 hJ hyh
  exact P.rows (O := N78_Mzo.Inner (zM e j x) (zH e j x) r.1) (fun y hy => N78_Mzo.inner_of_edge hed hy) h0 ((hE' t).2 hte)
    (farTie_of fun φ α hc u v m huv h1 hm hO s t hst h2 => (f0 φ α hc u v m huv h1 hm hO s t hst h2).1)
    (farTie_of fun φ α hc u v m huv h1 hm hO s t hst h2 => (f0 φ α hc u v m huv h1 hm hO s t hst h2).2.1)
    (farTie_of fun φ α hc u v m huv h1 hm hO s t hst h2 => (f0 φ α hc u v m huv h1 hm hO s t hst h2).2.2) (N78_Myx.closed_rec _ _ _) g7.1
    (fun y hy hy' => rec_free g4.1 g8.2.1 g4.2.1 g6 g2 g3 hJ (g5 (N78_Myu.Joined.merged g4.1 hJ)) hS hal hed.1 hy hy') (fun y hy => moving_marks p j hy) hb

end Pair

/-- **`WalkStep`**, from `N78_Mzo.FarStep`. -/
theorem walkStep_of (h : N78_Mzo.FarStep) : WalkStep := fun _ => edgeMean_of h

/-- **`WalkStepB`**, from `FarStep`. -/
theorem walkStepB_of (h : N78_Mzo.FarStep) : N78_Mzg.WalkStepB := fun _ => edgeMean_of h

/-- **`ReadStepC joinedH`** with `N78_Mzo.FarStep`; `LineStep` is not needed. -/
theorem readStepH_far (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ) (hL : N78_Myu.LandStepJ)
    (h₁ : HeadWordStepB joined) (h₂ : EdgeWordStepC joined) (h₃ : N78_Mzo.FarStep) : ReadStepC joinedH :=
  readStepH_of hO hE hH hC hL h₁ h₂ (edgeMean_of h₃)

end IGBlueprint.Lib.N78_Mzh
