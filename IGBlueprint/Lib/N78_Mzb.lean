import IGBlueprint.Lib.N78_MzbOne
import IGBlueprint.Lib.N78_MzbStg
import IGBlueprint.Lib.N78_Myx

/-!
# Node 78.1, `HeadWordStepB`: off the edge the values of the mean are the heights of the terminal word

`headWordStepB K : HeadWordStepB K` for every condition `K`. The chart `F` at the tip and the chart of the head differ by a boundary map `b` (`N78_Myp.Tr`); `chart_lim` carries the
limits of `VanishStep`, and `some_core` (`adj_heights` without a stop) compares the words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz
open IGBlueprint.Lib.N78_Mxw (goes HeadOK headChart headArg headWord LineOK)
open IGBlueprint.Lib.N78_Myp (Tr Pic)
open IGBlueprint.Lib.N78_Myp.Pic (Z)
open IGBlueprint.Lib.N78_Mxh (Gd)
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

section Pair
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Lift recSet

/-- **`HeadWordStepB`**, for every condition `K`. -/
theorem headWordStepB (K : Cond) : HeadWordStepB K := by
  intro hV p P hp hP u hu δ hm hf ht e D j
  refine ⟨N78_Myx.goodSet p u j, N78_Myx.goodSet_conull hp hP hu j e, ?_⟩
  filter_upwards [N77_1Fin.lifts_ordered p P hP] with x hx hs
  intro Cn hCn S hS g hg
  have hzm : zM e j x ∈ H := N78_Mxf.point_mem hs.1
  have hzh : zH e j x ∈ H := N78_Mxf.point_mem hs.2.1
  have hr := N78_Mst.moving_ready p hp j
  filter_upwards [ae_move hp j hS, hV p hp j (e.side j) _ _ hzm hzh Cn hCn S hS g hg,
    N78_Mxw.ae_line (θ := turn p j (e.side j)) (w := movingWord p j) hp.1 hzh, N79_1PosSta.ae_graph hp.1 hr] with h b₁ b₃ b₄ b₅
  intro hK x' γ hW w E r hgo hed hal hT D₀ hD₀ hne v hv F hF
  obtain ⟨hG, hsuc, hpr, -, hX, -, -⟩ := hW
  have hy : r.2 = S.head (lineAt p j h) := N6_3Box.through_eq_self ((head_off hal).mono_right hed.1)
  have hrr : r = (threeAt p e j x Cn h, S.head (lineAt p j h)) := Prod.ext rfl hy
  have hgoes := N78_Mxw.goes_of_alive hal
  have b₃ := b₃ (N78_Mxw.alive_mono hed.1 hal)
  have hw := N78_Mwd.wOf_suc (j := j) hsuc _ rfl _ rfl
  obtain ⟨-, g1, -, g3, g4, g5, hB⟩ := N78_Muf.deep_cut hsuc.2
  have hB := Classical.epsilon_spec hB
  have hg' := hG (cutLevel u D (obs e δ x' γ))
  have hO := hg'.ord
  have hFu := hg'.whole
  rw [hpr] at hO hFu
  have hEc : IsClosed E := edge_closed hO hFu hs.1 _
  change ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∃ E₀ : Finset ℝ, OffEdgeB p.q (g r) w.1 D₀ v F a E₀
  change ∀ x₀ r₀ : ℝ, 0 < r₀ → (∀ u ∈ H, ‖u - x₀‖ < r₀ → localCoord (headChart S r.2) u ∉ recSet (zM e j x) (zH e j x) r) →
      Tendsto (fun u => g r (localCoord (headChart S r.2) u) - chi p.q * headArg S r.2 u -
        (headWord S (movingWord p j) r.2).mean p.q u) (𝓝[H] (x₀ : ℂ)) (𝓝 0) at b₃
  change w = _ at hw
  clear_value r w E
  subst hrr hw
  refine one_witness hp hx hg' hpr g1 g3 g4 g5 hB hD₀ hne hv hs.1 hX b₅.2.2 hS hal hT ?_ ?_ hEc hgo hed ?_ ?_ hF
  · exact (b₁ hgoes).2
  · exact b₄
  · exact (b₁ hgoes).1
  · exact b₃

end Pair
end IGBlueprint.Lib.N78_Mzb
