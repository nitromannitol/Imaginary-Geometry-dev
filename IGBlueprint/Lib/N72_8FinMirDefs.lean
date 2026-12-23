import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.N42_1FinInit
import IGBlueprint.Lib.N62_6FinQRd
import IGBlueprint.Lib.N72_6FinClrMir
import InteractingSLE.Spec.Sec7.FlowReflectFlow

/-!
# Node 72.8, `MirStep`: the mirrored program

`mE`, `mT`, `mP`: the mirrored event of a log, the mirrored turn and the mirrored plan. `Tw c c'`: the state `c'` is the mirrored state `c`.
The words, the lengths and the sides of the mirrored state are the mirrored ones (`Tw.turn`, `Tw.runs`, `Tw.wside`, `Tw.wtime`).
`word_mst`: the word of the mirrored heights is the mirrored word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Mi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (reflStage reflStage_reflStage)
open IGBlueprint.Lib.N8_4Fin (mir)
open IGBlueprint.Lib.N43_3Fin (flip)
open IGBlueprint.Lib.N63_6Fin (mst)
open IGBlueprint.Lib.N42_1Fin (wside wtime wend)

/-- The mirrored event. -/
def mE (e : WordEvent) : WordEvent := ⟨-e.θ, e.active.map reflStage, e.direction.map Side.opp, e.duration, e.naturalEnd, e.used⟩

theorem opp2 (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem mE_mE (e : WordEvent) : mE (mE e) = e := by
  rcases e with ⟨θ, a, d, t, n, v⟩
  have h1 : (a.map reflStage).map reflStage = a := by cases a <;> simp [reflStage_reflStage]
  have h2 : (d.map Side.opp).map Side.opp = d := by cases d <;> simp [opp2]
  simp only [mE, h1, h2, neg_neg]

theorem map_mE (l : WordLog) : (l.map mE).map mE = l := by simp [List.map_map, Function.comp_def, mE_mE]

/-- The mirrored turn. -/
def mT (i : BoundaryTurn) : BoundaryTurn := ⟨-i.θ, i.atTie.opp, fun r a => i.test (r.map mE) (reflStage a), fun r s => i.walk (r.map mE) s.opp⟩

theorem mT_mT (i : BoundaryTurn) : mT (mT i) = i := by
  rcases i with ⟨θ, s, t, w⟩
  simp only [mT, map_mE, reflStage_reflStage, opp2, neg_neg]

/-- The mirrored plan. -/
def mP (u : BoundaryPlan) : BoundaryPlan := u.map mT

theorem mP_mP (u : BoundaryPlan) : mP (mP u) = u := by simp [mP, List.map_map, Function.comp_def, mT_mT]

theorem mP_len (u : BoundaryPlan) : (mP u).length = u.length := List.length_map _

theorem mP_get (u : BoundaryPlan) (n : ℕ) : (mP u)[n]? = u[n]?.map mT := List.getElem?_map

/-- The state `c'` is the mirrored state `c`. -/
structure Tw (c c' : Outward) : Prop where
  past : c'.state.past = mir c.state.past
  done : c'.state.done = c.state.done
  last : c'.state.last = -c.state.last
  idx : c'.index = c.index
  log : c'.log = c.log.map mE
  live : c.state.done = false → EqOn c'.state.chart (mirror ∘ c.state.chart ∘ mirror) (closure half) ∧ c'.state.w = c.state.w.swap ∧ c'.state.h = flip c.state.h

/-! ### Words -/

theorem word_ext {v w : Word} (h1 : v.left = w.left) (h2 : v.right = w.right) : v = w := by
  cases v; cases w; simp_all

theorem word_mst {b : Steps} (hb : b.valid) (k x θ : ℝ) : (mst b).word k (-x) (-θ) = (b.word k x θ).swap := by
  have e : (mst b).changes = InteractingSLE.Sec7.FlowReflect.reflJumps b.changes := by
    ext y; rw [N63_6Fin.mem_mst, InteractingSLE.Sec7.FlowReflect.mem_reflJumps]
  have hw : (mst b).word k (-x) (-θ) = Steps.word ⟨InteractingSLE.Sec7.FlowReflect.reflData b.value, InteractingSLE.Sec7.FlowReflect.reflJumps b.changes⟩ k (-x) (-θ) := by
    unfold Steps.word; rw [e]; rfl
  rw [hw]
  refine word_ext ?_ ?_
  · show List.ofFn _ = (List.ofFn _).map _
    rw [List.map_ofFn, List.ofFn_congr (InteractingSLE.Sec7.FlowReflect.flowLineNL_reflData hb x)]
    congr 1
    funext i
    refine Prod.ext ?_ ?_
    · exact InteractingSLE.Sec7.FlowReflect.flowLineXL_reflData_apply b.value b.changes hb x (Fin.cast (InteractingSLE.Sec7.FlowReflect.flowLineNL_reflData hb x).symm i)
    · exact InteractingSLE.Sec7.FlowReflect.flowLineRhoL_reflData_apply b.value b.changes hb k x θ (Fin.cast (InteractingSLE.Sec7.FlowReflect.flowLineNL_reflData hb x).symm i)
  · show List.ofFn _ = (List.ofFn _).map _
    rw [List.map_ofFn, List.ofFn_congr (InteractingSLE.Sec7.FlowReflect.flowLineNR_reflData hb x)]
    congr 1
    funext i
    refine Prod.ext ?_ ?_
    · exact InteractingSLE.Sec7.FlowReflect.flowLineXR_reflData_apply b.value b.changes hb x (Fin.cast (InteractingSLE.Sec7.FlowReflect.flowLineNR_reflData hb x).symm i)
    · exact InteractingSLE.Sec7.FlowReflect.flowLineRhoR_reflData_apply b.value b.changes hb k x θ (Fin.cast (InteractingSLE.Sec7.FlowReflect.flowLineNR_reflData hb x).symm i)

theorem length_swap (w : Word) (s : Side) : Outward.lengthToVertex w.swap s.opp = Outward.lengthToVertex w s := by
  have key : ∀ (v : Word) (σ : Side), ENNReal.ofReal ∘ abs '' (v.sites σ ∩ σ.ray) ⊆ ENNReal.ofReal ∘ abs '' (v.swap.sites σ.opp ∩ σ.opp.ray) := by
    rintro v σ _ ⟨x, hx, rfl⟩
    refine ⟨-x, ⟨N5_2Fin.sites_swap' hx.1, N72_6Fin.Mir.ray_neg hx.2⟩, ?_⟩
    simp only [Function.comp_apply, abs_neg]
  unfold Outward.lengthToVertex
  congr 1
  refine Subset.antisymm ?_ (key w s)
  have h := key w.swap s.opp
  rwa [N8_4Fin.swap_twice, opp2] at h

theorem forward_swap (w : Word) (s : Side) : Outward.forward w.swap s.opp = (Outward.forward w s).opp := by
  unfold Outward.forward
  rw [N5_4.cum_swap, opp2]
  split_ifs <;> simp [opp2]

namespace Tw

variable {c c' : Outward} {k : ℝ}

theorem turn (h : Tw c c') (hd : c.state.done = false) (θ : ℝ) : c'.state.turn k (-θ) = (c.state.turn k θ).swap := by
  unfold SwitchState.turn
  rw [(h.live hd).2.1, h.last]
  refine word_ext ?_ ?_
  · simp only [Word.swap, List.map_cons, neg_zero]
    congr 2; ring
  · simp only [Word.swap, List.map_cons, neg_zero]
    congr 2; ring

theorem runs (h : Tw c c') (θ : ℝ) : c'.state.runs k (-θ) ↔ c.state.runs k θ := by
  unfold SwitchState.runs
  rw [h.done]
  refine and_congr_right fun hd => ?_
  rw [h.turn hd, N9_4Fin.ready_swap]

theorem ended (h : Tw c c') (u : BoundaryPlan) : c'.ended (mP u) ↔ c.ended u := by
  unfold Outward.ended
  rw [h.done, h.idx, mP_len]

theorem side (h : Tw c c') (hd : c.state.done = false) (i : BoundaryTurn) : wside c' k (mT i) = (wside c k i).opp := by
  unfold wside
  rw [show (mT i).θ = -i.θ from rfl, h.turn hd]
  exact forward_swap _ _

theorem len (h : Tw c c') (hd : c.state.done = false) (i : BoundaryTurn) :
    Outward.lengthToVertex (c'.state.turn k (mT i).θ) (wside c' k (mT i)) = Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) := by
  rw [h.side hd, show (mT i).θ = -i.θ from rfl, h.turn hd, length_swap]

theorem walk (h : Tw c c') (hd : c.state.done = false) (i : BoundaryTurn) : (mT i).walk c'.log (wside c' k (mT i)) = i.walk c.log (wside c k i) := by
  rw [h.side hd]
  show i.walk (c'.log.map mE) (wside c k i).opp.opp = _
  rw [h.log, map_mE, opp2]

theorem time (h : Tw c c') (hd : c.state.done = false) (i : BoundaryTurn) : wtime c' k (mT i) = wtime c k i := by
  unfold wtime
  rw [h.walk hd, h.len hd]

theorem wend (h : Tw c c') (hd : c.state.done = false) (i : BoundaryTurn) : wend c' k (mT i) = -wend c k i := by
  unfold N42_1Fin.wend
  rw [h.time hd, h.side hd, N7_3Fin.sign_opp, neg_mul]

end Tw

end IGBlueprint.Lib.N72_8Fin.Mi
