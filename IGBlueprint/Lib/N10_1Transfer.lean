import IGBlueprint.Lib.N10_1Exhaust
import IGBlueprint.Lib.N10_1FlowRatio
import IGBlueprint.Lib.N10_1StoppedTail
import IGBlueprint.Lib.N2_1

/-! Transfer the quantified forward-flow inequality to the stopped
observable. An initial continuation threshold gives no event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N10_1


open IGBlueprint.Lib.N2_6

variable {Ω : Type*} {q x r m M : ℝ} {w : Word} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {K : CapObs w.left.length w.right.length}

theorem false_of_threshold {a : Stage} {β : ℝ≥0 → ℝ} (hbad : ¬ w.ready) (hw : w.ordered)
    (hpath : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (a.left w) (a.right w) β a.life)
    (hQ : QExceeds x M a) : False := by
  obtain ⟨t,ht,-⟩ := hQ
  obtain ⟨hw0,hl,hr,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hn,-⟩ := id hpath
  apply hbad
  refine ⟨hw,?_⟩
  have h := hn 0 ((ENNReal.coe_le_coe.mpr bot_le).trans_lt ht)
  simp only [hw0,hl,hr] at h
  exact h

namespace CapData
variable (D : CapData K (procOf q w X B) x r m)
include D

theorem of_flow {ω : Ω} (hW : Continuous (X ω).W) (h0 : (X ω).W 0 = 0)
    (htr : (X ω).toDrive.transports w) (hM : 0 < M) (hQ : QExceeds x M (X ω)) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life ∧
      0 < runWidth K (procOf q w X B) t ω ∧
      M ≤ ratioQ K (truePoint K (procOf q w X B) t ω) := by
  obtain ⟨t,ht,⟨v,hv⟩,h⟩ := hQ
  have hW' : Continuous (X ω).realDriver := hW.comp continuous_real_toNNReal
  have h0' : (X ω).realDriver 0 = 0 := by
    change (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero,h0]
  have h1 : w.xR K.i1 = x := D.h1
  have hr : w.xR K.iR = 0 := D.hR
  have he := driver_at_mark hW htr ht h1 hv (u := (t : ℝ)) ⟨t.2,le_rfl⟩
  rw [Real.toNNReal_coe] at he
  have he0 := driver_at_zero htr ht hr
  have hw : runWidth K (procOf q w X B) t ω =
      (v t).re - sInf (N61_1.bmap (X ω).realDriver t ''
        (Ioi 0 ∩ N61_1.alive (X ω).realDriver t)) := by
    rw [← he,← he0,sub_sub_sub_cancel_right]
    rfl
  let L := -(∫ s in (0 : ℝ)..t, 2 / ((v s).re)^2)
  have hl : trueLog K (procOf q w X B) t ω = L := by
    apply congrArg Neg.neg
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le t.coe_nonneg]
    intro s hs
    change 2 / ((X ω).right w K.i1 s.toNNReal - (X ω).W s.toNNReal)^2 = _
    rw [driver_at_mark hW htr ht h1 hv hs]
  obtain ⟨hp,hb⟩ := opening_bound hW' h0' D.hx hM hv (Real.exp_pos L)
    (fun y u hy hyx hu => h y v u hy hyx hv hu)
  rw [← hw] at hp hb
  refine ⟨t,ht,hp,?_⟩
  change M ≤ Real.exp (trueLog K (procOf q w X B) t ω -
    Real.log (runWidth K (procOf q w X B) t ω))
  rwa [hl,Real.exp_sub,Real.exp_log hp]

theorem cap_hits {G : Set Ω} {T : ℕ → Ω → ℝ≥0}
    (hG : ∀ ω ∈ G, (procOf q w X B).Good T ω)
    {ω : Ω} (hω : ω ∈ G)
    (hex : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∃ n, t ≤ T n ω)
    (hTm : Monotone (fun n => T n ω)) (hW : Continuous (X ω).W)
    (h0 : (X ω).W 0 = 0) (htr : (X ω).toDrive.transports w)
    (hM : 0 < M) (hQ : QExceeds x M (X ω)) :
    ∀ᶠ n in atTop, M ^ K.a / 4 ≤ terminalValue K (procOf q w X B) G T M n ω := by
  obtain ⟨t,ht,hH,hb⟩ := D.of_flow hW h0 htr hM hQ
  obtain ⟨j,hj⟩ := hex t ht
  have he : ∀ᶠ n in atTop, t ≤ T n ω :=
    eventually_atTop.mpr ⟨j,fun _ h => hj.trans (hTm h)⟩
  filter_upwards [D.eventually_cross hG hω ht hH he hb] with n hn
  exact ratio_bound_livePhi (D.terminal_live hG ω) D.hα D.hB (zero_le_one.trans D.hb)
    D.ha.le hM.le hn

end CapData
end IGBlueprint.Lib.N10_1
