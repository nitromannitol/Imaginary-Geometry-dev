import IGBlueprint.Lib.N21_1PairMarkedSegment
import IGBlueprint.Lib.N21_1PairMarkedCost

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-- Initial marked cost on one mesh cell, controlled by the full state norm
and the same midpoint-width power as the two-gap subdivision. -/
theorem initial_marked_subdivision_cost {ι : Type*} [Fintype ι] {l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    (w : Wts r l) {v v' : MarkedPairState ι} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2.1)
    (hv' : 0 ≤ v'.1 ∧ 0 ≤ v'.2.1) (hs : 0 < v.1+v.2.1) (hs' : 0 < v'.1+v'.2.1)
    {N j : ℕ} (hj : j < N) :
    let θ := ((j:ℝ)+1/2)/N
    markedCost w (subdivisionState N j v v') (subdivisionState N (j+1) v v') ≤
      (max w.Mw w.η*(3+(Fintype.card ι:ℝ))*‖v-v'‖)*
        ((1/(N:ℝ))*(((1-θ)*(v.1+v.2.1)+θ*(v'.1+v'.2.1))^(-w.α))) := by
  let θ := ((j:ℝ)+1/2)/N
  let a := subdivisionState N j v v'
  let b := subdivisionState N (j+1) v v'
  let S := markedWidth a b
  have hn : 0 < N := Nat.zero_lt_of_lt hj
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hθ : 0 < θ ∧ θ < 1 := by
    dsimp [θ]
    have hJ : (j:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
    exact ⟨by positivity,(div_lt_one hN).2 (by linarith)⟩
  have he : S=(1-θ)*(v.1+v.2.1)+θ*(v'.1+v'.2.1) := by
    unfold S a b
    rw [subdivisionState_of_le hn hj.le,subdivisionState_of_le hn (Nat.succ_le_of_lt hj)]
    simp only [markedWidth,pS,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,θ]
    push_cast
    ring
  have hS : 0 < S := by
    rw [he]
    exact add_pos (mul_pos (sub_pos.2 hθ.2) hs) (mul_pos hθ.1 hs')
  have ha := subdivisionState_nonneg_width (N := N) (j := j) hv hv' hs.le hs'.le
  have hb := subdivisionState_nonneg_width (N := N) (j := j+1) hv hv' hs.le hs'.le
  have hD := (marked_cost_bounds hl hr w ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ hS).2
  have hdist := markedDistance_le_norm a b
  have hc : 0 ≤ max w.Mw w.η := w.hη.le.trans (le_max_right _ _)
  refine hD.trans ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hc (Real.rpow_nonneg hS.le _))).trans_eq ?_)
  rw [subdivisionState_dist hj,he]
  ring

end IGBlueprint.Lib.N21_1Pair
