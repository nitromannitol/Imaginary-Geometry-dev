import IGBlueprint.Lib.N63_3FinCClk

/-!
# Node 63.3: the weights of the first copy at its start

`arr_hgt`: the height of the bank on the chosen side. `wgt_fst`: when the stem lands on the other side of the origin, the first copy starts with the weight of the height
gap on the chosen side, and with no weight on the other side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos nearEnd nearEnd_mem data_valid)
open IGBlueprint.Lib.N62_8Fin (Sample)

theorem arr_hgt (a : Arrival) : arriveHeight a.k a.index a.chosen = -(a.chosen.sign * (lam a.k + a.turns * period a.k)) := by
  unfold Arrival.chosen Arrival.turns arriveHeight
  generalize a.index = n
  split_ifs with h
  · have h1 : ((-n).toNat : ℝ) = -(n : ℝ) := by
      have : (((-n).toNat : ℤ) : ℝ) = ((-n : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this; exact this
    rw [h1]; simp only [Side.select, Side.sign, reduceCtorEq, ite_false]; ring
  · have h1 : ((n - 1).toNat : ℝ) = (n : ℝ) - 1 := by
      have : (((n - 1).toNat : ℤ) : ℝ) = ((n - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this; exact this
    rw [h1]; simp only [Side.select, Side.sign, ite_true]; ring

namespace Hos

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s)
include h

theorem wgt_fst {σ : Side} (hc : σ.opp = (arr d u s).chosen) (hx : 0 < σ.sign * (arr d u s).x) :
    (nwrd (arr d u s) 0).cum σ.opp 0 = σ.sign * (arriveHeight (dual d.K) (arr d u s).index σ.opp - (arr d u s).c) / lam (dual d.K) - 2 ∧
      (nwrd (arr d u s) 0).cum σ 0 = 0 := by
  have hcv : (arr d u s).c = _ := arr_c h.ctx.hK s σ d.g hx
  have hhg : arriveHeight (dual d.K) (arr d u s).index (arr d u s).chosen = _ := arr_hgt (arr d u s)
  have hl : 0 < lam (dual d.K) := lam_pos h.ctx.hK
  have hk := h.flow
  have S0 := h.slit
  rw [hc, hhg, hcv, show (arr d u s).k = dual d.K from rfl]
  have hc' : σ = (arr d u s).chosen.opp := by rw [← hc]; cases σ <;> rfl
  have hss : σ.sign = -(arr d u s).chosen.sign := by rw [hc', N63_1Fin.sign_opp]
  have hgen : ∀ {t e : Side} {v p : ℝ}, t.sign * (arr d u s).port t < t.sign * v → (arr d u s).stem.hydroChart (realPt v) = realPt p → 0 < e.sign * p →
      ∀ᶠ v' in 𝓝 v, (arr d u s).slitData.value v' = e.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - s.sign * (period (dual d.K) / 4) :=
    fun h1 h2 h3 => gen_val h.ctx.hK s d.g S0 _ _ h1 h2 h3
  have hv := data_valid S0 (arr_valid d u s) 0
  have hP0 := h.lan.facts
  set a := arr d u s with ha
  have hs := sgn_mul a.chosen
  have hw := width_pos S0
  have hO : Oki a 0 0 := fun _ => by rw [mul_zero]; exact hw.ne
  have hvv0 : vv a 0 0 = a.port a.chosen := by unfold vv; simp
  constructor
  · -- the chosen side sees the line beyond the landing point
    have hre := N62_7Fin.re_cont S0
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < σ.sign * (value (a.stem.hydroChart (realPt (vv a 0 y)))).re := by
      have h2 : ContinuousAt (fun y => σ.sign * (value (a.stem.hydroChart (realPt (vv a 0 y)))).re) 0 :=
        continuousAt_const.mul (hre.continuousAt.comp (vv_cont hO))
      refine h2.eventually (lt_mem_nhds ?_)
      show 0 < σ.sign * (value (a.stem.hydroChart (realPt (vv a 0 0)))).re
      rw [hvv0, (S0.corner _).2 (by cases a.chosen <;> simp)]
      exact hx
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    rw [nwrd_zero hk.1 hv a.chosen (r := min r a.width)
      (D := a.chosen.sign * (σ.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - s.sign * (period (dual d.K) / 4)) + a.turns * period (dual d.K)) (lt_min hr hw) fun y hy => ?_]
    · show _ / lam (dual d.K) - 1 = _
      generalize σ.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - s.sign * (period (dual d.K) / 4) = v
      have h3 : σ.sign * (-(a.chosen.sign * (lam (dual d.K) + a.turns * period (dual d.K))) - v) = lam (dual d.K) + (a.chosen.sign * v + a.turns * period (dual d.K)) := by
        rw [hss]; linear_combination (lam (dual d.K) + a.turns * period (dual d.K)) * hs
      rw [h3, hs, one_mul, add_div (lam (dual d.K)), div_self hl.ne']; ring
    · have hyw : a.chosen.sign * y < a.width := hy.2.trans_le (min_le_right _ _)
      have h3 := vv_near (j := 0) S0 (fun _ => hyw) hy.1
      obtain ⟨p, h4, -⟩ := out_pt S0 _ h3
      have hya : |y| = a.chosen.sign * y := by
        have h5 := hy.1
        cases hcc : a.chosen <;> rw [hcc] at h5 <;> simp only [Side.sign] at h5 ⊢
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_pos (by linarith)]; ring
      have h5 := h2 y (by rw [mem_ball_zero_iff, Real.norm_eq_abs, hya]; exact hy.2.trans_le (min_le_left _ _))
      rw [h4] at h5
      rw [data_vv (fun _ => hyw.ne), (hgen h3 h4 h5).self_of_nhds]
      have h6 : lft a 0 y = a.turns := by unfold lft; rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 hyw.le))]; simp
      rw [h6]; rfl
  · have hn := nearEnd_mem S0
    rw [hc', nwrd_zero hk.1 hv a.chosen.opp (r := -nearEnd a) (D := -lam (dual d.K)) (by linarith [hn.2]) fun y hy => ?_]
    · show _ / lam (dual d.K) - 1 = _
      rw [N63_1Fin.sign_opp, neg_mul, hs, neg_one_mul, neg_neg, div_self hl.ne', sub_self]
    · rw [N63_1Fin.sign_opp] at hy
      have hy1 : a.chosen.sign * y < 0 := by linarith [hy.1]
      have hy2 : nearEnd a < a.chosen.sign * y := by linarith [hy.2]
      have h2 : a.chosen.sign * (vv a 0 y - a.port a.chosen) ∈ Ioo (nearEnd a) 0 := by
        rw [vv_off]
        split_ifs with hj
        · have h3 : 0 < a.width - a.chosen.sign * y := by linarith
          exact ⟨by rw [lt_div_iff₀ h3]; nlinarith [hn.1, hn.2], div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hy1) h3⟩
        · exact ⟨hy2, hy1⟩
      rw [data_vv (fun _ => by linarith), ((bnk_val S0 (j := 0) (Nat.zero_le _)).1 h2).self_of_nhds]
      have h6 : lft a 0 y = a.turns := by unfold lft; rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 (by linarith)))]; simp
      rw [h6, show a.k = dual d.K from rfl]
      push_cast
      rw [Nat.sub_zero]
      linear_combination (-lam (dual d.K) - a.turns * period (dual d.K)) * hs

/-- The height gap at the landing is positive. -/
theorem gap_pos {σ : Side} (hc : σ.opp = (arr d u s).chosen) (hx : 0 < σ.sign * (arr d u s).x) :
    0 < σ.sign * (arriveHeight (dual d.K) (arr d u s).index σ.opp - (arr d u s).c) := by
  have hl : 0 < lam (dual d.K) := lam_pos h.ctx.hK
  obtain ⟨X, hX⟩ := h.lan.str 0 (Nat.zero_le _)
  have h1 := hX.legal.2 σ.opp 0 le_rfl
  rw [(h.wgt_fst hc hx).1] at h1
  have h2 := (div_pos_iff_of_pos_right hl).1 (by linarith : 0 < σ.sign * (arriveHeight (dual d.K) (arr d u s).index σ.opp - (arr d u s).c) / lam (dual d.K))
  exact h2

end Hos

end IGBlueprint.Lib.N63_3Fin
