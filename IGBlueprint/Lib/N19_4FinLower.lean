import IGBlueprint.Lib.N19_4FinLine

/-!
# Node 19.4: weights above the critical one

`lower`: for `K > 4` the chord of weights `(l; r)` is symmetric exactly when the chord of the weights
`(min l d; min r d)`, `d = K/2 - 4`, is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N3_2 (starPath measurable_starPath)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {K l r : ℝ}

/-- **Two weights above the critical one.** -/
theorem lower_two (hK : 4 < K) (hl : crit K < l) (hr : crit K < r) : Sym K l r ↔ Sym K (crit K) (crit K) := by
  have hK0 : 0 < K := by linarith
  have hk := N19_1Cor.dual_flow hK
  have hc : -2 < crit K := by unfold crit; linarith
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := duo_legal hK .left (hc.trans hl) (hc.trans hr) (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := duo_legal hK .right (hc.trans hl) (hc.trans hr) (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  have w2 := wall_word (K := K) (l := l) (r := r) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line' hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line' hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law' hK p1 p2 w1 f1
  have m2 := line_law' hK q1 q2 w2 g1
  have hang : ang .right < ang .left := by simp [ang, Side.sign]; linarith [Real.pi_pos]
  obtain ⟨hD, hcond, -⟩ := N27_4Fin.pair_law hk F.valid hang (by rw [w1]; exact N7_1.legal_adj p1 p2)
    (by rw [w2]; exact N7_1.legal_adj q1 q2) f1 g1
  have hw : ∀ᵐ ω ∂P, N17_3Fin.Walls K (duo K l r) X E (fun ω => (lineOf Γ ζ ω, lineOf Δ ξ ω)) ω := by
    filter_upwards [f2, g2, F.front hK] with ω a1 a2 ⟨L, R, a3, a4, a5⟩
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    exact ⟨a1.1, a2.1, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, Shows K (duo K l r) E (crit K) (crit K) ω := by
    filter_upwards [f2, g2, hw] with ω a1 a2 a3
    refine ⟨fun p hp _ => ?_, fun p hp _ => ?_⟩
    · rw [ite_eq_left (a2.2.1 (a3.2.2.2.2.symm ▸ hp))]; ring
    · rw [ite_eq_left (a1.2.1 (a3.2.2.2.1.symm ▸ hp))]; ring
  have hlam : 0 < lam (dual K) := lam_pos hk.1
  have hD' := div_pos hD hlam
  obtain ⟨M, hM, hR⟩ := hcond
  exact chord_iff hK hc hc (by linarith) F hv (m1.1.prodMk m2.1) hw
    (pair_star (b := (ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) hk p1 p2 q1 q2 (by linarith) m1
      (R := lineOf Δ ξ) ⟨M, hM, hR.mono fun c h => by rw [← w2]; exact h.1⟩)

/-- **One weight above the critical one.** -/
theorem lower_one (hK : 4 < K) (hl : -2 < l) (hl' : l ≤ crit K) (hr : crit K < r) :
    Sym K l r ↔ Sym K l (crit K) := by
  have hK0 : 0 < K := by linarith
  have hk := N19_1Cor.dual_flow hK
  have hc : -2 < crit K := by unfold crit; linarith
  have hlam := lam_pos hK0
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj hl (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := duo_legal hK .left hl (hc.trans hr) (by simp) fun _ => hr
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line' hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  have m1 := line_law' hK p1 p2 w1 f1
  have hR : InteractingSLE.PiecewiseConstantBoundaryData.rightLim (duo K l r).value 0 = sleLambda K * (l - crit K - 1) :=
    N16_1Fin.rightLim_of_eq (v := 1) one_pos fun x hx => duo_right hx.1
  have hL : InteractingSLE.PiecewiseConstantBoundaryData.leftLim (duo K l r).value 0 =
      sleLambda K * (crit K + 1 - r) :=
    N16_1Fin.leftLim_of_eq (u := -1) (by norm_num) fun x hx => duo_left hx.2
  have hd := dead_right hK F (by rw [hR]; nlinarith) (by rw [hL]; nlinarith) fun x hx => by
    have h := (Finset.mem_filter.1 hx).1
    have : x = 0 := by simpa [duo] using h
    exact this.le
  have hw : ∀ᵐ ω ∂P, N17_3Fin.Walls K (duo K l r) X E (fun ω => (lineOf Γ ζ ω, alongRay .right)) ω := by
    filter_upwards [f2, F.front hK, hd] with ω a1 ⟨L, R, a3, a4, a5⟩ a6
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := right_wall a3 (a5 ▸ a6.1)
    exact ⟨a1.1, N17_1Fin.ray_good, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, Shows K (duo K l r) E l (crit K) ω := by
    filter_upwards [f2, hw, hd] with ω a1 a3 a4
    refine ⟨fun p hp hn => ?_, fun p hp _ => ?_⟩
    · have hp0 : p ≠ 0 := by
        rintro rfl
        refine hn (a3.2.2.2.1 ▸ ?_)
        show pt 0 ∈ (lineOf Γ ζ ω).trace
        rw [← a3.1.2.1]; exact N15_8Fin.start_mem _
      have h1 : p ∈ (alongRay .right).finiteTrace := a3.2.2.2.2.symm ▸ hp
      rw [ray_finite] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      rw [ite_eq_right fun h => hp0 (a4.2 _ h), Complex.ofReal_re]
      exact duo_right (lt_of_le_of_ne hx fun h => hp0 (by rw [← h, Complex.ofReal_zero]))
    · rw [ite_eq_left (a1.2.1 (a3.2.2.2.1.symm ▸ hp))]; ring
  refine chord_iff hK hl hc (by linarith) F hv (m1.1.prodMk aemeasurable_const) hw ?_
  have hS := measurable_starPath
  have hq : Measurable fun c : Curve => (c, alongRay .right) := measurable_id.prodMk measurable_const
  have e : P.map (fun ω => (lineOf Γ ζ ω, alongRay .right)) = (P.map (lineOf Γ ζ)).map fun c => (c, alongRay .right) := by
    rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable m1.1]; rfl
  rw [e, m1.2, Measure.map_map (hS.prodMap hS) hq]
  have e2 : Prod.map starPath starPath ∘ (fun c : Curve => (c, alongRay .right)) =
      (fun c => (c, alongRay .right)) ∘ starPath := by
    funext c
    exact Prod.ext rfl ray_star
  rw [e2, ← Measure.map_map hq hS, adj_star hk p1 p2]

theorem sym_swap (hK : 0 < K) : Sym K l r ↔ Sym K r l := ⟨mirror_star hK, mirror_star hK⟩

/-- **Weights above the critical one act as the critical one.** -/
theorem lower : Lower := by
  intro K l r hK hl hr
  have hK0 : 0 < K := by linarith
  rcases le_or_gt l (crit K) with h1 | h1 <;> rcases le_or_gt r (crit K) with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2.le]; exact lower_one hK hl h1 h2
  · rw [min_eq_right h1.le, min_eq_left h2, sym_swap hK0, lower_one hK hr h2 h1, sym_swap hK0]
  · rw [min_eq_right h1.le, min_eq_right h2.le]; exact lower_two hK h1 h2

end IGBlueprint.Lib.N19_4Fin
