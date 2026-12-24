import IGBlueprint.Lib.N57_1FinCon
import IGBlueprint.Lib.N16_1FinHit

/-!
# Node 57.1: the boundary chord of the root word has early cuts

`early_right`: for the word `(0; b)` with `b` above the critical weight the left walk has right weight `κ/2 - 2`, so it misses the right ray, and the
right walk is a chord in its single pocket with left weight `-κ/2`. The two walks meet near infinity, and these points are cuts of the path.
`chordStep`: the other word by reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin IGBlueprint.Lib.N17_3Fin
open QuantumZipper (chiC)

variable {K b : ℝ}

/-- The two weights in the walk picture of the word `(0; b)`. -/
theorem weights (hK : narrow K) :
    (sleLambda K * (0 - crit K - 1) + ang .left * chiC (dual K)) / sleLambda (dual K) - 1 = avoid (dual K) ∧
      (ang .left - ang .right) * chi (dual K) / lam (dual K) - 2 = -dual K / 2 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := N17_1Fin.lam_pos (dual_pos' hK0)
  have h1 := half_chi hK0
  have h2 := chi_eq hK0
  have h3 := lam_eq hK0
  have h4 := chi_crit hK0
  have hd : dual K * K = 16 := by unfold dual; field_simp
  constructor
  · rw [sub_eq_iff_eq_add, div_eq_iff hl.ne']
    have e : ang .left = Real.pi / 2 := by simp [ang, Side.sign]
    rw [e]
    have h5 : sleLambda K * (0 - crit K - 1) + Real.pi / 2 * chiC (dual K) = sleLambda (dual K) - (crit K + 2) * sleLambda K := by
      linear_combination h1
    rw [h5, ← h4, h2]
    unfold avoid; ring
  · have e : ang .left - ang .right = Real.pi := by simp [ang, Side.sign]; ring
    rw [e]
    have h5 : Real.pi * chi (dual K) = (2 - dual K / 2) * lam (dual K) := h2
    rw [h5, mul_div_assoc, div_self (show lam (dual K) ≠ 0 from hl.ne')]; ring

/-- **The chord with word `(0; b)`.** -/
theorem early_right (hK : narrow K) (hr : crit K < b) : ∀ᵐ c ∂adjLaw K 0 b, Early c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hk2 : 2 < dual K := by
    unfold dual; rw [lt_div_iff₀ hK0]; linarith [hK.2]
  have hc := crit_gt hK
  have hl : crit K < 0 := crit_lt hK
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_frame hK.1 (duo_valid (K := K) (l := 0) (r := b))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left hl.le hr.le (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := wall_legal hK .right hl.le hr.le (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := 0) (r := b) .left
  have w2 := wall_word (K := K) (l := 0) (r := b) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law hK p1 p2 w1 f1
  have hang : ang .right < ang .left := by simp [ang, Side.sign]; linarith [Real.pi_pos]
  obtain ⟨-, ⟨M, hM, hR⟩, -⟩ := N27_4Fin.pair_law hk F.valid hang (by rw [w1]; exact N7_1.legal_adj p1 p2)
    (by rw [w2]; exact N7_1.legal_adj q1 q2) f1 g1
  obtain ⟨e1, e2⟩ := weights hK
  have hfar : ∀ᵐ ω ∂P, FarContact (lineOf Γ ζ ω) (lineOf Δ ξ ω) := by
    refine pair_far (b := (ang .left - ang .right) * chi (dual K) / lam (dual K) - 2) hk p1 e1.ge p2 q2 ?_ ?_ m1 (R := lineOf Δ ξ)
      ⟨M, hM, hR.mono fun c h => by rw [← w2]; exact h.1⟩
    · rw [e2]; linarith [hk.2]
    · rw [e2]; unfold avoid; linarith
  have hhalf : ∀ᵐ ω ∂P, halfChord (X ω).path := by
    have h1 := N16_1Fin.ae_halfChord hK0 (show (-2 : ℝ) < 0 by norm_num) (show -2 < b by linarith)
    rw [show adjLaw K 0 b = P.map fun ω => (X ω).path from F.law.symm] at h1
    exact ae_of_ae_map F.meas h1
  have hex := N17_2Rev.continuous_exchange
  have hpath : ∀ᵐ ω ∂P, Early (X ω).path := by
    filter_upwards [f2, g2, F.front (by linarith [hK.1]), hfar, hhalf] with ω a1 a2 ⟨L, R, a3, a4, a5⟩ a6 a7
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    have h1 : Early ((X ω).path.map exchange) := by
      refine early_of a3.order ?_ ?_ a6
      · rw [N6_3Fin.map_start_of hex, a7.1]; exact N6_3.exchange_zero
      · rw [N6_3Fin.map_finish_of hex, a7.2.1]; exact N7_1C.exchange_pole
    have h2 := early_map hex.continuousOn (fun x _ y _ e => by
      rw [← N3_2.exchange_exchange x, ← N3_2.exchange_exchange y, e]) h1
    rwa [exch_exch] at h2
  have e : adjLaw K 0 b = P.map (F.meas.mk _) := F.law.symm.trans (Measure.map_congr F.meas.ae_eq_mk)
  rw [e]
  refine AeFactor.ae_map_of_ae F.meas.measurable_mk ?_
  filter_upwards [hpath, F.meas.ae_eq_mk] with ω h1 h2
  rw [← h2]; exact h1

/-- **`ChordStep`.** -/
theorem chordStep : ChordStep := by
  intro K s hK
  have hK0 : 0 < K := by linarith [hK.1]
  have hb : crit K < K - 6 := by unfold crit; linarith [hK.1]
  have h := early_right hK hb
  cases s
  · show ∀ᵐ c ∂adjLaw K (K - 6) 0, Early c
    have p := N3_2.prob_adj hK0 0 (K - 6)
    rw [← N3_2.adj_mirror K (K - 6) 0 hK0]
    refine AeFactor.ae_map_of_ae (N61_1.measurable_cmap N3_2.continuous_mirror) ?_
    filter_upwards [h] with c hc
    exact early_map N3_2.continuous_mirror.continuousOn N15_3S.mirror_injective.injOn hc
  · exact h

end IGBlueprint.Lib.N57_1Fin
