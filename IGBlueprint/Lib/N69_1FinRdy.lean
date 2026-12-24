import IGBlueprint.Lib.N69_1FinHld
import IGBlueprint.Lib.N47_2FinWalAt
import IGBlueprint.Lib.N47_4FinWst

/-!
# Node 69.1: the programs in a gap start again at every tip

`ready_fit`: in the data of a gap, the word turned to an angle in `(-π/2,π/2)` is ready at every live state, also at a tip on the real line. `life_top`: so no
strand of such a program ends before its test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N42_3Fin (hK_dual)
open IGBlueprint.Lib.N47_2Fin.Wal (near_finite far far_neBot ray_eq)

variable {K : ℝ} {b : Steps} {v : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} {i : BoundaryTurn}

/-- The heights of the two walls. -/
def Two (K : ℝ) (b : Steps) : Prop := ∀ y : ℝ, y ≠ 0 → b.value y = if y < 0 then lp (dual K) else -lp (dual K)

theorem wallB_two (hK : 4 < K) : Two K (wallB K) := by
  intro y hy
  rw [wallB, outer_crit hK hy]
  show (if y < 0 then lp (dual K) else -lp (dual K)) - π * chi (dual K) + π * chi (dual K) = _
  ring

/-- The data read at the start. -/
abbrev tb (K : ℝ) : Steps := N47_2Fin.tipSteps (dual K) ((wallB K).word (dual K) 0 0) 0

theorem tb_two (hK : 4 < K) : Two K (tb K) := by
  have hl : lam (dual K) ≠ 0 := (lam_pos (hK_dual hK).1).ne'
  intro y hy
  rw [N47_2Fin.tipSteps_value, zero_mul, sub_zero, word_two (k := dual K) (b := wallB K) (A := lp (dual K)) (B := -lp (dual K))
    (fun x hx => by rw [wallB_two hK x hx.ne, ite_eq_left hx]) (fun x hx => by rw [wallB_two hK x (ne_of_gt hx), ite_eq_right (not_lt.2 (le_of_lt hx))])]
  rcases lt_or_gt_of_ne hy with h | h
  · rw [(adj_heights _ _ _ y).1 h, ite_eq_left h]; field_simp; ring
  · rw [(adj_heights _ _ _ y).2 h, ite_eq_right (not_lt.2 h.le)]; field_simp; ring

/-- **The next strand starts.** -/
theorem ready_fit (hK : 4 < K) (hb : Two K b) (hf : Fit (dual K) b v f q w l) (hi : i ∈ v) (ha : |i.θ| < π / 2) :
    (turnW (dual K) w (i.θ - l)).ready := by
  have hk := hK_dual hK
  set k := dual K
  have hl : 0 < lam k := lam_pos hk.1
  have hc : 0 < chi k := N27_5Fin.chi_pos hk
  have e2 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
  have e4 : lp k = lam k * k / 4 := N7_4Fin.lp_eq hk.1
  have ho := turnW_ordered (k := k) hf.ord (i.θ - l)
  refine ready_iff.2 ⟨ho, fun e => ?_⟩
  obtain ⟨S, hS, h1⟩ := hf.vis
  obtain ⟨S', hS', h2⟩ := hf.flank
  have h3 : Tendsto (fun y : ℝ => |y|) (𝓝[far e 0] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := far e 0))
      rwa [abs_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← ray_eq] at hy
      exact abs_pos.2 (ray_ne hy)
  have := far_neBot e 0
  obtain ⟨x, h5, h6, hx⟩ := ((h3.eventually (cum_right (turnW k w (i.θ - l)) e 0)).and
    ((near_finite ((N7_1H.finite_marks w).union (hS.union hS')) e 0).and self_mem_nhdsWithin)).exists
  replace hx : x ∈ e.ray := by rw [ray_eq]; exact hx
  simp only [mem_union, not_or] at h6
  rw [← h5, cum_heights hk.1 ho hx (by rw [turnW_marks]; exact h6.1), turnW_heights hk.1 _ _ (ray_ne hx)]
  rcases hf.geo.bd e x hx with h7 | ⟨y, hy, h7⟩
  · refine lt_of_lt_of_le ?_ (h2 e x hx h6.2.2 h7 i hi)
    unfold avoid; linarith [hk.1]
  by_cases h8 : f (realPt x) ∈ q.trace
  · refine lt_of_lt_of_le ?_ (h2 e x hx h6.2.2 h8 i hi)
    unfold avoid; linarith [hk.1]
  have h9 := h1 e x hx h6.2.1 y h7 (h7 ▸ h8)
  rw [hb y (ray_ne hy)] at h9
  have h10 : w.heights k x + (i.θ - l) * chi k = (if y < 0 then lp k else -lp k) + i.θ * chi k := by rw [← h9]; ring
  rw [h10]
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  cases e
  · have hy' : y < 0 := N29_7Fin.mem_ray.2.1 hy
    rw [ite_eq_left hy']
    show -2 < -1 + (-1 : ℝ) * (lp k + i.θ * chi k) / lam k
    have h11 : i.θ * chi k < π / 2 * chi k := mul_lt_mul_of_pos_right a2 hc
    have h12 : (lp k + i.θ * chi k) / lam k < 1 := by rw [div_lt_one hl]; nlinarith
    rw [neg_one_mul, neg_div]; linarith
  · have hy' : 0 < y := N29_7Fin.mem_ray.1.1 hy
    rw [ite_eq_right (not_lt.2 hy'.le)]
    show -2 < -1 + (1 : ℝ) * (-lp k + i.θ * chi k) / lam k
    have h11 : -(π / 2) * chi k < i.θ * chi k := mul_lt_mul_of_pos_right a1 hc
    have h12 : -1 < (-lp k + i.θ * chi k) / lam k := by rw [lt_div_iff₀ hl]; nlinarith
    rw [one_mul]; linarith

/-- No strand ends. -/
theorem life_top (hK : 4 < K) (hb : Two K b) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π) {x : Outward}
    (hf : Fit (dual K) b v x.state.chart x.state.past x.state.w x.state.last) (hi : i ∈ v) (ha : |i.θ| < π / 2)
    (hg : N42_1Fin.Good (dual K) (x.state.turn (dual K) i.θ) (x.state.strand (dual K) i.θ)) : (x.state.strand (dual K) i.θ).life = ⊤ := by
  have hk := hK_dual hK
  by_contra hl
  replace hl := lt_top_iff_ne_top.2 hl
  set a := x.state.strand (dual K) i.θ with ha'
  have hT' : (a.life.toNNReal : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal hl.ne).le
  have h1 := (flow_fit hk hu hf hi hg.ok hT').1
  have h3 := ready_fit hK hb h1 hi ha
  rw [sub_self] at h3
  exact hg.thr hl (N42_1Fin.ready_same h3)

end IGBlueprint.Lib.N69_1Fin
