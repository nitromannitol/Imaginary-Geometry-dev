import IGBlueprint.Lib.N28_1FinStop
import IGBlueprint.Lib.N72_3FinRooRst
import IGBlueprint.Lib.N21_3Stop

/-!
# Node 72.4: the first full turn of the plane ray

`hs N e`: the first time after zero at which the gap of the ray is a full turn, cut at `N`. It is a stopping time of the record (`stop_hs`), and below the
threshold the gap reaches a full turn (`ae_turn_hit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_1Fin (inn inn_V Hist known_past recordStop_of_known ae_inn_mem known_empty known_univ)
open IGBlueprint.Lib.N20_1 (levelStop levelStop_le_iff levelStop_le exists_visit_iff_samples)

/-- The first time after zero at which the gap is a full turn. -/
def hs (N : ℕ) (e : PlaneRay) : ℝ := levelStop 0 0 N (inn e 0)

theorem inn_gap (e : PlaneRay) (t : ℝ≥0) : (inn e 0).oneGap t = 2 * π - e.X t := by
  have := inn_V e 0 t
  rw [zero_add] at this; exact this

theorem inn_cont {e : PlaneRay} (h : N21_3.PassiveFrom e.U e.X 0) : Continuous (inn e 0).oneGap := by
  have h1 : Continuous fun t : ℝ≥0 => e.X (0 + t) := h.1
  have e1 : (inn e 0).oneGap = fun t : ℝ≥0 => 2 * π - e.X (0 + t) := by funext t; rw [inn_gap, zero_add]
  rw [e1]; exact continuous_const.sub h1

theorem hs_nonneg (N : ℕ) (e : PlaneRay) : 0 ≤ hs N e := NNReal.coe_nonneg _

/-- Before the threshold `hs` is the first time at the full turn. -/
theorem hs_spec {e : PlaneRay} (hc : Continuous (inn e 0).oneGap) {N : ℕ} (h : hs N e < N) :
    e.X (hs N e) = fullTurn ∧ ∀ s, 0 ≤ s → s < hs N e → e.X s ≠ fullTurn := by
  have hlt : levelStop 0 0 N (inn e 0) < N := by unfold hs at h; exact_mod_cast h
  obtain ⟨u, hu, hub⟩ := (levelStop_le_iff hc hlt).1 le_rfl
  have h1 : levelStop 0 0 N (inn e 0) ≤ u := (levelStop_le_iff hc (hu.2.trans_lt hlt)).2 ⟨u, ⟨hu.1, le_rfl⟩, hub⟩
  have h2 : u = levelStop 0 0 N (inn e 0) := le_antisymm hu.2 h1
  refine ⟨?_, fun s h0 h3 h4 => ?_⟩
  · rw [h2, inn_gap] at hub
    show e.X (levelStop 0 0 N (inn e 0) : ℝ≥0) = 2 * π
    linarith
  · have h5 : s.toNNReal < levelStop 0 0 N (inn e 0) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h0]; exact h3
    refine absurd ((levelStop_le_iff hc (h5.trans hlt)).2 ⟨s.toNNReal, ⟨zero_le, le_rfl⟩, ?_⟩) (not_le.2 h5)
    rw [inn_gap, Real.coe_toNNReal _ h0, h4]
    show 2 * π - 2 * π = 0; ring

theorem stop_hs {p : Seed} (hp : p.good) (N : ℕ) : RecordStop p.rayLaw PlaneRay.past (hs N) := by
  have hcont : ∀ᵐ e ∂p.rayLaw, Continuous (inn e 0).oneGap := (N21_3.ae_passive p hp).mono fun e h => inn_cont (h.2 0)
  refine recordStop_of_known fun t => ?_
  rcases lt_or_ge t 0 with h0 | h0
  · refine ⟨∅, @MeasurableSet.empty _ (observed fun a : PlaneRay => a.past t), .of_forall fun e => ?_⟩
    simpa using h0.trans_le (hs_nonneg N e)
  rcases lt_or_ge t N with hN | hN
  · set u : ℝ≥0 := t.toNNReal with hu
    have hut : (u : ℝ) = t := Real.coe_toNNReal _ h0
    let σ : ℚ → ℝ≥0 := fun q => min u (max 0 (q : ℝ).toNNReal)
    let C : Set Hist := {y | ∀ n : ℕ, ∃ q : ℚ, |2 * π - (y (σ q)).2.1 - 0| ≤ 1 / ((n : ℝ) + 1)}
    have hC : MeasurableSet C := by
      have e1 : C = ⋂ n : ℕ, ⋃ q : ℚ, {y : Hist | |2 * π - (y (σ q)).2.1 - 0| ≤ 1 / ((n : ℝ) + 1)} := by ext y; simp [C]
      rw [e1]
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
      have hm : Measurable fun y : Hist => (y (σ q)).2.1 := (measurable_pi_apply ((σ q : ℝ≥0) : ℝ)).snd.fst
      exact measurableSet_le (((measurable_const.sub hm).sub measurable_const).abs) measurable_const
    obtain ⟨E, hE, h1⟩ := known_past (P := p.rayLaw) hC t
    refine ⟨E, hE, ?_⟩
    filter_upwards [h1, hcont] with e h2 h3
    rw [← h2]
    have hlt : u < (N : ℝ≥0) := by rw [← NNReal.coe_lt_coe, hut]; exact_mod_cast hN
    have h4 : hs N e ≤ t ↔ levelStop 0 0 N (inn e 0) ≤ u := by
      rw [← hut]; exact NNReal.coe_le_coe
    show hs N e ≤ t ↔ e.past t ∈ C
    rw [h4, levelStop_le_iff h3 hlt]
    refine (exists_visit_iff_samples h3 (zero_le : (0 : ℝ≥0) ≤ u) 0).trans ?_
    refine forall_congr' fun n => exists_congr fun q => ?_
    have h5 : (inn e 0).oneGap (σ q) = 2 * π - ((e.past t) (σ q)).2.1 := by
      rw [inn_gap]
      show _ = 2 * π - e.X (min ((σ q : ℝ≥0) : ℝ) t)
      rw [min_eq_left (by rw [← hut]; exact NNReal.coe_le_coe.2 (min_le_left _ _))]
    rw [← h5]; exact Iff.rfl
  · refine ⟨univ, @MeasurableSet.univ _ (observed fun a : PlaneRay => a.past t), .of_forall fun e => ?_⟩
    have : hs N e ≤ t := (show ((levelStop 0 0 N (inn e 0) : ℝ≥0) : ℝ) ≤ N by exact_mod_cast levelStop_le 0 0 N (inn e 0)).trans hN
    simpa using this

theorem meas_gap (u : ℝ≥0) : Measurable fun r : Radial => r.oneGap u := by
  have hm : Measurable fun r : Radial => (r.past u) := N20_1Z.measurable_past u
  have h1 : Measurable fun z : N20_1Z.Hist => z.2.1 0 u - z.1 u := by fun_prop
  have h2 : (fun r : Radial => r.oneGap u) = (fun z : N20_1Z.Hist => z.2.1 0 u - z.1 u) ∘ fun r => r.past u := by
    funext r; simp [Radial.oneGap, Radial.past]
  rw [h2]; exact h1.comp hm

/-- **The ray makes a full turn after zero.** -/
theorem ae_turn_hit {p : Seed} (hp : p.good) (hav : p.ρ < avoid p.q) : ∀ᵐ e ∂p.rayLaw, ∃ N : ℕ, hs N e < N := by
  have hP := N24_5.planeLaw_rayLaw hp
  let S : Set Radial := ⋃ N : ℕ, {r | ∀ n : ℕ, ∃ q : ℚ, |r.oneGap (min (N : ℝ≥0) (max 0 (q : ℝ).toNNReal)) - 0| ≤ 1 / ((n : ℝ) + 1)}
  have hS : MeasurableSet S := by
    refine MeasurableSet.iUnion fun N => ?_
    have e1 : {r : Radial | ∀ n : ℕ, ∃ q : ℚ, |r.oneGap (min (N : ℝ≥0) (max 0 (q : ℝ).toNNReal)) - 0| ≤ 1 / ((n : ℝ) + 1)} =
      ⋂ n : ℕ, ⋃ q : ℚ, {r : Radial | |r.oneGap (min (N : ℝ≥0) (max 0 (q : ℝ).toNNReal)) - 0| ≤ 1 / ((n : ℝ) + 1)} := by ext r; simp
    rw [e1]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_le (((meas_gap _).sub measurable_const).abs) measurable_const
  have key : ∀ r : Radial, Continuous r.oneGap → (r ∈ S ↔ ∃ t, r.oneGap t = 0) := fun r hr => by
    constructor
    · intro h
      obtain ⟨N, hN⟩ := mem_iUnion.1 h
      obtain ⟨u, -, hu⟩ := (exists_visit_iff_samples hr (zero_le : (0 : ℝ≥0) ≤ N) 0).2 hN
      exact ⟨u, hu⟩
    · rintro ⟨t, ht⟩
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨N, (exists_visit_iff_samples hr (zero_le : (0 : ℝ≥0) ≤ N) 0).1 ⟨t, ⟨zero_le, hN⟩, ht⟩⟩
  have h1 := ae_inn_mem hp.2 hP hS fun w x hx => by
    have hc : ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w x, Continuous r.oneGap ∧ r.oneGap 0 = x := (N38_6Fin.gap_moves hp.1 hp.2 hx).mono fun r h => ⟨h.1, h.2.1⟩
    rcases hx.1.eq_or_lt with h0 | h0
    · filter_upwards [hc] with r h
      exact (key r h.1).2 ⟨0, by rw [h.2, ← h0]⟩
    · filter_upwards [hc, N72_3Fin.Roo.ae_hits (w := w) (μ := -p.μ) hp.1 hp.2 hav hx h0] with r h h2 using (key r h.1).2 h2
  filter_upwards [h1, N21_3.ae_passive p hp] with e h2 h3
  have h4 := h2 0
  rw [Rat.cast_zero] at h4
  have hc := inn_cont (h3.2 0)
  obtain ⟨t, ht⟩ := (key _ hc).1 h4
  obtain ⟨N, hN⟩ := exists_nat_gt t
  refine ⟨N, ?_⟩
  have := ((levelStop_le_iff hc hN).2 ⟨t, ⟨zero_le, le_rfl⟩, ht⟩).trans_lt hN
  unfold hs; exact_mod_cast this

end IGBlueprint.Lib.N72_4Fin
