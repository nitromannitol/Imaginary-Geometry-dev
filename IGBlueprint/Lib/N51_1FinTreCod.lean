import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N49_1FinDrv

/-!
# Node 51.1, the step `CodeStep`: the cut determines its code (deterministic part)

`cut_time`: two radial paths with the same image of the arc up to `τ` and `τ'` have `τ = τ'` and, if they start at one angle, the same driver
up to `τ`. `mark_unique`: the driver determines a mark. `code_eq`: hence the cut determines the time, the side, the driver and the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH cut_trace cut_strict)
open IGBlueprint.Lib.N23_1Fin (AllGen)

theorem toH_inj {u : ℂ} (hu : u ∈ H) : Function.Injective (toH u) := (N49_1Fin.isEmb hu).injective

/-- The trace determines the domain, hence the time. -/
theorem dom_of_tips {W W' : Angle} (hA : AllGen W) (hA' : AllGen W') {s s' : ℝ≥0}
    (h : radialTip W '' Icc 0 s = radialTip W' '' Icc 0 s') : s = s' ∧ radialDomain W s = radialDomain W' s' := by
  have h1 : radialDomain W s = radialDomain W' s' := by
    rw [(hA.gen0 s).2.2.2.2.2, (hA'.gen0 s').2.2.2.2.2, h]
  exact ⟨(N49_1Fin.dom_maps hA.cont hA'.cont h1).1, h1⟩

variable {u : ℂ} {a : CircleWord} {r r' : Radial}

/-- **The cut determines the time and the driver.** -/
theorem cut_time (hu : u ∈ H) (h : Run a r) (h' : Run a r') (h0 : r.W 0 = r'.W 0) {τ τ' : ℝ≥0} (hτ' : 0 < τ')
    (e : (r.arc τ).map (diskToHalf u) = (r'.arc τ').map (diskToHalf u)) : τ = τ' ∧ ∀ s ≤ τ, r.W s = r'.W s := by
  have hi := (toH_inj hu).image_injective
  have e1 : τ = τ' ∧ radialDomain r.W τ = radialDomain r'.W τ' := by
    refine dom_of_tips h.gen h'.gen (hi ?_)
    rw [← cut_trace h.whole hu, ← cut_trace h'.whole hu, e]
  refine ⟨e1.1, fun s hs => ?_⟩
  refine N49_1Fin.drv_eq h.gen.cont h'.gen.cont h0 (T := τ) (fun t ht => ?_) hs
  rcases ht.eq_or_lt with rfl | ht
  · obtain ⟨rfl, h2⟩ := e1; exact h2
  have hp : ((r.arc t).map (diskToHalf u)).Prefix ((r'.arc τ').map (diskToHalf u)) := by
    rw [← e]; exact prefix_map (h.whole.arc_prefix ht.le) (N59_2Fin.continuous_diskToHalf u hu)
  by_cases hB : (r.arc t).map (diskToHalf u) = (r'.arc τ').map (diskToHalf u)
  · rw [← e] at hB
    have := dom_of_tips h.gen h.gen (s := t) (s' := τ) (hi (by rw [← cut_trace h.whole hu, ← cut_trace h.whole hu, hB]))
    exact absurd this.1 ht.ne
  · obtain ⟨s', -, h3⟩ := cut_strict h'.whole hu hτ' ⟨hp, hB⟩
    rw [cut_trace h.whole hu] at h3
    obtain ⟨rfl, h4⟩ := dom_of_tips h.gen h'.gen (hi h3)
    exact h4

/-- **The driver determines a mark.** -/
theorem mark_unique {W W' P P' : Angle} (hW : Continuous W) (hW' : Continuous W') (hP : Continuous P) (hP' : Continuous P') (h0 : P 0 = P' 0)
    (n : ∀ t, noCollisionTime (fun s => P s - W s) t) (n' : ∀ t, noCollisionTime (fun s => P' s - W' s) t)
    (e : ∀ t, P t = P 0 + cotInt (fun s => P s - W s) t) (e' : ∀ t, P' t = P' 0 + cotInt (fun s => P' s - W' s) t) {t : ℝ≥0}
    (h : ∀ s ≤ t, W s = W' s) : P t = P' t := by
  have hi : ∀ s : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot ((P u.toNNReal - W u.toNNReal) / 2)) volume 0 s := fun s =>
    GapContraction.intervalIntegrable_cot (X := fun s => P s - W s) (hP.sub hW) (n s)
  have hi' : ∀ s : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot ((P' u.toNNReal - W' u.toNNReal) / 2)) volume 0 s := fun s =>
    GapContraction.intervalIntegrable_cot (X := fun s => P' s - W' s) (hP'.sub hW') (n' s)
  have key := N49_1Fin.zero_of_sign (D := fun x : ℝ => P x.toNNReal - P' x.toNNReal) (t := t)
    (k := fun u : ℝ => Real.cot ((P u.toNNReal - W u.toNNReal) / 2) - Real.cot ((P' u.toNNReal - W' u.toNNReal) / 2)) t.2
    ((hi t).sub (hi' t)) (fun s hs => ?_) ?_
  · simp only [Real.toNNReal_coe] at key
    exact sub_eq_zero.1 key
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ≥0, (x : ℝ) = s := ⟨⟨s, hs.1⟩, rfl⟩
    show P _ - P' _ = _
    rw [intervalIntegral.integral_sub (hi x) (hi' x), Real.toNNReal_coe, e x, e' x, h0]
    unfold cotInt; ring
  · filter_upwards [(n t).1, (n' t).1, ae_restrict_mem measurableSet_Icc] with s h1 h2 h3
    have hs : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 h3.2
    have h4 := GapContraction.cot_half_monotone h1 h2
    have h5 := h _ hs
    have h6 : P s.toNNReal - P' s.toNNReal = P s.toNNReal - W s.toNNReal - (P' s.toNNReal - W' s.toNNReal) := by rw [h5]; ring
    show _ * (P s.toNNReal - P' s.toNNReal) ≤ 0
    rw [h6, mul_comm]
    exact h4.trans (by nlinarith [sq_nonneg (P s.toNNReal - W s.toNNReal - (P' s.toNNReal - W' s.toNNReal))])

/-- **The side is read from the first mark.** -/
theorem side_iff (h : Run a r) {τ : ℝ≥0} (hτ : r.allFused a τ) : ∃ P : Angle, Continuous P ∧ P 0 = r.W 0 ∧
    (∀ t, noCollisionTime (fun s => P s - r.W s) t) ∧ (∀ t, P t = P 0 + cotInt (fun s => P s - r.W s) t) ∧
    (r.fullFusion a τ ↔ P τ = r.W τ) := by
  obtain ⟨i, j, oi, -, hM, -⟩ := h.marks
  refine ⟨r.V i.val, hM.contP, hM.startP, hM.ncP, hM.eqP, ?_⟩
  have g : ∀ t, r.gap a i t = r.V i.val t - r.W t := fun t => by unfold Radial.gap; rw [oi, add_zero]
  constructor
  · intro h1; have := h1 i; rw [g] at this; linarith
  · intro h1
    refine hτ.resolve_right fun h2 => ?_
    have := h2 i
    rw [g, h1, sub_self] at this
    unfold fullTurn at this
    linarith [Real.pi_pos]

/-- The two sides agree. -/
theorem side_eq (h : Run a r) (h' : Run a r') (h0 : r.W 0 = r'.W 0) {τ : ℝ≥0} (hτ : r.allFused a τ) (hτ' : r'.allFused a τ)
    (e : ∀ s ≤ τ, r.W s = r'.W s) : r.fullFusion a τ ↔ r'.fullFusion a τ := by
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := side_iff h hτ
  obtain ⟨P', q1, q2, q3, q4, q5⟩ := side_iff h' hτ'
  rw [p5, q5, mark_unique h.gen.cont h'.gen.cont p1 q1 (by rw [p2, q2, h0]) p3 q3 p4 q4 e, e τ le_rfl]

/-- The chart depends on the driver up to the time only. -/
theorem KK_congr {W W' : Angle} {t : ℝ≥0} (h : ∀ s ≤ t, W s = W' s) : KK u W t = KK u W' t := by
  have h1 : radialInv W t = radialInv W' t := N23_1.radialInv_eq_of_prefix fun s hs => h s hs
  unfold KK GG; rw [h1, h t le_rfl]

/-- **The cut determines its code.** -/
theorem code_eq {K : ℝ} {w : Word} {q : ℂ} {g g' : HField} (hq : q ∈ H) (h : Run (w.circular K q) (radialTarget K w q g))
    (h' : Run (w.circular K q) (radialTarget K w q g')) (h0 : (radialTarget K w q g).W 0 = (radialTarget K w q g').W 0)
    (e : Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q)) : Fusion.code (fusedAt K w g q) = Fusion.code (fusedAt K w g' q) := by
  have v := (N49_3Fin.halfStep (fusedAt K w g q) hq h).1
  have v' := (N49_3Fin.halfStep (fusedAt K w g' q) hq h').1
  obtain ⟨e1, e2⟩ := cut_time hq h h' h0 v'.1 e
  set τ := Fusion.time (fusedAt K w g q) with hτ
  set τ' := Fusion.time (fusedAt K w g' q) with hτ'
  have e1 : τ = τ' := e1
  have a1 : (radialTarget K w q g).allFused (w.circular K q) τ := v.2.1.1
  have a2 : (radialTarget K w q g').allFused (w.circular K q) τ := by rw [e1]; exact v'.2.1.1
  have e3 := side_eq h h' h0 a1 a2 e2
  have e4 : Fusion.side (fusedAt K w g q) = Fusion.side (fusedAt K w g' q) := by
    show (if (radialTarget K w q g).fullFusion (w.circular K q) τ then Side.right else Side.left) =
      if (radialTarget K w q g').fullFusion (w.circular K q) τ' then Side.right else Side.left
    rw [← e1]
    by_cases h1 : (radialTarget K w q g).fullFusion (w.circular K q) τ
    · rw [ite_eq_left h1, ite_eq_left (e3.1 h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (e3.2 h2)]
  have e5 : Fusion.W (fusedAt K w g q) = Fusion.W (fusedAt K w g' q) := by
    show (radialTarget K w q g).W τ = (radialTarget K w q g').W τ'
    rw [← e1]; exact e2 τ le_rfl
  have e6 : Fusion.chart (fusedAt K w g q) = Fusion.chart (fusedAt K w g' q) := by
    show KK q (radialTarget K w q g).W τ = KK q (radialTarget K w q g').W τ'
    rw [← e1]; exact KK_congr e2
  unfold Fusion.code
  rw [e, e4, e5, e6, ← hτ, ← hτ', e1]

end IGBlueprint.Lib.N51_1Fin.Tre
