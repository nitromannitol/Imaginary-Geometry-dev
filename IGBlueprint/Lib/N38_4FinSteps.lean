import IGBlueprint.Lib.N38_4FinDefs
import IGBlueprint.Lib.N38_1FinCo
import IGBlueprint.Lib.N16_1FinRev
import IGBlueprint.Lib.N17_3FinCrit

/-!
# Node 38.4: the facts on the critical chord

`critical_facts`: the critical chord fills the real line (`N19_1Cor.fill_facts`). `frontStep`: first visits are ordered.
`back_of_star`: the order for the reversed path gives `Back`. `backStep`: with the reversal of 17.3. `onceStep`: 15.3.
`twiceStep`: no piece lies on a simple curve (15.1), so repeated points are dense on both shores (`dense_of` of 38.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)

variable {K : ℝ}

theorem crit_gt (hK : narrow K) : -2 < crit K := by
  have := hK.1
  unfold crit
  linarith

theorem critical_filling (hK : narrow K) : (Word.adjacent (crit K) (crit K)).filling K :=
  ⟨N7_1.legal_adj (crit_gt hK) (crit_gt hK), fun s r hr => by
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩

theorem critical_ready (hK : narrow K) : (Word.adjacent (crit K) (crit K)).ready :=
  N5_2.ready_of_legal (N7_1.legal_adj (crit_gt hK) (crit_gt hK))

theorem critical_facts (hK : narrow K) : ∀ᵐ c ∂critical K, N19_1Cor.Facts c :=
  N19_1Cor.fill_facts hK.1 (critical_filling hK)

theorem ne_ends {c : Curve} (h : N19_1Cor.Facts c) : c.start ≠ c.finish := by
  rw [h.half.1, h.half.2.1]
  exact OnePoint.coe_ne_infty _

theorem front_of_facts {c : Curve} (h : N19_1Cor.Facts c) : Front c := by
  intro s x hx y hy hxy t ht
  have ho : (y < x ∧ x < 0) ∨ (0 < x ∧ x < y) := by
    cases s with
    | right =>
      have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hy' : 0 < y := by simpa [Side.ray, Side.sign] using hy
      rw [abs_of_pos hx', abs_of_pos hy'] at hxy
      exact Or.inr ⟨hx', hxy⟩
    | left =>
      have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
      have hy' : y < 0 := by simpa [Side.ray, Side.sign] using hy
      rw [abs_of_neg hx', abs_of_neg hy'] at hxy
      exact Or.inl ⟨by linarith, hx'⟩
  obtain ⟨u, hu, h1, h2⟩ := h.run_order ho t.2 ((N17_2Chart.run_coe c t).trans ht)
  exact ⟨⟨u, hu⟩, h1, (N17_2Chart.run_coe c ⟨u, hu⟩).symm.trans h2⟩

/-- **The order of the visits.** -/
theorem frontStep : FrontStep := fun _ hK => (critical_facts hK).mono fun _ => front_of_facts

/-- The order of the visits of the reversed path. -/
theorem back_of_star {c : Curve} (h0 : c.start ≠ c.finish) (h : Front (starPath c)) : Back c := by
  intro s x hx y hy hxy t ht
  obtain ⟨x0, hx'⟩ := N3_2.anti_ray hx
  obtain ⟨y0, hy'⟩ := N3_2.anti_ray hy
  have hlt : |y⁻¹| < |x⁻¹| := by
    rw [abs_inv, abs_inv]
    exact inv_strictAnti₀ (abs_pos.2 x0) hxy
  set p : RawCurve := N1_1.rawMap N3_2.iso_anti (N17_2Rev.revRaw c.rep) with hp
  have hv : ∀ u, p u = antiExchange (c.rep (unitInterval.symm u)) := fun u => by
    rw [hp, N1_1.rawMap_apply, N17_2Rev.revRaw_apply]
  have hL : 0 < Curve.clock p 1 := N15_1.clock_pos_of fun he => by
    rw [hv, hv, unitInterval.symm_zero, unitInterval.symm_one] at he
    have := N3_2.anti_invol.injective he
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
    exact h0 this.symm
  have hr : ∀ u, (starPath c).rep (N4_3Rep.Phi p u) = p u := fun u => by
    rw [N3_2.star_raw, ← N17_2Chart.run_coe]
    exact N42_1Fin.run_Phi' hL u
  obtain ⟨v, v1, v2⟩ := h s y⁻¹ hy' x⁻¹ hx' hlt (N4_3Rep.Phi p (unitInterval.symm t)) (by
    rw [hr, hv, unitInterval.symm_symm, ht, N3_2.anti_real x0])
  obtain ⟨u, rfl⟩ := N4_3Rep.Phi_surj p hL v
  rw [hr, hv, ← N3_2.anti_real y0] at v2
  have h2 : c.rep (unitInterval.symm u) = realPt y := N3_2.anti_invol.injective v2
  refine ⟨unitInterval.symm u, ?_, h2⟩
  by_contra hn
  have h3 : unitInterval.symm t ≤ u := by
    have : ((unitInterval.symm u : unitInterval) : ℝ) < t := not_le.1 hn
    show ((unitInterval.symm t : unitInterval) : ℝ) ≤ u
    rw [unitInterval.coe_symm_eq] at this ⊢
    linarith
  have h4 := N4_3Rep.eq_of_Phi_eq p hL (le_antisymm v1 (N4_3Rep.Phi_mono p h3))
  rw [hv, hv, unitInterval.symm_symm, h2, ht] at h4
  have h5 : y = x := Complex.ofReal_injective (OnePoint.coe_injective (N3_2.anti_invol.injective h4))
  rw [h5] at hxy
  exact lt_irrefl _ hxy

/-- **The order of the visits after reversal.** -/
theorem backStep : BackStep := by
  intro hF K hK
  have h1 := hF K hK
  rw [← N17_3Fin.crit_star hK] at h1
  filter_upwards [ae_of_ae_map N3_2.measurable_starPath.aemeasurable h1, critical_facts hK] with c h2 h3
  exact back_of_star (ne_ends h3) h2

/-- A fixed point of a shore is visited once. -/
theorem visits_one (hK : narrow K) (s : Side) {x : ℝ} (hx : x ∈ s.ray) :
    ∀ᵐ c ∂critical K, c.visits (realPt x) = 1 := by
  have ho : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hc : IsConnected s.ray := by
    cases s with
    | right =>
      have : Side.right.ray = Ioi 0 := by ext t; simp [Side.ray, Side.sign]
      rw [this]; exact isConnected_Ioi
    | left =>
      have : Side.left.ray = Iio 0 := by ext t; simp [Side.ray, Side.sign]
      rw [this]; exact isConnected_Iio
  refine ((N15_3Ret.n15_3_of_band K hK _ (critical_ready hK) ((critical_facts hK).mono fun c hc => hc.half.2.1)
    s s.ray Subset.rfl ((critical_facts hK).mono fun c hc t _ => hc.real t)
    (fun w' hw' hq => (N15_1.chord_clauses_gt4 K hK.1 w' hw').mono fun c hc => (hc.2 hq).2.2))
    s.ray Subset.rfl ho hc ?_ x hx).2.mono fun c hc => hc.1
  refine Set.disjoint_left.2 fun t ht hm => ?_
  have h1 := N15_5Fin.adjacent_marks _ _ hm
  rw [mem_singleton_iff] at h1
  exact (N3_2.anti_ray ht).1 h1

/-- **Rational points are visited once.** -/
theorem onceStep : OnceStep := by
  intro K hK
  refine ae_all_iff.2 fun q => ?_
  by_cases hq : (q : ℝ) = 0
  · exact Eventually.of_forall fun _ h => absurd hq h
  obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hq
  filter_upwards [visits_one hK s hs] with c hc _ t u ht hu
  have h1 := encard_le_one_iff.1 (show (c.times (realPt q)).encard ≤ 1 from hc.le)
  exact Subtype.ext (h1 t u ⟨t.2, (N17_2Chart.run_coe c t).trans ht⟩ ⟨u.2, (N17_2Chart.run_coe c u).trans hu⟩)

/-- **There are repeated points on both shores.** -/
theorem twiceStep : TwiceStep := by
  intro K hK
  filter_upwards [critical_facts hK, N15_1.chord_clauses_gt4 K hK.1 _ (critical_ready hK)] with c h1 h2 e
  have hne : e.physicalRay.Nonempty := by
    cases e
    · exact ⟨_, -1, by simp [Side.ray, Side.sign], rfl⟩
    · exact ⟨_, 1, by simp [Side.ray, Side.sign], rfl⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, hy, hr⟩ := closure_nonempty_iff.1 ⟨z, N38_1Fin.dense_of (ne_ends h1) h2.1 h1.real e hz⟩
  have h3 : ((2 : ℕ) : ℕ∞) ≤ c.visits y := N38_1Fin.visits_of_many hy
  exact ⟨y, hr, lt_of_lt_of_le (by norm_num) h3⟩

end IGBlueprint.Lib.N38_4Fin
