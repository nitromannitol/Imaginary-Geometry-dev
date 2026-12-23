import IGBlueprint.Lib.N44_2FinBnk

/-!
# Node 44.2, step `EdgeStep`: the value on the first arc of the left arm

`west_main`: the mean of the field given the first arc, in a chart `F` of a part of the complement which touches the arc at `u` and the
real line at a later point `v`, with the argument normalised at `v`, has the limit `lam K` at `u`. The two cases of `hc` are the two
cases of the terminal index.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst IGBlueprint.Lib.N43_5Fin
open QuantumZipper (Hbar)

/-- The finite trace of the other arm. -/
theorem other_curve {C c : Curve} {zz : ℂ} {xx q : ℝ} (hC : C.trace ⊆ closure half \ {pole}) (hs : C.start = pt zz) (hf : C.finish = realPt q)
    (hne : q ≠ xx) (hm : ∀ v ∈ C.finiteTrace, v ∈ c.finiteTrace → v = zz) : Other c zz xx q C.finiteTrace := by
  have e : C.finiteTrace = (fun t => value (C.run t)) '' Icc 0 1 := by
    ext v
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by show value (C.run t) = v; rw [h]; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (N59_2Fin.pt_value (hC ⟨t, ht, rfl⟩).2).symm⟩
  have hc : ContinuousOn (fun t => value (C.run t)) (Icc 0 1) := fun t ht =>
    ((N59_2Fin.continuousAt_value' (hC ⟨t, ht, rfl⟩).2).comp (N59_2Fin.continuous_run _).continuousAt).continuousWithinAt
  refine ⟨N59_2Fin.isCompact_slit hC, ?_, N59_2Fin.slit_sub hC, ⟨0, ⟨le_rfl, zero_le_one⟩, hs⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩, hne, hm⟩
  rw [e]; exact isPreconnected_Icc.image _ hc

variable {a : ArmInput} {m : ℂ → ℝ} {F : ℂ → ℂ} {u v e p' : ℝ} {b : ℂ} {R c : Curve} {x : ℝ}

theorem im_shift (r : ℝ) (w : ℂ) : (w + r).im = w.im := by simp

theorem Touch.shift (h : Touch c x F u v b e) (r : ℝ) :
    Touch (c.map (translate r)) (x + r) (fun w => F w + r) u v (b + r) (e + r) := by
  have hft : ∀ w : ℂ, w + r ∈ (c.map (translate r)).finiteTrace ↔ w ∈ c.finiteTrace := fun w => by
    rw [ft_shift, add_sub_cancel_right]
  refine ⟨⟨h.into.diff.add_const _, fun w hw w' hw' e => h.into.inj hw hw' (add_right_cancel e), fun w hw =>
    ⟨(shift_H r).2 (h.into.maps hw).1, fun h' => (h.into.maps hw).2 ((hft _).1 h')⟩⟩, h.uv, ?_, h.limu.add_const _, (hft _).2 h.memb, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.nearu] with y ⟨q, h1, h2, h3⟩
    exact ⟨q + r, (hft _).2 h1, by rw [im_shift]; exact h2, h3.add_const _⟩
  · rw [im_shift]; exact h.pos
  · filter_upwards [h.nearv] with y ⟨q, h1, h2⟩
    exact ⟨q + r, fun h' => h1 (add_right_cancel h'), by push_cast; exact h2.add_const _⟩
  · push_cast; exact h.limv.add_const _
  · exact fun h' => h.ne (add_right_cancel h')

/-- **The value on the first arc of the left arm.** -/
theorem west_main (hR : Reg a ∅) (hr : Run a.z (a.incoming .left) a.first a.x) (hP : Post a.k a.b a.z (a.incoming .left) a.first m)
    (hC : R.trace ⊆ closure half \ {pole}) (hCs : R.start = pt a.z) (hCf : R.finish = realPt p')
    (hCm : ∀ v ∈ R.finiteTrace, v ∈ a.first.finiteTrace → v = a.z) (h : Touch a.first a.x F u v b e) (huv : u < v) (hb : b ≠ a.z)
    (hFR : ∀ w ∈ H, F w ∉ R.finiteTrace) (heR : (e : ℂ) ∉ R.finiteTrace) {Θ : ℂ → ℝ} (hΘ : Lift H F Θ)
    (hl : Tendsto Θ (𝓝[H] (v : ℂ)) (𝓝 (2 * sg e))) {j : ℤ} (hj : (psg a).terminalIndex a.x j) (h0 : 0 < p')
    (hc : (j = 1 ∧ a.x < p' ∧ (e < a.x ∧ e < 0 ∨ p' < e)) ∨ (j = 0 ∧ p' < e ∧ e < a.x)) :
    Tendsto (fun w => m (F w) - chi a.k * Θ w) (𝓝[H] (u : ℂ)) (𝓝 (lam a.K)) := by
  have hk : flowing a.k := (dual_flowing hR.big).1
  obtain ⟨c1, -, -⟩ := half_chi (a := a) (by linarith [hR.big])
  obtain ⟨r, hx1⟩ : ∃ r : ℝ, a.x + r = 1 := ⟨1 - a.x, by ring⟩
  have hxp : p' ≠ a.x := by rcases hc with ⟨-, h1, -⟩ | ⟨-, h1, h2⟩ <;> [exact h1.ne'; exact (h1.trans h2).ne]
  have hA := arcC_shift hR.up hr (hR.simple .left) (hR.inside .left) (r := r) (by rw [hx1]; exact one_pos)
  obtain ⟨Φ, τ, op, sd, ot, P⟩ := exists_plnC hA
  have hT := h.shift r
  obtain ⟨u', hu', v', e1, e2, hAt⟩ := hT.exists_at P hA
  -- the other arm
  have hft : ∀ (C : Curve) (w : ℂ), w + r ∈ (C.map (translate r)).finiteTrace ↔ w ∈ C.finiteTrace := fun C w => by
    rw [ft_shift, add_sub_cancel_right]
  have htC : ∀ q, translate r (realPt q) = realPt (q + r) := fun q => by show pt ((q : ℂ) + r) = pt ((q + r : ℝ) : ℂ); push_cast; rfl
  obtain ⟨m1, m2, m3⟩ := N59_2Fin.map_facts' (c := R) isCompact_univ (subset_univ _) (continuous_translate r).continuousOn
  have hO : Other (a.first.map (translate r)) (a.z + r) (a.x + r) (p' + r) (R.map (translate r)).finiteTrace := by
    refine other_curve ?_ (by rw [m1, hCs]; rfl) (by rw [m2, hCf, htC]) (fun h' => hxp (add_right_cancel h')) fun w h1 h2 => ?_
    · rw [m3]
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := hC hq
      obtain ⟨w, rfl⟩ : ∃ w : ℂ, q = pt w := ⟨value q, (N59_2Fin.pt_value h2).symm⟩
      refine ⟨?_, OnePoint.coe_ne_infty _⟩
      have h3 : 0 ≤ w.im := N6_3Fin.closure_half_coe h1
      show pt (w + r) ∈ closure half
      exact N59_2Fin.pt_mem_closure (by rw [im_shift]; exact h3)
    · have h3 := hCm (w - r) ((ft_shift _ _ _).1 h1) ((ft_shift _ _ _).1 h2)
      rw [← h3, sub_add_cancel]
  have hbR : b ∉ R.finiteTrace := fun h1 => hb (hCm b h1 h.memb)
  obtain ⟨N, hN, -⟩ := hT.reach P e1 e2 hAt (fun w hw h1 => hFR w hw ((hft R _).1 h1)) (fun h1 => hbR ((hft R _).1 h1))
    (fun h1 => heR ((hft R _).1 (by push_cast at h1; exact h1)))
  -- the bank
  have hsd : u' ≠ sd := fun h1 => by rw [h1, P.atS] at e1; exact hb (add_right_cancel e1).symm
  have hw' : u' < sd := by
    refine lt_of_le_of_ne ?_ hsd
    rcases hc with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · by_contra h3
      obtain ⟨h4, h5⟩ := (side_alt' P hA hO hN (by linarith) hu').2 (not_le.1 h3)
      rcases h2 with ⟨h2, -⟩ | h2 <;> linarith
    · exact side_low P hA hO hN (by linarith) (by linarith)
  -- the order of the coordinates
  have hord : (e < a.x → v' < u') ∧ (a.x < e → u' < v') := by
    obtain ⟨h1, h2⟩ := (crd_lt P hA e2 e2 hN.ne hN.ne).1
    exact ⟨fun h3 => (h1.1 (by linarith)).trans hu'.1, fun h3 => hu'.2.trans (h2.1 (by linarith))⟩
  -- the two limits
  have hΘ' : Lift H (fun w => F w + r) Θ := ⟨hΘ.1, fun w hw => by rw [deriv_add_const]; exact hΘ.2 w hw⟩
  have l1 := hT.turn P hA huv e2 hAt hΘ' hl
  have l2 := west_value hk hr hP hA P hj (t := u') ⟨hu'.1, hw'⟩
  have l3 : Tendsto (back Φ fun w => F w + r) (𝓝[H] (u : ℂ)) (𝓝[H] (u' : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hAt.limu, by
    filter_upwards [self_mem_nhdsWithin] with w hw using back_mem P hT.into hw⟩
  have l4 := (l2.comp l3).sub (l1.const_mul (chi a.k))
  have e3 : lam a.k - π / 2 * chi a.k - (1 - (j : ℝ)) * (2 * π * chi a.k) - chi a.k * (2 * sg e + 2 * (sg (u' - v') - π)) = lam a.K := by
    have h5 : (1 - (j : ℝ)) * π + sg e + sg (u' - v') - π = 0 := by
      rcases hc with ⟨rfl, h1, ⟨h2, h3⟩ | h2⟩ | ⟨rfl, h1, h2⟩
      · have := hord.1 h2
        unfold sg; rw [ite_eq_left h3, ite_eq_right (by linarith)]; push_cast; ring
      · have := hord.2 (h1.trans h2)
        unfold sg; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; push_cast; ring
      · have := hord.1 h2
        unfold sg; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; push_cast; ring
    linear_combination -c1 - 2 * chi a.k * h5
  rw [e3] at l4
  refine l4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show m (Φ (back Φ (fun w => F w + r) w) - r) - chi a.k * τ (back Φ (fun w => F w + r) w) - chi a.k * (Θ w - τ (back Φ (fun w => F w + r) w)) = _
  rw [back_fwd P hT.into hw, add_sub_cancel_right]; ring

end IGBlueprint.Lib.N44_2Fin
