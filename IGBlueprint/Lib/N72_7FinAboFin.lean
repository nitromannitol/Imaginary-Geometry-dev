import IGBlueprint.Lib.N72_7FinAboCur
import IGBlueprint.Lib.N72_7FinAbkAng

/-!
# Node 72.7, `AbkOld`

`late_new`: from a near time on the path is in the disc and does not visit its last point. `fresh_near`: before the collision the path stays away from the angle of the collision point.
`abkOld`: the part `AbkOld` of `AbsBankN`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good rad all_offset)
open IGBlueprint.Lib.N72_3Fin.Lap (gm gm_loop dn)
open IGBlueprint.Lib.N72_5Fin (ae_usd near_land rec_old untouched_lt)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.RadSew (shiftW)

namespace Abo

variable {p : ConeProfile} {r : Radial}

/-- **Late times.** -/
theorem late_new (hG : Good p r) (hc : Continuous r.tip) (hin : r.tip (T p r) ∈ D) : ∃ v₁ < T p r, ∀ u, v₁ < u → u ≤ T p r → r.tip u ∈ D ∧ (u < T p r → r.tip u ≠ r.tip (T p r)) := by
  have hT : (0 : ℝ) < T p r := hG.sound.pos
  obtain ⟨q, L⟩ := gm_loop hG
  have h1 : gm p r 1 ≠ gm p r q := fun e => L.new L.mem e.symm
  have cg : Continuous fun u : ℝ≥0 => gm p r ((u : ℝ) / T p r) := L.cont.comp (NNReal.continuous_coe.div_const _)
  have e1 : ((T p r : ℝ≥0) : ℝ) / T p r = 1 := div_self hT.ne'
  have h2 : ∀ᶠ u : ℝ≥0 in 𝓝 (T p r), gm p r ((u : ℝ) / T p r) ≠ gm p r q :=
    cg.continuousAt.eventually_ne (by rw [e1]; exact h1)
  have h3 : ∀ᶠ u in 𝓝 (T p r), r.tip u ∈ D := hc.continuousAt (Metric.isOpen_ball.mem_nhds hin)
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  refine ⟨T p r - δ.toNNReal, tsub_lt_self hG.sound.pos (Real.toNNReal_pos.2 hδ), fun u hu hu' => ?_⟩
  obtain ⟨k1, k2⟩ := h4 (y := u) (by
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hu'))]
    by_contra! hle
    refine hu.not_ge (le_tsub_of_add_le_right ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hδ.le]; linarith)
  refine ⟨k2, fun hlt e => k1 ?_⟩
  have m1 : (u : ℝ) / T p r ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg u.2 hT.le, (div_lt_one hT).2 hlt⟩
  have a1 := gm_exp hG 1 0
  rw [mul_one, Real.toNNReal_coe, Int.cast_zero, mul_zero, add_zero, L.fin] at a1
  obtain ⟨t, ht, n, en⟩ := tt_of hG (z := gm p r q) (le_refl u) (by
    rw [e, ← a1, mul_add, Complex.exp_add, show Complex.I * (2 * π) = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one])
  have b1 := gm_exp hG ((u : ℝ) / T p r) 0
  rw [mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe, Int.cast_zero, mul_zero, add_zero, e, ← a1] at b1
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 b1
  have b2 : gm p r ((u : ℝ) / T p r) = gm p r q + 2 * π * ((m + 1 : ℤ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    push_cast; ring
  have b3 := L.same _ m1 q L.mem (m + 1) b2
  rw [b2, b3]; simp

/-- **Before the collision the path stays away from the angle of the collision point.** -/
theorem fresh_near (hG : Good p r) {v : ℝ≥0} {α : ℝ} (hN : N61_2Fin.Near (markedWord p) r v) (hα : α ∈ Ioo (r.W v) (r.W v + 2 * π))
    (hm : ∀ i : (markedWord p).Idx, r.W v < r.V i v ∧ r.V i v < α) (htip : radialTip (shiftW r.W v) (T p r - v) = cis α) :
    ∃ ε₀ > 0, ∀ u < T p r - v, ∀ y : ℝ, |y - α| < ε₀ → radialTip (shiftW r.W v) u ≠ cis y := by
  have hl : (markedWord p).data ≠ [] := by unfold markedWord; simp
  obtain ⟨s, g, m, ψ, hg, -, hfar, hland, -, -⟩ := near_land hl all_offset hG.mono hG.run hN
  rw [hG.first] at hland
  have e1 : r.W v + ψ = α := by
    refine cis_inj (hland.tip.symm.trans htip) ?_
    rw [abs_lt]; constructor <;> linarith [hland.mem.1, hland.mem.2, hα.1, hα.2]
  have hne : m ≠ ψ := by
    obtain ⟨i, hi⟩ := hfar.mem
    obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel r (markedWord p) v).surjective i
    rw [N21_1Pair.cutLabel_gap] at hi
    unfold Radial.gap at hi
    rw [all_offset, add_zero] at hi
    have := (hm j).2
    intro e; linarith
  obtain ⟨η, k1, k2⟩ := hland.fresh hne
  have k3 := hland.lt
  have hs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  refine ⟨min (min ψ (2 * π - ψ)) (min (s.sign * ψ - s.sign * η) (s.sign * g - s.sign * ψ)),
    lt_min (lt_min hland.mem.1 (by linarith [hland.mem.2])) (lt_min (by linarith) (by linarith)), fun u hu y hy e => ?_⟩
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hy
  obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy
  have e2 : |s.sign * (y - α)| = |y - α| := by rw [abs_mul, hs, one_mul]
  have e3 := abs_le.1 e2.le
  have e4 := abs_lt.1 y1
  have e5 := abs_lt.1 y2
  have e6 : s.sign * (y - α) = s.sign * (y - r.W v) - s.sign * ψ := by rw [← e1]; ring
  rw [e6] at e3
  have h1 := k2 u hu (y - r.W v) ⟨by linarith [e4.1], by linarith [e5.2]⟩ (by linarith [e3.2]) (by rw [e, add_sub_cancel])
  linarith [e3.1]

end Abo

/-- **Before the collision.** -/
theorem abkOld : AbkOld := by
  intro p hp hc S hS
  have h0 : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Good p r ∧ N72_3Fin.Pth r ∧ r.tip (T p r) ∈ D ∧ ∀ s < T p r, r.untouched (markedWord p) s := by
    filter_upwards [ae_usd hp 0, N72_5Fin.tipStep p hp] with r h2 h3 hf
    obtain ⟨w, hw, e⟩ := (h3 hf).1 hc
    exact ⟨h2.good hf, h2.pth, OnePoint.coe_injective e ▸ hw, fun s hs => untouched_lt h2 hs⟩
  filter_upwards [N72_3Fin.pairStep p hp _ h0] with x hx hf hsh d hd t ht hrun
  obtain ⟨hG, hP, hin, hun⟩ := hx hf
  obtain ⟨a, ha, ha'⟩ := Abo.late_new hG hP.whole.tip_cont hin
  obtain ⟨b, hb, hb'⟩ := Abt.sheet_near hG
  obtain ⟨s, hs, hs', -⟩ := N61_2Fin.tendStep _ _ hG.run
  rw [hG.first] at hs hs'
  -- the old bank is the tail of the bank
  have hb1 : (banks p x .left).part t 1 = d.old .left := by
    obtain ⟨-, -, -, g2, g3, -, g5, -⟩ := hd.glu
    obtain ⟨θ, hθ, k1, k2⟩ := N60_4Fin.join_split g3
    rw [← g5] at k1 k2
    have e : t = θ := (hsh.2.2.1.1.1 .left).1 ⟨ht.1.le, ht.2.le⟩ hθ (by rw [hrun, ← N60_4Fin.part_finish _ 0 θ, k1, g2])
    rw [e, k2]
  refine ⟨max a (max b s), max_lt ha (max_lt hb hs), fun v α hv hA ε hε => ?_⟩
  have va : a < (v : ℝ≥0) := (le_max_left _ _).trans_lt hv
  have vb : b < (v : ℝ≥0) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hv
  have vs : s < (v : ℝ≥0) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hv
  obtain ⟨θ, c1, c2, c3⟩ := hb' v vb hA.lt
  have htip : radialTip (shiftW x.1.W v) (T p x.1 - v) = cis α := hA.tip
  have hΓ : radialCoverTip (shiftW x.1.W v) (T p x.1 - v) = α := by
    have h3 := N64_1Fin.exp_path (N28_1Fin.allGen_shift hP.gen (v : ℝ≥0)) (T p x.1 - v)
    rw [c1, htip] at h3
    have h4 : cis θ = cis α := by rw [← h3]; unfold cis; rw [mul_comm]
    have h5 := (hA.mark (N72_3Fin.i0 p)).1.trans_le (c2 _)
    rw [c1, Abo.cis_inj h4 (by rw [abs_lt]; constructor <;> linarith [hA.mem.1, hA.mem.2])]
  have hN : N61_2Fin.Near (markedWord p) x.1 v := hs' v vs hA.lt fun i => by
    have h1 := hA.mark i
    have h2 := hA.mem.2
    unfold Radial.gap fullTurn
    rw [all_offset, add_zero]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hL : Abo.Lt p x.1 v α := ⟨hG, hun, hA.lt, hA.mem, (hA.mark (N72_3Fin.i0 p)).1, (hA.mark (N72_3Fin.i1 p)).2, htip,
    fun u h1 h2 => (ha' u (va.trans_le h1) h2.le).2 h2, fun u h1 h2 => (ha' u (va.trans_le h1) h2).1⟩
  exact Abo.oldP ht hL (N61_2Fin.whole_rest hP.whole hP.gen v) (rec_old hG hd.rcd).1 hb1 hA.up hΓ (Abo.fresh_near hG hN hA.mem hA.mark htip) hε

end IGBlueprint.Lib.N72_7Fin
