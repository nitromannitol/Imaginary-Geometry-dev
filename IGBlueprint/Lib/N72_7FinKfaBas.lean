import IGBlueprint.Lib.N72_7FinKfaDefs
import IGBlueprint.Lib.N72_7FinFljAsm
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N64_7FinLab

/-!
# Node 72.7, `FlankA`: backward flows and the gap at a landing on the side of the mark

`bk`: the backward flow of a real value; `before`: real points of the path right of the root are visited in order. `past_force`: a flow beyond the mark stays beyond it.
`gap_eq_zero`: at the first visit of a point `y > 0`, no copy of which is visited before, the mark is at the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuous_coverTip continuousOn_backre gap_mono_left)
open IGBlueprint.Lib.N47_2Fin (cont_real)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_int)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order back_real)
open IGBlueprint.Lib.N64_7Fin (step_self value_zero)
open IGBlueprint.Lib.N72_7Fin.Flk (tip_cv full_ne)

variable {r : Radial} {t u : ℝ≥0} {y : ℝ}

theorem gap_zero (h : Bas r) : r.oneGap 0 = 0 := by
  have := (h.mark 0).2
  rw [show cotInt r.oneGap 0 = 0 by unfold cotInt; simp, add_zero] at this
  unfold Radial.oneGap; rw [this, sub_self]

theorem force (h : Bas r) : ForceEq r.W r.oneGap where
  cont := (h.cset.2 0).sub h.cset.1
  mem := h.rng
  coll t := (h.mark t).1
  eqn t := by
    rw [gap_zero h, add_zero, ← (h.mark t).2]; unfold Radial.oneGap; ring

theorem tpi_ne : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

/-- The value at a copy of the driver. -/
theorem inv_copy (hA : AllGen r.W) (u : ℝ≥0) (n : ℤ) : radialCoverInv r.W u ((r.W u + 2 * π * n : ℝ) : ℂ) = r.W 0 + 2 * π * (cv r u + n) := by
  have h := em_int (T := u) hA 0 n
  have h0 : N72_3Fin.Lap.em r.W u 0 = radialCoverTip r.W u := by unfold N72_3Fin.Lap.em; simp; rfl
  have h1 : N72_3Fin.Lap.em r.W u (0 + n) = radialCoverInv r.W u ((r.W u + 2 * π * n : ℝ) : ℂ) := by unfold N72_3Fin.Lap.em; push_cast; ring_nf
  rw [h0, h1, tip_cv] at h; rw [h]; ring

/-- The value at the driver. -/
theorem inv_tip (hA : AllGen r.W) (u : ℝ≥0) : radialCoverInv r.W u (r.W u : ℂ) = r.W 0 + 2 * π * cv r u := by
  have := inv_copy hA u 0; simpa using this

theorem tip_val (hA : AllGen r.W) (hy : cv r t = y) : radialCoverInv r.W t (r.W t : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ) := by
  rw [inv_tip hA, hy]; push_cast; rfl

/-- The backward flow of the access `z` at the time `t`. -/
def bk (r : Radial) (t : ℝ≥0) (z : ℝ) (u : ℝ) : ℝ := (coverStep r.W u.toNNReal t (z : ℂ)).re

variable {z v : ℝ}

theorem bk_cont (hA : AllGen r.W) {b : ℝ} (hb : b ≤ t) : ContinuousOn (fun u => bk r t z u - r.W u.toNNReal) (Icc 0 b) :=
  (continuousOn_backre hA t z hb).sub (cont_real hA.cont).continuousOn

theorem bk_self (hA : AllGen r.W) : bk r t z t = z := by unfold bk; rw [Real.toNNReal_coe, step_self hA]; simp

theorem bk_real (hA : AllGen r.W) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ)) (hu : u ≤ t) :
    coverStep r.W u t (z : ℂ) = ((bk r t z u : ℝ) : ℂ) ∧ radialCoverInv r.W u ((bk r t z u : ℝ) : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ) := by
  unfold bk; rw [Real.toNNReal_coe]; exact back_real hA hv hu

theorem bk_zero (hA : AllGen r.W) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ)) : bk r t z 0 = r.W 0 + 2 * π * v := by
  have h := (bk_real hA hv (u := 0) bot_le).2
  rw [value_zero hA] at h; exact_mod_cast h

/-- **Where the flow meets a copy of the driver, the path is at a copy of the value.** -/
theorem bk_hit (hA : AllGen r.W) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ)) (hu : u ≤ t) {n : ℤ} (hn : bk r t z u - r.W u = 2 * π * n) :
    cv r u = ((v - n : ℝ) : ℂ) := by
  have h := (bk_real hA hv hu).2
  rw [show bk r t z u = r.W u + 2 * π * n by linarith, inv_copy hA] at h
  push_cast at h
  have h2 := mul_left_cancel₀ tpi_ne (add_left_cancel h)
  push_cast; linear_combination h2

/-- **The real points right of the root are visited in order.** -/
theorem before (hA : AllGen r.W) {t' : ℝ≥0} (htt : t ≤ t') (hy : cv r t = y) (hv : cv r t' = v) (h0 : 0 < v) (hvy : v < y) : ∃ u ≤ t, cv r u = v := by
  have hp := Real.pi_pos
  have hT := tip_val hA hv
  have h1 : bk r t' (r.W t') t < r.W t := back_order hA (bk_real hA hT htt).2 (tip_val hA hy) (by nlinarith)
  obtain ⟨u, hu, hu2⟩ := intermediate_value_Icc' t.2 (bk_cont hA (t := t') (z := r.W t') (NNReal.coe_le_coe.2 htt)) (show (0 : ℝ) ∈ Icc _ _ from by
    refine ⟨?_, ?_⟩
    · show bk r t' (r.W t') t - r.W (t : ℝ).toNNReal ≤ 0
      rw [Real.toNNReal_coe]; linarith
    · show 0 ≤ bk r t' (r.W t') 0 - r.W (0 : ℝ).toNNReal
      rw [bk_zero hA hT, Real.toNNReal_zero]; nlinarith)
  have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
  have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
  refine ⟨u.toNNReal, hut, ?_⟩
  have := bk_hit hA hT (hut.trans htt) (n := 0) (by rw [huc]; simpa using hu2)
  simpa using this

/-- **A flow which starts beyond the mark stays beyond it**, as long as it does not meet the driver. -/
theorem past_force (h : Bas r) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ)) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ t)
    (hin : ∀ u ∈ Icc 0 b, bk r t z u - r.W u.toNNReal ∈ Ioo 0 (2 * π)) : r.oneGap b.toNNReal ≤ bk r t z b - r.W b.toNNReal := by
  have hA := h.gen
  have hF := force h
  by_contra! hlt
  let D : ℝ → ℝ := fun u => r.oneGap u.toNNReal - (bk r t z u - r.W u.toNNReal)
  have hD : ContinuousOn D (Icc 0 b) := (cont_real hF.cont).continuousOn.sub (bk_cont hA hb)
  have hD0 : D 0 ≤ 0 := by
    show r.oneGap (0 : ℝ).toNNReal - _ ≤ 0
    rw [Real.toNNReal_zero, gap_zero h]
    have := (hin 0 ⟨le_rfl, hb0⟩).1
    rw [Real.toNNReal_zero] at this; linarith
  have hDb : 0 < D b := by show 0 < r.oneGap _ - _; linarith
  -- the last time at which the flow is not before the mark
  let S : Set ℝ := Icc 0 b ∩ D ⁻¹' Iic 0
  have hS : IsClosed S := hD.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSb : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hc := hS.csSup_mem ⟨0, ⟨le_rfl, hb0⟩, hD0⟩ hSb
  set c := sSup S
  have hcb : c < b := lt_of_le_of_ne hc.1.2 fun e => by have : D c ≤ 0 := hc.2; rw [e] at this; linarith
  have hpos : ∀ u ∈ Ioc c b, 0 < D u := fun u hu => by
    by_contra! hn
    exact absurd (le_csSup hSb (show u ∈ S from ⟨⟨hc.1.1.trans hu.1.le, hu.2⟩, hn⟩)) (not_le.2 hu.1)
  have hge : ∀ u ∈ Ioc c b, D b ≤ D u := fun u hu => by
    refine gap_mono_left hA hF t z (hc.1.1.trans hu.1.le) hu.2 hb (fun w hw => ?_) fun w hw => ?_
    · have hw0 : 0 ≤ w := (hc.1.1.trans hu.1.le).trans hw.1
      have hwt : w.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (hw.2.trans hb)
      rw [(bk_real hA hv hwt).1]; simp
    · have h1 := hpos w ⟨hu.1.trans_le hw.1, hw.2⟩
      have h2 := hin w ⟨(hc.1.1.trans hu.1.le).trans hw.1, hw.2⟩
      exact ⟨h2.1, by have h1 : 0 < r.oneGap w.toNNReal - (bk r t z w - r.W w.toNNReal) := h1; show bk r t z w - _ < _; linarith⟩
  have : (𝓝[Ioc c b] c).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hcb]; infer_instance
  have h3 : D b ≤ D c := ge_of_tendsto ((hD c hc.1).mono_left (nhdsWithin_mono _ (show Ioc c b ⊆ Icc 0 b from fun u hu => ⟨hc.1.1.trans hu.1.le, hu.2⟩)))
    (by filter_upwards [self_mem_nhdsWithin] with u hu using hge u hu)
  have h4 : D c ≤ 0 := hc.2
  linarith

/-- **A new real point `y > 0`**: no copy of it is visited before. -/
structure Neu (r : Radial) (t : ℝ≥0) (y : ℝ) : Prop where
  mem : y ∈ Ioo (0 : ℝ) 1
  val : cv r t = y
  new : ∀ u < t, ∀ n : ℤ, cv r u ≠ ((y + n : ℝ) : ℂ)

/-- A flow whose value has no copy on the path stays between the driver and its next copy. -/
theorem bk_in (hA : AllGen r.W) (hv : radialCoverInv r.W t (z : ℂ) = ((r.W 0 + 2 * π * v : ℝ) : ℂ)) (h01 : v ∈ Ioo (0 : ℝ) 1) {b : ℝ} (hb : b ≤ t)
    (hno : ∀ u : ℝ≥0, (u : ℝ) ≤ b → ∀ n : ℤ, cv r u ≠ ((v + n : ℝ) : ℂ)) : ∀ u ∈ Icc 0 b, bk r t z u - r.W u.toNNReal ∈ Ioo 0 (2 * π) := by
  have hp := Real.pi_pos
  intro w hw
  have hc := bk_cont hA (z := z) hb
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hw.1.trans hw.2⟩
  have e0 : bk r t z 0 - r.W (0 : ℝ).toNNReal = 2 * π * v := by rw [bk_zero hA hv, Real.toNNReal_zero]; ring
  have key : ∀ n : ℤ, ∀ u ∈ Icc 0 b, bk r t z u - r.W u.toNNReal ≠ 2 * π * n := fun n u hu e => by
    have huc : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
    have h := bk_hit hA hv (u := u.toNNReal) (NNReal.coe_le_coe.1 (by rw [huc]; exact hu.2.trans hb)) (n := n) (by rw [huc]; exact e)
    exact hno u.toNNReal (by rw [huc]; exact hu.2) (-n) (by rw [h]; push_cast; ring)
  constructor
  · by_contra! hn
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hw.1 (hc.mono (Icc_subset_Icc_right hw.2)) (show (0 : ℝ) ∈ Icc _ _ from ⟨hn, by
      show 0 ≤ bk r t z 0 - r.W (0 : ℝ).toNNReal; rw [e0]; nlinarith [h01.1]⟩)
    exact key 0 u ⟨hu.1, hu.2.trans hw.2⟩ (by simpa using e)
  · by_contra! hn
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hw.1 (hc.mono (Icc_subset_Icc_right hw.2)) (show 2 * π ∈ Icc _ _ from ⟨by
      show bk r t z 0 - r.W (0 : ℝ).toNNReal ≤ _; rw [e0]; nlinarith [h01.2], hn⟩)
    exact key 1 u ⟨hu.1, hu.2.trans hw.2⟩ (by simpa using e)

theorem Neu.pos (h : Bas r) (hN : Neu r t y) : 0 < t := by
  refine pos_iff_ne_zero.2 fun e => ?_
  have h1 := bk_zero h.gen (tip_val h.gen hN.val)
  have h2 := bk_self h.gen (t := t) (z := r.W t)
  rw [e] at h1 h2
  rw [NNReal.coe_zero] at h2
  nlinarith [Real.pi_pos, hN.mem.1]

/-- **At a new point right of the root the mark is at the driver.** -/
theorem gap_eq_zero (h : Bas r) (hN : Neu r t y) : r.oneGap t = 0 := by
  have hA := h.gen
  have hT := tip_val hA hN.val
  have ht : (0 : ℝ) < t := NNReal.coe_pos.2 (hN.pos h)
  have h1 : ∀ b ∈ Ico (0 : ℝ) t, r.oneGap b.toNNReal ≤ bk r t (r.W t) b - r.W b.toNNReal := fun b hb =>
    past_force h hT hb.1 hb.2.le (bk_in hA hT hN.mem hb.2.le fun u hu n => hN.new u (NNReal.coe_lt_coe.1 (hu.trans_lt hb.2)) n)
  have hne : (𝓝[Ico (0 : ℝ) t] (t : ℝ)).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht]; infer_instance
  have h2 := le_of_tendsto_of_tendsto ((cont_real (force h).cont).continuousWithinAt (s := Ico (0 : ℝ) t) (x := (t : ℝ)))
    (((bk_cont hA (z := r.W t) le_rfl) (t : ℝ) ⟨ht.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self))
    (by filter_upwards [self_mem_nhdsWithin] with b hb using h1 b hb)
  simp only [bk_self hA, Real.toNNReal_coe, sub_self] at h2
  exact le_antisymm h2 (h.rng t).1

end IGBlueprint.Lib.N72_7Fin.Kfa
