import IGBlueprint.Lib.N69_2FinLeg
import IGBlueprint.Lib.N64_5FinLap
import IGBlueprint.Lib.N17_2Close

/-!
# Node 69.2: the calibration of a copy

`turn_lap`: the number of turns at a real point which is sent to the lap `t`. `read_val`: the outward data of the word of a copy, read off the changes.
`cpy_cal`: each copy is calibrated.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {K : ℝ} {g : HField}

/-- The position of the image with respect to the port of the closing. -/
theorem cls_side (hg : gapV a i ≠ 0) (hi : i ≠ a.index.natAbs) {z : ℝ} (hf : fin a i z) :
    (clsV a < imR a i z ↔ z + gapV a i < 0) ∧ (imR a i z < clsV a ↔ 0 < z + gapV a i) := by
  have h0 : gapV a i + z ≠ 0 := fun h1 => hf.resolve_left hi (by linarith)
  have hv1 : imR a i z - clsV a = -(gapV a i * gapV a i) / (gapV a i + z) := by
    have : clsV a = gapV a i + srcV a i := by unfold gapV; ring
    unfold imR
    rw [ite_eq_right hi, this]; field_simp; ring
  have hgg : -(gapV a i * gapV a i) < 0 := neg_neg_of_pos (mul_self_pos.2 hg)
  rcases lt_or_gt_of_ne h0 with h | h
  · have h2 := div_pos_of_neg_of_neg hgg h
    rw [← hv1] at h2
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · have h2 := div_neg_of_neg_of_pos hgg h
    rw [← hv1] at h2
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- The sign of the gap. -/
theorem gap_sign (hm : a.port .left < a.seam ∧ a.seam < a.port .right) : (a.index < 0 → gapV a i < 0) ∧ (¬ a.index < 0 → 0 < gapV a i) := by
  constructor <;> intro h <;> unfold gapV clsV srcV
  · rw [ite_eq_left h, ite_eq_left h]; split_ifs <;> linarith [hm.1, hm.2]
  · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> linarith [hm.1, hm.2]

theorem turnV_eq : turnV a i = a.index + shfV a i := by unfold turnV shfV; split_ifs <;> ring

/-- **The number of turns at a point of a lap.** -/
theorem turn_lap (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hl : l - a.index + 1 ∈ Ioo (0:ℝ) 1) (hi : i ≤ a.index.natAbs) (hg : gapV a i ≠ 0)
    (hU : Unfold u a S l Ψ) {z t : ℝ} (ht : t ∈ Ioo (lapV a l i) (lapV a l i + 1)) (hF : chtV a i Ψ (exchange (realPt z)) = lapAt t) (hn : t ≠ (⌊t⌋ : ℝ)) :
    fin a i z ∧ turnN a i z = if t < 0 then ⌊t⌋ + 1 else ⌊t⌋ := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  set s := shfV a i with hs
  have ht' : t - s ∈ Ioo l (l+1) := by unfold lapV at ht; rw [← hs] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : Ψ (Rm a i (realPt z)) = lapAt (t - s) := by
    have h2 : coverShift s (Ψ (Rm a i (exchange (exchange (realPt z))))) = lapAt t := hF
    rw [N3_2.exchange_exchange] at h2
    refine (mob_shift s).bij.1 ?_
    rw [h2, shift_lap]; congr 1; ring
  have hne : t - s ≠ a.index := fun h => hn (by
    have h3 : t = ((a.index + s : ℤ) : ℝ) := by push_cast; linarith
    rw [h3, Int.floor_intCast])
  have hf : fin a i z := by
    by_contra h
    rw [Rm_real_pole h, hU.pole] at h1
    exact hne (N64_5Fin.lapAt_inj h1).symm
  refine ⟨hf, ?_⟩
  rw [Rm_real hf] at h1
  have hout : imR a i z ∉ Icc (a.port .left) (a.port .right) := fun h => by
    have h2 : lapAt (t - s) ∈ Ψ '' insert pole (realPt '' (Icc (a.port .left) (a.port .right))ᶜ) := by rw [hU.free]; exact ⟨_, ht', rfl⟩
    obtain ⟨q, hq, h3⟩ := h2
    have h4 : q ∈ closure half := by
      rcases hq with rfl | ⟨v, -, rfl⟩
      · exact frontier_subset_closure N17_2Far.pole_mem_frontier
      · exact frontier_subset_closure (N47_2Fin.realPt_front _)
    have h5 := hU.inj h4 (frontier_subset_closure (N47_2Fin.realPt_front _)) (h3.trans h1.symm)
    rcases hq with rfl | ⟨v, hv, rfl⟩
    · exact OnePoint.coe_ne_infty _ h5.symm
    · exact hv (N43_3Fin.realPt_injective h5 ▸ h)
  have hT := turnV_eq (a := a) (i := i)
  rw [← hs] at hT
  have hfl : (t < 0 ↔ ⌊t⌋ < 0) := by rw [Int.floor_lt]; simp
  have hsgn := gap_sign (i := i) hm
  have hcs := cls_side (z := z) hg
  have hcl : clsV a = a.port (if a.index < 0 then .left else .right) := rfl
  have hTi : (a.index < 0 → turnV a i = a.index + i) ∧ (¬ a.index < 0 → turnV a i = a.index - i) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  simp only [hfl]
  rcases not_and_or.1 hout with h | h
  · -- west of the slit
    have h := not_le.1 h
    have h2 := hU.after _ h _ ht' h1
    have h3 : ⌊t⌋ = turnV a i := by
      rw [Int.floor_eq_iff, hT]; push_cast; constructor <;> linarith [ht'.2, hl.2]
    rw [h3]
    unfold turnN
    by_cases hlast : i = a.index.natAbs
    · have h0 : turnV a i = 0 := by
        rcases lt_or_ge a.index 0 with h4 | h4
        · rw [hTi.1 h4]; omega
        · rw [hTi.2 (not_lt.2 h4)]; omega
      rw [ite_eq_left hlast, h0]; rfl
    · rw [ite_eq_right hlast]
      by_cases h4 : a.index < 0
      · have h5 : imR a i z < clsV a := by rw [hcl, ite_eq_left h4]; exact h
        rw [ite_eq_left ⟨hsgn.1 h4, (hcs hlast hf).2.1 h5⟩, ite_eq_left (by rw [hTi.1 h4]; omega)]
      · have h5 : imR a i z < clsV a := by rw [hcl, ite_eq_right h4]; exact h.trans (hm.1.trans hm.2)
        have h6 := (hcs hlast hf).2.1 h5
        rw [ite_eq_right fun h => absurd h.1 (not_lt.2 (hsgn.2 h4).le), ite_eq_right fun h => absurd h.2 (not_lt.2 h6.le),
          ite_eq_right (by rw [hTi.2 h4]; omega), add_zero]
  · -- east of the slit
    have h := not_le.1 h
    have h2 := hU.before _ h _ ht' h1
    have h3 : ⌊t⌋ = turnV a i - 1 := by
      rw [Int.floor_eq_iff, hT]; push_cast; constructor <;> linarith [ht'.1, hl.1]
    rw [h3]
    unfold turnN
    by_cases hlast : i = a.index.natAbs
    · have h0 : turnV a i = 0 := by
        rcases lt_or_ge a.index 0 with h4 | h4
        · rw [hTi.1 h4]; omega
        · rw [hTi.2 (not_lt.2 h4)]; omega
      rw [ite_eq_left hlast, h0]; rfl
    · rw [ite_eq_right hlast]
      by_cases h4 : a.index < 0
      · have h5 : clsV a < imR a i z := by rw [hcl, ite_eq_left h4]; exact (hm.1.trans hm.2).trans h
        have h6 := (hcs hlast hf).1.1 h5
        rw [ite_eq_right fun h => absurd h.2 (not_lt.2 h6.le), ite_eq_right fun h => absurd h.1 (not_lt.2 (hsgn.1 h4).le),
          ite_eq_left (by rw [hTi.1 h4]; omega)]; ring
      · have h5 : clsV a < imR a i z := by rw [hcl, ite_eq_right h4]; exact h
        rw [ite_eq_right fun h => absurd h.1 (not_lt.2 (hsgn.2 h4).le), ite_eq_left ⟨hsgn.2 h4, (hcs hlast hf).1.1 h5⟩,
          ite_eq_right (by rw [hTi.2 h4]; omega)]; ring

/-- The outward data of a copy are constant near a point which is sent off the changes. -/
theorem stp_near (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hg : gapV a i ≠ 0) {y : ℝ} (h1 : fin a i y)
    (h2 : imR a i y ∉ a.slitData.changes) : ∀ᶠ y' in 𝓝 y, (stp a i).value y' = (stp a i).value y := by
  by_cases hi : i = a.index.natAbs
  · have hc : ContinuousAt (imR a i) y := by
      unfold imR; simp only [ite_eq_left hi]; exact continuousAt_id.add continuousAt_const
    have ht : ∀ y', turnN a i y' = turnN a i y := fun y' => by unfold turnN; simp only [ite_eq_left hi]
    filter_upwards [hc.tendsto.eventually (N62_7Fin.slit_valid hz hb _ h2)] with y' e1
    rw [stp_val hg h1, stp_val hg (Or.inl hi), e1, ht y']
  · have hne := h1.resolve_left hi
    have h0 : gapV a i + y ≠ 0 := fun h => hne (by linarith)
    have hc : ContinuousAt (imR a i) y := by
      unfold imR
      simp only [ite_eq_right hi]
      exact ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) h0).add continuousAt_const
    have h5 : ∀ᶠ y' in 𝓝 y, (0 < y' + gapV a i ↔ 0 < y + gapV a i) ∧ (y' + gapV a i < 0 ↔ y + gapV a i < 0) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [gt_mem_nhds (show y < -gapV a i by linarith)] with y' hy'
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
      · filter_upwards [lt_mem_nhds (show -gapV a i < y by linarith)] with y' hy'
        exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    filter_upwards [hc.tendsto.eventually (N62_7Fin.slit_valid hz hb _ h2), h5, isOpen_ne.mem_nhds hne] with y' e1 e2 e3
    have ht : turnN a i y' = turnN a i y := by unfold turnN; simp only [e2.1, e2.2]
    rw [stp_val hg h1, stp_val hg (Or.inr e3), e1, ht]

/-- **The outward data of the word of a copy.** -/
theorem read_val (hK : 0 < K) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hg : gapV a i ≠ 0) {y : ℝ} (h1 : fin a i y)
    (h2 : imR a i y ∉ a.slitData.changes) (h3 : y ∉ ((wrdV a i K).outerSteps K).changes) :
    ((wrdV a i K).outerSteps K).value y = (stp a i).value y := by
  have hv := stp_valid hz hb hg
  have e1 := N47_2Fin.outerSteps_valid K (wrdV a i K) y h3
  have e2 := stp_near hz hb hg h1 h2
  have hN : (insert 0 ((stp a i).changes ∪ ((wrdV a i K).outerSteps K).changes : Finset ℝ) : Set ℝ).Finite := (Finset.finite_toSet _).insert 0
  have e3 : ∀ᶠ y' in 𝓝[>] y, y' ∉ (insert 0 ((stp a i).changes ∪ ((wrdV a i K).outerSteps K).changes : Finset ℝ) : Set ℝ) := by
    have h4 := (hN.subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds (fun h => (mem_sdiff _).1 h |>.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with y' h5 h6 h7
    exact h5 ⟨h7, (ne_of_gt h6 : y' ≠ y)⟩
  obtain ⟨y', ⟨h4, h5⟩, h6⟩ := (((e1.and e2).filter_mono (nhdsWithin_le_nhds (s := Ioi y))).and e3).exists
  simp only [Finset.coe_union, mem_insert_iff, mem_union, Finset.mem_coe, not_or] at h6
  have h4 : ((wrdV a i K).outerSteps K).value y' = ((wrdV a i K).outerSteps K).value y := h4
  rw [← h4, ← h5]
  exact N49_5Fin.outer_inner hK hv (N47_2Fin.Wal.inner_ordered _) h6.1 h6.2.1 h6.2.2

/-- **Each copy is calibrated.** -/
theorem cpy_cal (hK : 0 < K) (hk : a.k = dual K) (hh : a.h = centeredOut (dual K) g) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid)
    (hl : l - a.index + 1 ∈ Ioo (0:ℝ) 1) (hi : i ≤ a.index.natAbs) (hg : gapV a i ≠ 0) (hU : Unfold u a S l Ψ) :
    (cpy K a l Ψ (argV a i) i).calibrated K u g a (lapV a l i) := by
  have hm := Rm_mob hg
  refine ⟨Rm a i, alp a i, ⟨⟨?_, rfl, rfl⟩, hm.bij.1.injOn⟩, fun q hq => ?_, alp_lift hg, fun z t ht hF hn => ?_, ?_, fun z hz0 y hy hys => ?_⟩
  · exact hm.pre N17_2Close.stripChart_id.1.1
  · exact cht_out hg hU hq
  · obtain ⟨h1, h2⟩ := turn_lap hz hl hi hg hU ht hF hn
    have h3 := alp_lim hg h1
    rw [h2] at h3
    convert h3 using 3
    push_cast; rfl
  · have h1 : (cpy K a l Ψ (argV a i) i).field K u g = fldV a i := fld_eq hK hk hh hz hg hU
    rw [h1, ← hk]
    exact fld_out hk
  · obtain ⟨h1, rfl⟩ := fin_of hy
    have h2 := (alp_lim hg h1).const_mul (chi (dual K))
    have h3 := h2.const_sub (a.slitData.value (imR a i z))
    have h4 : a.slitData.value (imR a i z) - chi (dual K) * (fullTurn * turnN a i z) =
        ((wrdV a i K).outerSteps K).value z + a.θ * chi (dual K) := by
      rw [read_val hK hz hb hg h1 hys hz0, stp_val hg h1, hk]; unfold period fullTurn; ring
    rw [h4] at h3
    exact h3

end IGBlueprint.Lib.N69_2Fin
