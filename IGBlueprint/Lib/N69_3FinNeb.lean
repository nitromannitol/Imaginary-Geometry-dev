import IGBlueprint.Lib.N69_3FinNer
import IGBlueprint.Lib.N69_3FinDat

/-!
# Node 69.3: the bank next to the source of a copy

`near_im`: the points of the near bank in the coordinate of the copy. `near_read`: the readings of the data there are at least `0`, for every angle in
`[-π/2, π/2]`. **`copy_near`**: the clause `near` of `CopyGood`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (stp turnN turnV imR gapV clsV Rm_real fin_of stp_val stp_changes slit_cases gap_ne stp_valid)

variable {K : ℝ} {a : Arrival} {i : ℕ}

/-- The side of the near bank, seen from the source. -/
def nbk (a : Arrival) : Side := if a.index < 0 then .left else .right

/-- The near bank without its ends. -/
def nbI (a : Arrival) : Set ℝ := if a.index < 0 then Ioo a.seam (a.port .right) else Ioo (a.port .left) a.seam

theorem quot_diff {e x y : ℝ} (hx : e + x ≠ 0) (hy : e + y ≠ 0) : e * y / (e + y) - e * x / (e + x) = e ^ 2 * (y - x) / ((e + y) * (e + x)) := by
  field_simp; ring

/-- **The points of the near bank.** -/
theorem near_im (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (h0 : 0 < i) (hi : i ≤ a.index.natAbs) {x : ℝ} (hf : N69_2Fin.fin a i x)
    (hx : imR a i x ∈ uIcc a.seam (srcV a i)) (hne : imR a i x ≠ srcV a i) : x ∈ (nbk a).ray ∧
      ∀ y ∈ (nbk a).ray, (nbk a).sign * y < (nbk a).sign * x → N69_2Fin.fin a i y ∧ imR a i y ∈ nbI a ∧ turnN a i y = turnV a i := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hm0 : a.index ≠ 0 := fun h => by rw [h] at hi; simp at hi; omega
  have hi0 : i ≠ 0 := h0.ne'
  rcases lt_or_gt_of_ne hm0 with hs | hs
  · have e1 : nbk a = .left := ite_eq_left hs
    have e2 : nbI a = Ioo a.seam (a.port .right) := ite_eq_left hs
    have e3 : srcV a i = a.port .right := by unfold srcV; rw [ite_eq_right hi0, ite_eq_left hs]
    have e4 : gapV a i = a.port .left - a.port .right := by unfold gapV clsV; rw [e3, ite_eq_left hs]
    rw [e1, e2]
    rw [e3, uIcc_of_le hm.2.le] at hx
    rw [e3] at hne
    have hx2 : imR a i x < a.port .right := lt_of_le_of_ne hx.2 hne
    unfold N69_2Fin.fin at hf ⊢
    unfold imR turnN at *
    simp only [e3, e4] at hf hx hx2 ⊢
    by_cases hl : i = a.index.natAbs
    · simp only [ite_eq_left hl] at hx hx2 ⊢
      refine ⟨show 0 < -1 * x by linarith, fun y hy hyx => ⟨Or.inl hl, ?_, by simp⟩⟩
      have h1 : 0 < -1 * y := hy
      have h2 : -1 * y < -1 * x := hyx
      constructor <;> linarith [hx.1]
    · simp only [ite_eq_right hl] at hx hx2 ⊢
      set e := a.port .left - a.port .right with he
      have he0 : e < 0 := by linarith
      have hex : e + x ≠ 0 := fun h => hf.resolve_left hl (by linarith)
      set t := e * x / (e + x) with ht
      have ht1 : t * (e + x) = e * x := div_mul_cancel₀ _ hex
      have hx0 : x < 0 := by
        have h1 : t < 0 := by linarith
        have h2 : e < t := by linarith [hx.1]
        have h3 : x * (e - t) = e * t := by linarith
        by_contra hc
        have h4 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) (sub_neg.2 h2).le
        have h5 := mul_pos_of_neg_of_neg he0 h1
        linarith
      refine ⟨show 0 < -1 * x by linarith, fun y hy hyx => ?_⟩
      have h1 : 0 < -1 * y := hy
      have h2 : -1 * y < -1 * x := hyx
      have hey : e + y < 0 := by linarith
      have h3 := quot_diff hex hey.ne
      have h4 : 0 < e ^ 2 * (y - x) / ((e + y) * (e + x)) :=
        div_pos (mul_pos (sq_pos_of_neg he0) (by linarith)) (mul_pos_of_neg_of_neg hey (by linarith))
      have h5 : e * y / (e + y) < 0 := div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg he0 (by linarith)) hey
      refine ⟨Or.inr (by linarith), ⟨by linarith [hx.1], by linarith⟩, ?_⟩
      rw [ite_eq_right (by push Not; intro; linarith), ite_eq_right (by push Not; intro; linarith), add_zero]
  · have hs' : ¬ a.index < 0 := not_lt.2 hs.le
    have e1 : nbk a = .right := ite_eq_right hs'
    have e2 : nbI a = Ioo (a.port .left) a.seam := ite_eq_right hs'
    have e3 : srcV a i = a.port .left := by unfold srcV; rw [ite_eq_right hi0, ite_eq_right hs']
    have e4 : gapV a i = a.port .right - a.port .left := by unfold gapV clsV; rw [e3, ite_eq_right hs']
    rw [e1, e2]
    rw [e3, uIcc_of_ge hm.1.le] at hx
    rw [e3] at hne
    have hx2 : a.port .left < imR a i x := lt_of_le_of_ne hx.1 (Ne.symm hne)
    unfold N69_2Fin.fin at hf ⊢
    unfold imR turnN at *
    simp only [e3, e4] at hf hx hx2 ⊢
    by_cases hl : i = a.index.natAbs
    · simp only [ite_eq_left hl] at hx hx2 ⊢
      refine ⟨show 0 < 1 * x by linarith, fun y hy hyx => ⟨Or.inl hl, ?_, by simp⟩⟩
      have h1 : 0 < 1 * y := hy
      have h2 : 1 * y < 1 * x := hyx
      constructor <;> linarith [hx.2]
    · simp only [ite_eq_right hl] at hx hx2 ⊢
      set e := a.port .right - a.port .left with he
      have he0 : 0 < e := by linarith
      have hex : e + x ≠ 0 := fun h => hf.resolve_left hl (by linarith)
      set t := e * x / (e + x) with ht
      have ht1 : t * (e + x) = e * x := div_mul_cancel₀ _ hex
      have hx0 : 0 < x := by
        have h1 : 0 < t := by linarith
        have h2 : t < e := by linarith [hx.2]
        have h3 : x * (e - t) = e * t := by linarith
        by_contra hc
        have h4 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sub_pos.2 h2).le
        have h5 := mul_pos he0 h1
        linarith
      refine ⟨show 0 < 1 * x by linarith, fun y hy hyx => ?_⟩
      have h1 : 0 < 1 * y := hy
      have h2 : 1 * y < 1 * x := hyx
      have hey : 0 < e + y := by linarith
      have h3 := quot_diff hey.ne' hex
      have h4 : 0 < e ^ 2 * (x - y) / ((e + x) * (e + y)) := div_pos (mul_pos (pow_pos he0 2) (by linarith)) (mul_pos (by linarith) hey)
      have h5 : 0 < e * y / (e + y) := div_pos (mul_pos he0 (by linarith)) hey
      refine ⟨Or.inr (by linarith), ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
      rw [ite_eq_right (by push Not; intro; linarith), ite_eq_right (by push Not; intro; linarith), add_zero]

/-- **The readings on the near bank.** -/
theorem near_read (hk : flowing a.k) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (h0 : 0 < i)
    (hi : i ≤ a.index.natAbs) {y : ℝ} (hf : N69_2Fin.fin a i y) (hy : imR a i y ∈ nbI a) (ht : turnN a i y = turnV a i) (hc : y ∉ (stp a i).changes)
    {α : ℝ} (hα : |α| ≤ π / 2) : 0 ≤ (stp a i).reading a.k α (nbk a) y := by
  have hl : 0 < lam a.k := N62_7Fin.lam_pos hk
  have hx : 0 < chi a.k := N31_5Fin.chi_pos hk
  have hg := gap_ne (i := i) hz.mid
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hm0 : a.index ≠ 0 := fun h => by rw [h] at hi; simp at hi; omega
  have hs := slit_cases (c := -(|a.b.value 0| + 1)) (d := 0) hz (v := imR a i y)
  have hv : (stp a i).value y = a.slitData.value (imR a i y) - turnN a i y * period a.k - a.θ * chi a.k := stp_val hg hf
  have hch : imR a i y ∉ a.slitData.changes := fun h => hc (stp_changes hg hf h)
  have hP : period a.k = 2 * π * chi a.k := by unfold period; ring
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h0
  have hπ := Real.pi_pos
  have hα' := abs_le.1 hα
  have hαc : 0 ≤ (α + π / 2) * chi a.k := mul_nonneg (by linarith) hx.le
  have hαc' : (α + π / 2) * chi a.k ≤ π * chi a.k := mul_le_mul_of_nonneg_right (by linarith) hx.le
  have hr : Side.right.θ = -(π / 2) := by simp only [Side.θ, Side.sign]; ring
  have hin : a.corners.1 < imR a i y → imR a i y < a.corners.2 → a.slitData.value (imR a i y) =
      arriveHeight a.k a.index (if imR a i y < a.seam then .left else .right) := fun h h' =>
    ite_eq_right (not_or.2 ⟨not_lt.2 h.le, not_lt.2 h'.le⟩)
  unfold Steps.reading
  rw [hv, ht, hθ, hr, hP]
  rcases lt_or_gt_of_ne hm0 with h1 | h1
  · have e1 : nbk a = .left := ite_eq_left h1
    have e2 : nbI a = Ioo a.seam (a.port .right) := ite_eq_left h1
    have e3 : turnV a i = a.index + i := ite_eq_left h1
    rw [e2] at hy
    have h2 : a.slitData.value (imR a i y) = -lam a.k + a.index * period a.k := by
      rw [hin (hm.1.trans hy.1) hy.2, ite_eq_right (not_lt.2 hy.1.le)]; rfl
    rw [e1, e3, h2, hP]
    push_cast
    have h3 : Side.left.sign * (-lam a.k + a.index * (2 * π * chi a.k) - (a.index + i) * (2 * π * chi a.k) - -(π / 2) * chi a.k + α * chi a.k) =
        lam a.k + (i * (2 * π * chi a.k) - (α + π / 2) * chi a.k) := by simp only [Side.sign]; ring
    rw [h3, add_div, div_self hl.ne']
    have h4 : 0 ≤ (i * (2 * π * chi a.k) - (α + π / 2) * chi a.k) / lam a.k := div_nonneg (by nlinarith [mul_pos hπ hx]) hl.le
    linarith
  · have h1' : ¬ a.index < 0 := not_lt.2 h1.le
    have e1 : nbk a = .right := ite_eq_right h1'
    have e2 : nbI a = Ioo (a.port .left) a.seam := ite_eq_right h1'
    have e3 : turnV a i = a.index - i := ite_eq_right h1'
    rw [e2] at hy
    have h2 : a.slitData.value (imR a i y) = lam a.k - period a.k + a.index * period a.k := by
      rw [hin hy.1 (hy.2.trans hm.2), ite_eq_left hy.2]; rfl
    rw [e1, e3, h2, hP]
    push_cast
    have h3 : Side.right.sign * (lam a.k - 2 * π * chi a.k + a.index * (2 * π * chi a.k) - (a.index - i) * (2 * π * chi a.k) - -(π / 2) * chi a.k +
        α * chi a.k) = lam a.k + ((i - 1) * (2 * π * chi a.k) + (α + π / 2) * chi a.k) := by simp only [Side.sign]; ring
    rw [h3, add_div, div_self hl.ne']
    have h4 : 0 ≤ ((i - 1) * (2 * π * chi a.k) + (α + π / 2) * chi a.k) / lam a.k :=
      div_nonneg (add_nonneg (mul_nonneg (by linarith) (by positivity)) hαc) hl.le
    linarith

/-- **After the first copy the programs are off the near bank.** -/
theorem copy_near (hK : 4 < K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hb : a.b.valid) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
    (h0 : 0 < i) (hi : i ≤ a.index.natAbs) {V : BoundaryPlan} (hV : ∀ j ∈ V, |j.θ| ≤ π / 2) {h : HField} (hP : N42_1Fin.Path (dual K) (dat K a i) V h)
    (n : ℕ) : ∀ y ∈ uIcc a.seam (srcV a i), ∀ z ∈ (Outward.atStage (dual K) (dat K a i) V h n).state.past.trace, Rm a i z = realPt y → y = srcV a i := by
  have hfl := N47_2Fin.dual_flowing hK
  have hg := gap_ne (i := i) hz.mid
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hm0 : a.index ≠ 0 := fun h => by rw [h] at hi; simp at hi; omega
  intro y hy z hzt he
  by_contra hne
  obtain ⟨S, hS, hdat⟩ := dat_value hK (stp_valid hz hb hg)
  rcases N7_3Fin.closed_cases ((hP.st n).tame.sub hzt) with h1 | rfl | ⟨x, rfl⟩
  · obtain ⟨ζ, hζ, rfl⟩ := h1
    have hM := N69_2Fin.Rm_mob (a := a) (i := i) hg
    have h2 := (N69_2Fin.mob_conf hM).maps hζ
    rw [(hM.at hζ).1] at he
    have h3 : localCoord (Rm a i) ζ = (y : ℂ) := OnePoint.coe_injective he
    rw [h3] at h2
    exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((y : ℝ) : ℂ).im from h2))
  · by_cases hl : i = a.index.natAbs
    · rw [show Rm a i pole = pole by unfold Rm; rw [ite_eq_left hl]; rfl] at he
      exact OnePoint.coe_ne_infty _ he.symm
    · rw [N69_2Fin.Rm_pole hl] at he
      obtain rfl := N7_3Fin.realPt_inj he
      unfold srcV clsV at hy
      rw [ite_eq_right h0.ne'] at hy
      rcases lt_or_gt_of_ne hm0 with hs | hs
      · rw [ite_eq_left hs, ite_eq_left hs, uIcc_of_le hm.2.le] at hy
        linarith [hy.1]
      · rw [ite_eq_right (not_lt.2 hs.le), ite_eq_right (not_lt.2 hs.le), uIcc_of_ge hm.1.le] at hy
        linarith [hy.2]
  · obtain ⟨hf, rfl⟩ := fin_of he
    obtain ⟨h2, h3⟩ := near_im hz h0 hi hf hy hne
    refine off_bank (s := nbk a) (Y := x) (E := S ∪ ((stp a i).changes : Set ℝ)) hfl (fun j hj j' hj' => ?_) hP (hS.union (Finset.finite_toSet _))
      (fun y' h4 h5 h6 j hj => ?_) n x h2 le_rfl hzt
    · have h5 := abs_le.1 (hV j hj)
      have h6 := abs_le.1 (hV j' hj')
      rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    · rw [mem_union, not_or] at h5
      obtain ⟨h7, h8, h9⟩ := h3 y' h4 h6
      have h10 := near_read (hk ▸ hfl) hθ hz h0 hi h7 h8 h9 h5.2 (hV j hj)
      have h11 : (dat K a i).reading (dual K) j.θ (nbk a) y' = (stp a i).reading a.k j.θ (nbk a) y' := by
        unfold Steps.reading; rw [hdat y' h5.1, hk]
      rw [h11]
      refine le_trans ?_ h10
      unfold avoid; linarith [hfl.2]

end IGBlueprint.Lib.N69_3Fin
