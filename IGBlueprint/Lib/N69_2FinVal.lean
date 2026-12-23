import IGBlueprint.Lib.N69_2FinFld
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N49_5FinPrU
import IGBlueprint.Lib.N51_2FinLoc
import IGBlueprint.Lib.N51_2FinTgt

/-!
# Node 69.2: the data of a copy

`turnN`: the number of turns of `alp` at a real point; `alp_real`, `alp_lim`. `Rm_real`: the coordinate change on the line. `Pos`: the position of the image of a
real point with respect to the corners. `stp_valid`: the outward data of a copy are piecewise constant. `gen_br`: the genuine heights for a branching word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {i : ℕ}

/-- The number of turns of `alp` at the real point `y`. -/
def turnN (a : Arrival) (i : ℕ) (y : ℝ) : ℤ :=
  turnV a i + if i = a.index.natAbs then 0 else if gapV a i < 0 ∧ 0 < y + gapV a i then 1 else if 0 < gapV a i ∧ y + gapV a i < 0 then -1 else 0

/-- The image of a real point. -/
def imR (a : Arrival) (i : ℕ) (y : ℝ) : ℝ := (if i = a.index.natAbs then y else gapV a i * y / (gapV a i + y)) + srcV a i

/-- The point `y` is not sent to the pole. -/
def fin (a : Arrival) (i : ℕ) (y : ℝ) : Prop := i = a.index.natAbs ∨ y ≠ -gapV a i

theorem Rm_real {y : ℝ} (h : fin a i y) : Rm a i (realPt y) = realPt (imR a i y) := by
  unfold Rm imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; exact tr_real _ _
  · simp only [ite_eq_right hi]
    show translate _ (targetMap _ (realPt y)) = _
    rw [N51_2Fin.target_real (h.resolve_left hi)]; exact tr_real _ _

theorem Rm_real_pole {y : ℝ} (h : ¬ fin a i y) : Rm a i (realPt y) = pole := by
  unfold fin at h
  push Not at h
  unfold Rm
  simp only [ite_eq_right h.1]
  show translate _ (targetMap _ (realPt y)) = _
  rw [h.2, N51_2Fin.target_neg]; rfl

theorem fin_of {y v : ℝ} (h : Rm a i (realPt y) = realPt v) : fin a i y ∧ v = imR a i y := by
  have h1 : fin a i y := by
    by_contra hn
    rw [Rm_real_pole hn] at h
    exact OnePoint.coe_ne_infty _ h.symm
  rw [Rm_real h1] at h
  exact ⟨h1, (N43_3Fin.realPt_injective h).symm⟩

theorem turn_at {e y : ℝ} : -N33_1FinBd.turnAt e y = fullTurn * ((if e < 0 ∧ 0 ≤ y + e then 1 else if ¬ e < 0 ∧ y + e < 0 then -1 else 0 : ℤ) : ℝ) := by
  unfold N33_1FinBd.turnAt fullTurn
  by_cases h1 : y + e < 0 <;> by_cases h2 : e < 0 <;> simp [h1, h2, not_lt.1, not_le.2]

theorem targ_real {e y : ℝ} : targetArgument e (y : ℂ) = -N33_1FinBd.turnAt e y := by
  unfold targetArgument N33_1FinBd.turnAt
  have h1 : ((y:ℂ) + e).arg = if y + e < 0 then π else 0 := by
    rw [← Complex.ofReal_add]
    split_ifs with h
    · exact Complex.arg_ofReal_of_neg h
    · exact Complex.arg_ofReal_of_nonneg (not_lt.1 h)
  rw [h1]; ring

theorem turnN_eq (hg : gapV a i ≠ 0) {y : ℝ} (h : fin a i y) :
    fullTurn * (turnN a i y : ℝ) = (if i = a.index.natAbs then 0 else -N33_1FinBd.turnAt (gapV a i) y) + fullTurn * turnV a i := by
  unfold turnN
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; push_cast; ring
  · have h0 : y + gapV a i ≠ 0 := fun h1 => h.resolve_left hi (by linarith)
    simp only [ite_eq_right hi]
    rw [turn_at]
    have e1 : (0 ≤ y + gapV a i) ↔ 0 < y + gapV a i := ⟨fun h => lt_of_le_of_ne h h0.symm, le_of_lt⟩
    have e2 : ¬ gapV a i < 0 ↔ 0 < gapV a i := ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hg.symm, fun h => not_lt.2 h.le⟩
    simp only [e1, e2]; push_cast; ring

theorem alp_real (hg : gapV a i ≠ 0) {y : ℝ} (h : fin a i y) : alp a i (y : ℂ) = fullTurn * turnN a i y := by
  rw [turnN_eq hg h]
  unfold alp
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi]; rw [targ_real]

theorem alp_lim (hg : gapV a i ≠ 0) {y : ℝ} (h : fin a i y) : Tendsto (alp a i) (𝓝[H] (y : ℂ)) (𝓝 (fullTurn * turnN a i y)) := by
  rw [turnN_eq hg h]
  refine Tendsto.add ?_ tendsto_const_nhds
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; exact tendsto_const_nhds
  · simp only [ite_eq_right hi]; exact N44_2Fin.targ_lim (h.resolve_left hi)

theorem stp_val {y : ℝ} (hg : gapV a i ≠ 0) (h : fin a i y) :
    (stp a i).value y = a.slitData.value (imR a i y) - turnN a i y * period a.k - a.θ * chi a.k := by
  show a.slitData.value (value (Rm a i (realPt y))).re - chi a.k * alp a i y - _ = _
  rw [Rm_real h, alp_real hg h]
  have h1 : (value (realPt (imR a i y))).re = imR a i y := by show ((imR a i y : ℝ) : ℂ).re = _; exact Complex.ofReal_re _
  rw [h1]; unfold period fullTurn; ring

/-- A point off the changes of the copy is sent to a point off the changes of the slit. -/
theorem stp_changes (hg : gapV a i ≠ 0) {y : ℝ} (h : fin a i y) : imR a i y ∈ a.slitData.changes → y ∈ (stp a i).changes := fun h1 => by
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h1, ?_⟩))
  unfold imR
  by_cases hi : i = a.index.natAbs
  · simp only [ite_eq_left hi]; ring
  · simp only [ite_eq_right hi]
    have h0 : gapV a i + y ≠ 0 := fun h1 => h.resolve_left hi (by linarith)
    have h2 : gapV a i - (gapV a i * y / (gapV a i + y) + srcV a i - srcV a i) = gapV a i * gapV a i / (gapV a i + y) := by field_simp; ring
    rw [h2]; field_simp; ring

theorem fin_off {y : ℝ} (h : y ∉ (stp a i).changes) : fin a i y ∧ y ≠ 0 :=
  ⟨Or.inr fun h1 => h (Finset.mem_insert_of_mem (h1 ▸ Finset.mem_insert_self _ _)), fun h1 => h (h1 ▸ Finset.mem_insert_self _ _)⟩

/-- **The outward data of a copy are piecewise constant.** -/
theorem stp_valid (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hg : gapV a i ≠ 0) : (stp a i).valid := by
  intro y hy
  obtain ⟨h1, -⟩ := fin_off hy
  have h2 : imR a i y ∉ a.slitData.changes := fun h => hy (stp_changes hg h1 h)
  have hne : y ≠ -gapV a i := fun h1 => hy (Finset.mem_insert_of_mem (h1 ▸ Finset.mem_insert_self _ _))
  have h0 : gapV a i + y ≠ 0 := fun h => hne (by linarith)
  have hc : ContinuousAt (imR a i) y := by
    unfold imR
    refine ContinuousAt.add ?_ continuousAt_const
    by_cases hi : i = a.index.natAbs
    · simp only [ite_eq_left hi]; exact continuousAt_id
    · simp only [ite_eq_right hi]
      exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) h0
  have h3 := hc.tendsto.eventually (N62_7Fin.slit_valid hz hb _ h2)
  have h4 : ∀ᶠ y' in 𝓝 y, turnN a i y' = turnN a i y := by
    have h5 : ∀ᶠ y' in 𝓝 y, (0 < y' + gapV a i ↔ 0 < y + gapV a i) ∧ (y' + gapV a i < 0 ↔ y + gapV a i < 0) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [gt_mem_nhds (show y < -gapV a i by linarith)] with y' hy'
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
      · filter_upwards [lt_mem_nhds (show -gapV a i < y by linarith)] with y' hy'
        exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
    filter_upwards [h5] with y' hy'
    unfold turnN; simp only [hy'.1, hy'.2]
  filter_upwards [h3, h4, isOpen_ne.mem_nhds hne] with y' e1 e2 e3
  rw [stp_val hg h1, stp_val hg (Or.inr e3), e1, e2]

/-- **The genuine heights for a branching word.** -/
theorem gen_br {K : ℝ} (hK : narrow K) {w : Word} (hw : w.branching K) {y : ℝ} (hy : y ∉ (w.outerSteps K).changes) :
    (w.outerSteps K).value y + Side.right.θ * chi (dual K) ∈ Ioo (-lam (dual K) - period (dual K) / 2) (lam (dual K)) := by
  have hy' : y ∉ insert 0 (w.breaks.image fun x => -x⁻¹) := hy
  simp only [Finset.mem_insert, not_or] at hy'
  obtain ⟨h0, h1⟩ := hy'
  have h2 : -y⁻¹ ∉ w.marks := fun h => h1 (Finset.mem_image.2 ⟨-y⁻¹, by
    have h3 : (-y⁻¹) ∈ (N7_1H.marksF w : Set ℝ) := by rw [N7_1H.coe_marksF]; exact h
    rw [N8_2Fin.breaks_eq]; exact h3, by rw [inv_neg, inv_inv, neg_neg]⟩)
  have hl := N62_5Fin.lam_pos' hK
  have hp := N62_5Fin.pi_chi_dual hK
  have hP := N62_5Fin.period_dual hK
  have hθ : Side.right.θ * chi (dual K) = -(lam K * (K / 4 - 1)) := by
    have : Side.right.θ = -(π / 2) := by unfold Side.θ Side.sign; simp; ring
    rw [this]; linear_combination (-1/2) * hp
  have hv : (w.outerSteps K).value y = -w.heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) := rfl
  rw [hv, N14_1.heights_of_unmarked_cum hw.1.1 K h2, N62_5Fin.lam_dual hK, hθ, hP]
  rcases lt_or_gt_of_ne h0 with h | h
  · have h3 : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 h)
    rw [ite_eq_right (not_lt.2 h3.le), ite_eq_left h]
    have h4 := hw.1.2 .right |(-y⁻¹)| (abs_nonneg _)
    have h5 := hw.2 .right |(-y⁻¹)| (abs_nonneg _)
    constructor <;> nlinarith
  · have h3 : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h)
    rw [ite_eq_left h3, ite_eq_right (not_lt.2 h.le)]
    have h4 := hw.1.2 .left |(-y⁻¹)| (abs_nonneg _)
    have h5 := hw.2 .left |(-y⁻¹)| (abs_nonneg _)
    constructor <;> nlinarith

end IGBlueprint.Lib.N69_2Fin
