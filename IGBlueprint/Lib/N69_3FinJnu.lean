import IGBlueprint.Lib.N69_3FinJfk
import IGBlueprint.Lib.N69_2FinVal
import IGBlueprint.Lib.N62_6FinQCWgt

/-!
# Node 69.3, `JunctStep`: the weights at the joint

`near_port`: the data of the slit near a port. **`end_out`**, **`end_in`**: the readings of the copy `i` near the closing. **`start_out`**, **`start_in`**: the
readings of the copy `i+1` near the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (gapV clsV turnV stp turnN imR stp_val gap_ne)

variable {a : Arrival} {i : ℕ} {ψ : ℝ}

/-- The data of the slit near a port: outside and inside. -/
theorem near_port (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (e : Side) : ∃ ε > 0, ∀ v : ℝ,
    (0 < e.sign * (v - a.port e) → e.sign * (v - a.port e) < ε → a.slitData.value v = a.c) ∧
      (e.sign * (v - a.port e) < 0 → -ε < e.sign * (v - a.port e) → a.slitData.value v = arriveHeight a.k a.index e) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  obtain ⟨δ, h0, h1⟩ := Metric.eventually_nhds_iff.1 (N62_6Fin.QC.outer_value hz hb hx e)
  refine ⟨min δ (min (a.seam - a.port .left) (a.port .right - a.seam)), lt_min h0 (lt_min (by linarith [hm.1]) (by linarith [hm.2])), fun v => ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩⟩
  · have h4 := h3.trans_le (min_le_left _ _)
    refine h1 ?_ ?_
    · rw [Real.dist_eq]; cases e
      · have h2 : 0 < (-1:ℝ) * _ := h2; have h4 : (-1:ℝ) * _ < δ := h4; rw [abs_lt]; constructor <;> linarith
      · have h2 : 0 < (1:ℝ) * _ := h2; have h4 : (1:ℝ) * _ < δ := h4; rw [abs_lt]; constructor <;> linarith
    · cases e
      · left; have h2 : 0 < (-1:ℝ) * (v - a.corners.1) := h2; linarith
      · right; have h2 : 0 < (1:ℝ) * (v - a.corners.2) := h2; linarith
  · have h4 := min_le_right δ (min (a.seam - a.port .left) (a.port .right - a.seam))
    have h5 := h4.trans (min_le_left _ _)
    have h6 := h4.trans (min_le_right _ _)
    have key : a.corners.1 < v ∧ v < a.corners.2 ∧ (v < a.seam ↔ e = .left) := by
      cases e
      · have h2 : (-1:ℝ) * (v - a.port .left) < 0 := h2
        have h3 : _ < (-1:ℝ) * (v - a.port .left) := h3
        have h7 : v < a.seam := by linarith
        exact ⟨show a.port .left < v by linarith, show v < a.port .right by linarith [hm.2], by simp [h7]⟩
      · have h2 : (1:ℝ) * (v - a.port .right) < 0 := h2
        have h3 : _ < (1:ℝ) * (v - a.port .right) := h3
        have h7 : a.seam < v := by linarith
        exact ⟨show a.port .left < v by linarith [hm.1], show v < a.port .right by linarith, by simp [h7.le]⟩
    show (if v < a.corners.1 ∨ a.corners.2 < v then _ else arriveHeight a.k a.index (if v < a.seam then .left else .right)) = _
    rw [ite_eq_right (not_or.2 ⟨not_lt.2 key.1.le, not_lt.2 key.2.1.le⟩)]
    congr 1
    cases e
    · exact ite_eq_left (key.2.2.2 rfl)
    · exact ite_eq_right fun h => by have := key.2.2.1 h; exact absurd this (by simp)

theorem sg_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]

theorem jS_port (a : Arrival) : clsV a = a.port (jS a).opp := by unfold clsV jS; split_ifs <;> rfl

/-- The gap as a positive number. -/
def gp (a : Arrival) (i : ℕ) : ℝ := -((jS a).sign * gapV a i)

theorem gap_eq (a : Arrival) (i : ℕ) : gapV a i = -((jS a).sign * gp a i) := by
  unfold gp; rw [mul_neg, neg_neg, ← mul_assoc, sg_sq, one_mul]

/-- The image of a point of the copy `i`, near its closing. -/
theorem im_end (hi : i ≠ a.index.natAbs) {t : ℝ} (ht : t ≠ gp a i) : (jS a).sign * imR a i ((jS a).sign * t) = (jS a).sign * clsV a - gp a i ^ 2 / (t - gp a i) := by
  have hs := sg_sq (jS a)
  have h1 : t - gp a i ≠ 0 := sub_ne_zero.2 ht
  have h2 : clsV a = srcV a i + gapV a i := by unfold gapV; ring
  have h3 : gapV a i + (jS a).sign * t = (jS a).sign * (t - gp a i) := by rw [gap_eq]; ring
  have h4 : (jS a).sign ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact zero_ne_one hs
  unfold imR
  rw [ite_eq_right hi, h2, h3]
  conv_lhs => rw [gap_eq a i]
  conv_rhs => rw [gap_eq a i]
  have h5 : -((jS a).sign * gp a i) * ((jS a).sign * t) / ((jS a).sign * (t - gp a i)) = -((jS a).sign * (gp a i * t / (t - gp a i))) := by
    field_simp
  rw [h5]
  have h6 : gp a i * t / (t - gp a i) = gp a i + gp a i ^ 2 / (t - gp a i) := by field_simp; try ring
  rw [h6]; linear_combination (-(gp a i) - gp a i ^ 2 / (t - gp a i) + gp a i) * hs

theorem fin_end {t : ℝ} (ht : t ≠ gp a i) : N69_2Fin.fin a i ((jS a).sign * t) := Or.inr fun h => ht (by
  have h1 := congrArg (fun x => (jS a).sign * x) h
  simp only [← mul_assoc, sg_sq, one_mul] at h1
  rw [h1]; unfold gp; ring)

/-- The turn near the closing. -/
theorem turn_end (hi : i ≠ a.index.natAbs) (hg : 0 < gp a i) {t : ℝ} : ((gp a i < t → (jS a).sign * turnN a i ((jS a).sign * t) = 1 + (jS a).sign * turnV a i) ∧
    (t < gp a i → turnN a i ((jS a).sign * t) = turnV a i)) := by
  have e : (jS a).sign * t + gapV a i = (jS a).sign * (t - gp a i) := by rw [gap_eq]; ring
  unfold turnN
  rw [ite_eq_right hi, e]
  have e2 := gap_eq a i
  cases hs : jS a <;> rw [hs] at e2
  · have e2 : gapV a i = -((-1:ℝ) * gp a i) := e2
    have e3 : 0 < gapV a i := by linarith
    simp only [show Side.left.sign = (-1:ℝ) from rfl, not_lt.2 e3.le, false_and, ite_false, e3, true_and]
    constructor <;> intro h
    · rw [ite_eq_left (by linarith)]; push_cast; ring
    · rw [ite_eq_right (by linarith)]; ring
  · have e2 : gapV a i = -((1:ℝ) * gp a i) := e2
    have e3 : gapV a i < 0 := by linarith
    simp only [show Side.right.sign = (1:ℝ) from rfl, e3, true_and, not_lt.2 e3.le, false_and, ite_false]
    constructor <;> intro h
    · rw [ite_eq_left (by linarith)]; push_cast; ring
    · rw [ite_eq_right (by linarith)]; ring

/-- The weight of the joint. -/
def jG (a : Arrival) (i : ℕ) (ψ : ℝ) : ℝ := a.forwardWeight (jS a) - jB a i ψ / lam a.k

/-- The reading outside the slit. -/
theorem read_out {n : ℝ} (hn : (jS a).sign * (ψ * chi a.k - a.θ * chi a.k) - (jS a).sign * n * period a.k = (jS a).sign * a.cornerShift (jS a) - jB a i ψ) :
    -1 + (jS a).sign * (a.c - n * period a.k - a.θ * chi a.k + ψ * chi a.k) / lam a.k = jG a i ψ := by
  unfold jG Arrival.forwardWeight
  rw [show (jS a).sign * (a.c - n * period a.k - a.θ * chi a.k + ψ * chi a.k) = (jS a).sign * (a.c + a.cornerShift (jS a)) - jB a i ψ by linear_combination hn, sub_div]
  ring

theorem two_eq (x : ℝ) (k : ℝ) : chi k * (2 * π * x) = x * period k := by unfold period; ring

variable (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hb : a.b.valid) (hx : a.x ∉ a.b.changes) (hθ : a.θ = Side.right.θ)
include hz hb hx hθ

/-- **The reading of the copy `i` far out on the side of the joints.** -/
theorem end_out (hi : i ≠ a.index.natAbs) (ψ : ℝ) : ∀ᶠ t in atTop, (stp a i).reading a.k ψ (jS a) ((jS a).sign * t) = jG a i ψ := by
  have hG : 0 < gp a i := jS_gap hz.mid i
  obtain ⟨ε, h0, h1⟩ := near_port hz hb hx (jS a).opp
  filter_upwards [eventually_gt_atTop (gp a i + gp a i ^ 2 / ε)] with t ht
  have h2 : 0 < gp a i ^ 2 / ε := by positivity
  have h3 : 0 < t - gp a i := by linarith
  have h4 : gp a i ^ 2 / (t - gp a i) < ε := by rw [div_lt_iff₀ h3, mul_comm, ← div_lt_iff₀ h0]; linarith
  have h5 : 0 < gp a i ^ 2 / (t - gp a i) := by positivity
  have h6 : (jS a).opp.sign * (imR a i ((jS a).sign * t) - a.port (jS a).opp) = gp a i ^ 2 / (t - gp a i) := by
    rw [← jS_port, opp_sign]; linear_combination -im_end hi (by linarith : t ≠ gp a i)
  have h7 := (h1 _).1 (by rw [h6]; exact h5) (by rw [h6]; exact h4)
  unfold Steps.reading
  rw [stp_val (gap_ne hz.mid) (fin_end (by linarith)), h7]
  refine read_out ?_
  rw [(turn_end hi hG).1 (by linarith), ← two_eq]
  exact end_height hθ ψ i

/-- **The reading of the copy `i` far out on the other side.** -/
theorem end_in (hk : flowing a.k) (hi : i ≠ a.index.natAbs) (ψ : ℝ) :
    ∀ᶠ t in atTop, (stp a i).reading a.k ψ (jS a).opp ((jS a).opp.sign * t) = jB a i ψ / lam a.k - 2 := by
  have hG : 0 < gp a i := jS_gap hz.mid i
  have hl : 0 < lam a.k := N62_7Fin.lam_pos hk
  obtain ⟨ε, h0, h1⟩ := near_port hz hb hx (jS a).opp
  filter_upwards [eventually_gt_atTop (gp a i ^ 2 / ε)] with t ht
  have h2 : 0 < gp a i ^ 2 / ε := by positivity
  have h3 : 0 < t + gp a i := by linarith
  have h4 : gp a i ^ 2 / (t + gp a i) < ε := by rw [div_lt_iff₀ h3, mul_comm, ← div_lt_iff₀ h0]; linarith
  have h5 : 0 < gp a i ^ 2 / (t + gp a i) := by positivity
  have hne : -t ≠ gp a i := by linarith
  have e : (jS a).opp.sign * t = (jS a).sign * -t := by rw [opp_sign]; ring
  have h6 : (jS a).opp.sign * (imR a i ((jS a).sign * -t) - a.port (jS a).opp) = -(gp a i ^ 2 / (t + gp a i)) := by
    rw [← jS_port, opp_sign]
    have h8 := im_end hi hne
    rw [show -t - gp a i = -(t + gp a i) by ring, div_neg] at h8
    linear_combination -h8
  have h7 := (h1 _).2 (by rw [h6]; linarith) (by rw [h6]; linarith)
  unfold Steps.reading
  rw [e, stp_val (gap_ne hz.mid) (fin_end hne), h7, (turn_end hi hG).2 (by linarith), opp_sign]
  have h9 := end_height hθ ψ i
  rw [two_eq] at h9
  have h10 : (jS a).sign * (arriveHeight a.k a.index (jS a).opp + a.cornerShift (jS a)) = lam a.k - period a.k := by
    unfold Arrival.cornerShift arriveHeight
    cases jS a
    · show (-1:ℝ) * ((-lam a.k + a.index * period a.k) + (-(-1) * lam a.k - (lam a.k - period a.k + a.index * period a.k))) = _; ring
    · show (1:ℝ) * ((lam a.k - period a.k + a.index * period a.k) + (-1 * lam a.k - (-lam a.k + a.index * period a.k))) = _; ring
  rw [show -(jS a).sign * (arriveHeight a.k a.index (jS a).opp - turnV a i * period a.k - a.θ * chi a.k + ψ * chi a.k) = -lam a.k + jB a i ψ by
    linear_combination -h9 - h10, add_div, neg_div, div_self hl.ne']
  ring

omit hb hx hθ in
/-- The image of a point of the copy `i+1`, near its source. -/
theorem im_start (i : ℕ) : ∃ δ > 0, ∀ t : ℝ, |t| < δ → N69_2Fin.fin a (i+1) ((jS a).sign * t) ∧ turnN a (i+1) ((jS a).sign * t) = turnV a (i+1) ∧
    ∃ q : ℝ, 0 < q ∧ q ≤ 2 ∧ (jS a).sign * (imR a (i+1) ((jS a).sign * t) - a.port (jS a)) = q * t := by
  have hW := width_pos hz.mid
  have hs := sg_sq (jS a)
  by_cases hl : i + 1 = a.index.natAbs
  · refine ⟨1, one_pos, fun t _ => ⟨Or.inl hl, ?_, 1, one_pos, one_le_two, ?_⟩⟩
    · unfold turnN; rw [ite_eq_left hl, add_zero]
    · unfold imR; rw [ite_eq_left hl, jS_src]; linear_combination t * hs
  · have hg : gp a (i+1) = a.width := by unfold gp; rw [jS_gap_succ, neg_neg]
    refine ⟨a.width / 2, half_pos hW, fun t ht => ?_⟩
    have ht' := abs_lt.1 ht
    have h1 : t < gp a (i+1) := by rw [hg]; linarith
    refine ⟨fin_end h1.ne, (turn_end hl (by rw [hg]; exact hW)).2 h1, a.width / (a.width - t), div_pos hW (by linarith), ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · have h2 := im_end hl h1.ne
      rw [hg, jS_cls] at h2
      rw [mul_sub, h2, show t - a.width = -(a.width - t) by ring, div_neg]
      have h3 : a.width - t ≠ 0 := by linarith
      field_simp; ring

/-- **The reading of the copy `i+1` near its source, on the side of the joints.** -/
theorem start_out (i : ℕ) (ψ : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), (stp a (i+1)).reading a.k ψ (jS a) ((jS a).sign * t) = jG a i ψ := by
  obtain ⟨δ, d0, d1⟩ := im_start hz i
  obtain ⟨ε, h0, h1⟩ := near_port hz hb hx (jS a)
  filter_upwards [Ioo_mem_nhdsGT (lt_min d0 (half_pos h0))] with t ht
  have t1 := ht.2.trans_le (min_le_left _ _)
  have t2 := ht.2.trans_le (min_le_right _ _)
  obtain ⟨e1, e2, q, q0, q2, e3⟩ := d1 t (by rw [abs_of_pos ht.1]; exact t1)
  have h7 := (h1 _).1 (by rw [e3]; exact mul_pos q0 ht.1) (by rw [e3]; nlinarith [ht.1])
  unfold Steps.reading
  rw [stp_val (gap_ne hz.mid) e1, h7, e2]
  refine read_out ?_
  rw [← start_height hθ ψ i, two_eq]

/-- **The reading of the copy `i+1` near its source, on the other side.** -/
theorem start_in (hk : flowing a.k) (i : ℕ) (ψ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (stp a (i+1)).reading a.k ψ (jS a).opp ((jS a).opp.sign * t) = jB a i ψ / lam a.k := by
  have hl : 0 < lam a.k := N62_7Fin.lam_pos hk
  obtain ⟨δ, d0, d1⟩ := im_start hz i
  obtain ⟨ε, h0, h1⟩ := near_port hz hb hx (jS a)
  filter_upwards [Ioo_mem_nhdsGT (lt_min d0 (half_pos h0))] with t ht
  have t1 := ht.2.trans_le (min_le_left _ _)
  have t2 := ht.2.trans_le (min_le_right _ _)
  obtain ⟨e1, e2, q, q0, q2, e3⟩ := d1 (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact t1)
  have h7 := (h1 _).2 (by rw [e3]; nlinarith [mul_pos q0 ht.1]) (by rw [e3]; nlinarith [ht.1])
  have e : (jS a).opp.sign * t = (jS a).sign * -t := by rw [opp_sign]; ring
  unfold Steps.reading
  rw [e, stp_val (gap_ne hz.mid) e1, h7, e2, opp_sign]
  have h9 := start_height hθ ψ i
  rw [two_eq] at h9
  have h10 : (jS a).sign * (arriveHeight a.k a.index (jS a) + a.cornerShift (jS a)) = -lam a.k := by
    unfold Arrival.cornerShift; linear_combination (-lam a.k) * sg_sq (jS a)
  rw [show -(jS a).sign * (arriveHeight a.k a.index (jS a) - turnV a (i+1) * period a.k - a.θ * chi a.k + ψ * chi a.k) = lam a.k + jB a i ψ by
    linear_combination -h9 - h10, add_div, div_self hl.ne']
  ring

end IGBlueprint.Lib.N69_3Fin
