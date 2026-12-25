import MoT.S11M2B
import MoT.S10Sh

/-!
# 11.M2, part D: the event `Ev` and the equal lengths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (revMap revMapBdry zeroMinus zeroPlus)
open QuantumZipper.Blueprint (IsCaratheodoryRevExt)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

/-! ## `Ev` and the two accesses -/

section det
variable {V : ℝ → ℝ} {t : ℝ} {ν : Measure ℝ}

theorem ev_of_zero (hV : Continuous V) (ht : 0 ≤ t) (h1 : zeroMinus V t < 0) (h2 : 0 < zeroPlus V t)
    (he : ν (Icc (zeroMinus V t) 0) = ν (Icc 0 (zeroPlus V t))) : Ev V t ν := by
  intro hU p q hp hq
  have n1 : {x : ℝ | x < 0 ∧ revMapBdry V t x = 0}.Nonempty := by
    by_contra hc
    rw [zeroMinus, not_nonempty_iff_eq_empty.1 hc, Real.sSup_empty] at h1; exact lt_irrefl _ h1
  have n2 : {x : ℝ | 0 < x ∧ revMapBdry V t x = 0}.Nonempty := by
    by_contra hc
    rw [zeroPlus, not_nonempty_iff_eq_empty.1 hc, Real.sInf_empty] at h2; exact lt_irrefl _ h2
  have a1 : Lo V t (-1) p → zeroMinus V t ≤ -p := fun h => csSup_le n1 fun x hx => by
    have := h.le hV ht hU (z := -x) (by linarith [hx.1]) (by rw [neg_one_mul, neg_neg]; exact hx.2)
    linarith
  have a2 : Lo V t 1 q → (q : ℝ) ≤ zeroPlus V t := fun h => le_csInf n2 fun x hx =>
    h.le hV ht hU hx.1 (by rw [one_mul]; exact hx.2)
  have b1 : ∀ {s' : ℝ} {r' : ℚ}, ¬ Lo V t (-1) p → Lo V t s' r' → 0 < r' → -(p : ℝ) ≤ zeroMinus V t := fun h h' hr => by
    obtain ⟨z, z0, z1, z2⟩ := exists_zero hV ht hU h h' hr
    exact (neg_le_neg z1).trans (le_csSup (⟨0, fun x hx => hx.1.le⟩ : BddAbove {x : ℝ | x < 0 ∧ revMapBdry V t x = 0}) ⟨by linarith, by rwa [neg_one_mul] at z2⟩)
  have b2 : ∀ {s' : ℝ} {r' : ℚ}, ¬ Lo V t 1 q → Lo V t s' r' → 0 < r' → zeroPlus V t ≤ q := fun h h' hr => by
    obtain ⟨z, z0, z1, z2⟩ := exists_zero hV ht hU h h' hr
    exact (csInf_le (⟨0, fun x hx => hx.1.le⟩ : BddBelow {x : ℝ | 0 < x ∧ revMapBdry V t x = 0}) ⟨z0, by rwa [one_mul] at z2⟩).trans z1
  constructor
  · intro h h'
    exact (measure_mono (Icc_subset_Icc_left (a1 h))).trans (he.le.trans (measure_mono (Icc_subset_Icc_right (b2 h' h hp))))
  · intro h h'
    exact (measure_mono (Icc_subset_Icc_right (a2 h'))).trans (he.ge.trans (measure_mono (Icc_subset_Icc_left (b1 h h' hq))))

theorem rat_right {O : Set ℝ} (hO : IsOpen O) {z b : ℝ} (hz : z ∈ O) (hb : z < b) : ∃ r : ℚ, z < r ∧ (r : ℝ) < b ∧ (r : ℝ) ∈ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show z < min b (z + ε) from lt_min hb (by linarith))
  refine ⟨r, h1, h2.trans_le (min_le_left _ _), h ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [h2.trans_le (min_le_right b (z + ε))]

theorem rat_left {O : Set ℝ} (hO : IsOpen O) {z b : ℝ} (hz : z ∈ O) (hb : b < z) : ∃ r : ℚ, b < r ∧ (r : ℝ) < z ∧ (r : ℝ) ∈ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show max b (z - ε) < z from max_lt hb (by linarith))
  refine ⟨r, (le_max_left _ _).trans_lt h1, h2, h ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [(le_max_right b (z - ε)).trans_lt h1]

/-- For a simple hull the event gives equal lengths. -/
theorem eq_of_ev (hV : Continuous V) (ht : 0 ≤ t) {F : ℂ → ℂ} (hF : IsCaratheodoryRevExt V t F) (h1 : zeroMinus V t < 0)
    (h2 : 0 < zeroPlus V t) (c1 : Continuous fun x => ν (Icc x 0)) (c2 : Continuous fun x => ν (Icc 0 x)) (h : Ev V t ν) :
    ν (Icc (zeroMinus V t) 0) = ν (Icc 0 (zeroPlus V t)) := by
  have hU := uc_of_car hF
  have hb := QuantumZipper.Thm14WeldingData.revMapBdry_eq_of_car hF
  have z1 : revMapBdry V t (zeroMinus V t) = 0 := (hb _).trans hF.2.2.2.1
  have z2 : revMapBdry V t (zeroPlus V t) = 0 := (hb _).trans (S10.car_plus hF)
  have l1 : ∀ p : ℚ, 0 < p → (p : ℝ) < -zeroMinus V t → Lo V t (-1) p := fun p hp hlt => lo_of_car hF hp fun x hx h0 => by
    rcases S10.car_zeros hF h0 with h | h
    · linarith [hx.2]
    · linarith [hx.1]
  have l2 : ∀ q : ℚ, 0 < q → (q : ℝ) < zeroPlus V t → Lo V t 1 q := fun q hq hlt => lo_of_car hF hq fun x hx h0 => by
    rcases S10.car_zeros hF h0 with h | h
    · linarith [hx.1]
    · linarith [hx.2]
  have m1 : ∀ p : ℚ, -zeroMinus V t < p → ¬ Lo V t (-1) p := fun p hlt hL =>
    absurd (hL.le hV ht hU (z := -zeroMinus V t) (by linarith) (by rw [neg_one_mul, neg_neg]; exact z1)) (not_le.2 hlt)
  have m2 : ∀ q : ℚ, zeroPlus V t < q → ¬ Lo V t 1 q := fun q hlt hL =>
    absurd (hL.le hV ht hU h2 (by rw [one_mul]; exact z2)) (not_le.2 hlt)
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    obtain ⟨p, p1, p2, p3⟩ := rat_right (isOpen_Ioi.preimage c1) (z := zeroMinus V t) (b := 0) (show c < _ from hc2) h1
    obtain ⟨q, q1, -, q3⟩ := rat_right (isOpen_Iio.preimage c2) (z := zeroPlus V t) (b := zeroPlus V t + 1) (show _ < c from hc1)
      (by linarith)
    have hp : 0 < -p := by have : (p : ℝ) < 0 := p2; exact neg_pos.2 (by exact_mod_cast this)
    have hq : 0 < q := by have : (0 : ℝ) < q := h2.trans q1; exact_mod_cast this
    have := (h hU (-p) q hp hq).1 (l1 _ hp (by push_cast; linarith)) (m2 q q1)
    push_cast at this; rw [neg_neg] at this
    exact absurd this (not_le.2 ((show ν (Icc 0 (q : ℝ)) < c from q3).trans (show c < ν (Icc (p : ℝ) 0) from p3)))
  · obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    obtain ⟨p, -, p1, p3⟩ := rat_left (isOpen_Iio.preimage c1) (z := zeroMinus V t) (b := zeroMinus V t - 1) (show _ < c from hc1)
      (by linarith)
    obtain ⟨q, q0, q1, q3⟩ := rat_left (isOpen_Ioi.preimage c2) (z := zeroPlus V t) (b := 0) (show c < _ from hc2) h2
    have hp : 0 < -p := by have : (p : ℝ) < 0 := p1.trans h1; exact neg_pos.2 (by exact_mod_cast this)
    have hq : 0 < q := by exact_mod_cast q0
    have := (h hU (-p) q hp hq).2 (m1 _ (by push_cast; linarith)) (l2 q hq q1)
    push_cast at this; rw [neg_neg] at this
    exact absurd this (not_le.2 ((show ν (Icc (p : ℝ) 0) < c from p3).trans (show c < ν (Icc 0 (q : ℝ)) from q3)))

end det

end MoT.S11M2
