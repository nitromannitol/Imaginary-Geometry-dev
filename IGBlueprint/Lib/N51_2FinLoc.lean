import IGBlueprint.Lib.N51_2FinSet
import IGBlueprint.Lib.N51_2FinCap
import IGBlueprint.Lib.N51_2FinEnF

/-!
# Node 51.2: the chord to the end of a gap, seen from the other end

The word `gapW b D a`: weight `b` at `0⁻` and `a` at `D > 0`, `a + b = K - 6`.  The chord to infinity agrees with the branch to `D`
until the visit of `[D, ∞]`; the branch to `D` is the image of a chord with forces only on the left (`retarget_gap`), so that it
rarely comes near a point of the positive axis (`near_pos`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N51_1Fin.Tre (split_ae)

local notation "I" => unitInterval

/-- Weight `b` at `0⁻` and `a` at `D`. -/
def gapW (b D a : ℝ) : Word := ⟨[(0, b)], [(D, a)]⟩

theorem gap_ordered {b D a : ℝ} (hD : 0 < D) : (gapW b D a).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · have hi := Fin.fin_one_eq_zero i; have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · have hi := Fin.fin_one_eq_zero i
    subst hi; exact le_rfl
  · have hi := Fin.fin_one_eq_zero i; have hj := Fin.fin_one_eq_zero j
    subst hi; subst hj; exact le_rfl
  · have hi := Fin.fin_one_eq_zero i
    subst hi; exact hD.le

theorem gap_left (b D a : ℝ) {r : ℝ} (hr : 0 ≤ r) : (gapW b D a).cum .left r = b := by
  refine (Fin.sum_univ_one (f := fun i : Fin 1 => if |(([(0, b)] : List (ℝ × ℝ)).get i).1| ≤ r then
    (([(0, b)] : List (ℝ × ℝ)).get i).2 else 0)).trans ?_
  simp [hr]

theorem gap_right (b : ℝ) {D : ℝ} (hD : 0 < D) (a r : ℝ) : (gapW b D a).cum .right r = if D ≤ r then a else 0 := by
  refine (Fin.sum_univ_one (f := fun i : Fin 1 => if |(([(D, a)] : List (ℝ × ℝ)).get i).1| ≤ r then
    (([(D, a)] : List (ℝ × ℝ)).get i).2 else 0)).trans ?_
  simp [abs_of_pos hD]

theorem gap_total (b D a : ℝ) : (gapW b D a).total .left = b ∧ (gapW b D a).total .right = a := by
  constructor
  · exact (Fin.sum_univ_one (f := fun i : Fin 1 => (([(0, b)] : List (ℝ × ℝ)).get i).2)).trans rfl
  · exact (Fin.sum_univ_one (f := fun i : Fin 1 => (([(D, a)] : List (ℝ × ℝ)).get i).2)).trans rfl

theorem gap_branching {K a b D : ℝ} (hK : narrow K) (ha : -2 < a) (hb : -2 < b) (hab : a + b = K - 6) (hD : 0 < D) :
    (gapW b D a).branching K := by
  refine ⟨⟨gap_ordered hD, fun s r hr => ?_⟩, fun s r hr => ?_⟩
  · cases s
    · rwa [gap_left b D a hr]
    · rw [gap_right b hD a r]
      split_ifs <;> linarith
  · cases s
    · rw [gap_left b D a hr]; linarith
    · rw [gap_right b hD a r]
      split_ifs
      · linarith
      · linarith [hK.1]

theorem retarget_gap {K a b D : ℝ} (hab : a + b = K - 6) (hD : 0 < D) :
    (gapW b D a).retarget K D = ⟨[(0, b), (-D, 0)], []⟩ := by
  have h : (gapW b D a).balance K = 0 := by
    unfold Word.balance
    rw [(gap_total b D a).1, (gap_total b D a).2]
    linarith
  unfold Word.retarget Word.positiveTarget
  rw [ite_eq_left hD, h]
  simp [gapW]

theorem tgt_left (b D : ℝ) {z : ℝ} (hz : 0 ≤ z) : Word.cum ⟨[(0, b), (-D, 0)], []⟩ .left z = b := by
  refine (Fin.sum_univ_two (f := fun i : Fin 2 => if |(([(0, b), (-D, 0)] : List (ℝ × ℝ)).get i).1| ≤ z then
    (([(0, b), (-D, 0)] : List (ℝ × ℝ)).get i).2 else 0)).trans ?_
  simp [hz]

theorem tgt_right (b D z : ℝ) : Word.cum ⟨[(0, b), (-D, 0)], []⟩ .right z = 0 :=
  Fin.sum_univ_zero (f := fun i : Fin 0 => if |(([] : List (ℝ × ℝ)).get i).1| ≤ z then (([] : List (ℝ × ℝ)).get i).2 else 0)

/-- **The chord of a legal word** runs from `0` to infinity in the closed half-plane. -/
theorem chord_side {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal K w, c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half := by
  filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h1 h2
  obtain ⟨a, ha, rfl⟩ := h2 h1
  exact ⟨by rw [N4_3Start.path_start ha.1]; simp [realPt], h1, N4_1.trace_path_subset ha.1⟩

theorem near_pos {K : ℝ} (hK : narrow K) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (a b D : ℝ), -2 < a → -2 < b → a + b = K - 6 → 0 < D →
    ∀ x : ℝ, 0 < x → ∀ h : ℝ, 0 < h →
      chordal K ((gapW b D a).retarget K D) {c | Metric.infDist (x : ℂ) c.finiteTrace ≤ 3 * h * |x|} ≤ ENNReal.ofReal (C * h ^ c) := by
  obtain ⟨a₀, C₀, h1, h2, h3⟩ := cap_narrow K 4 hK (by norm_num)
  have hK0 : 0 < K := by linarith [hK.1]
  refine ⟨min a₀ 1, 32 + 4 * C₀, lt_min h1 one_pos, min_le_right _ _, by positivity, ?_⟩
  intro a b D ha hb hab hD x hx h hh
  set c := min a₀ 1 with hc
  have hc0 : 0 < c := lt_min h1 one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hl := N35_3.sums35 K _ hK.1 (gap_branching hK ha hb hab hD) D hD.ne'
  have hP := StageLaw.isProbabilityMeasure_chordal hK0 hl.1
  have hhc : 0 < h ^ c := Real.rpow_pos_of_pos hh c
  by_cases h4 : h < 1 / 32
  · have h5 := h3 _ (N5_2.ready_of_legal hl) (fun z hz => by
        rw [retarget_gap hab hD]
        rw [tgt_left b D hz]
        linarith [hK.2]) x hx (fun z _ => by rw [retarget_gap hab hD, tgt_right])
        (fun z _ => by rw [retarget_gap hab hD, tgt_right]) (4 * h) ⟨by linarith, by linarith⟩
    have h6 : ∀ᵐ c' ∂chordal K ((gapW b D a).retarget K D), c'.start = pt 0 := (chord_side hK0 hl).mono fun _ h => h.1
    calc _ ≤ chordal K ((gapW b D a).retarget K D) (N9_2.approaches x (4 * h)) := by
          refine measure_mono_ae ?_
          filter_upwards [h6] with c' h7 h8
          have h9 : c'.finiteTrace.Nonempty := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, h7⟩
          have h10 : Metric.infDist (x : ℂ) c'.finiteTrace < 4 * h * |x| := by
            refine lt_of_le_of_lt h8 ?_
            have := mul_pos hh (abs_pos.2 hx.ne')
            nlinarith
          obtain ⟨z, hz, h11⟩ := (Metric.infDist_lt_iff h9).1 h10
          exact ⟨z, hz, by rw [Metric.mem_ball, dist_comm]; exact h11⟩
      _ ≤ ENNReal.ofReal (C₀ * (4 * h) ^ a₀) := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal h5
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h7 : (4 * h) ^ a₀ ≤ (4 * h) ^ c :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (min_le_left _ _)
          have h8 : (4 * h) ^ c ≤ 4 * h ^ c := by
            rw [Real.mul_rpow (by norm_num) hh.le]
            refine mul_le_mul_of_nonneg_right ?_ hhc.le
            calc (4:ℝ) ^ c ≤ 4 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
              _ = 4 := Real.rpow_one 4
          have h9 := mul_le_mul_of_nonneg_left (h7.trans h8) h2.le
          nlinarith
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (1:ℝ) ≤ (32 * h) ^ c := Real.one_le_rpow (by linarith [not_lt.1 h4]) hc0.le
    rw [Real.mul_rpow (by norm_num) hh.le] at h5
    have h6 : (32:ℝ) ^ c ≤ 32 := by
      calc (32:ℝ) ^ c ≤ 32 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
        _ = 32 := Real.rpow_one 32
    have h7 := mul_le_mul_of_nonneg_right h6 hhc.le
    have h8 := mul_pos h2 hhc
    linarith

/-- The image of a boundary point under the map to the target. -/
theorem target_real {D x : ℝ} (h : x ≠ -D) : targetMap D (realPt x) = realPt (D * x / (D + x)) := by
  have h1 : ((x : ℝ) : ℂ) ≠ -((D : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]
    exact fun h2 => h (Complex.ofReal_injective h2)
  show (if ((x : ℝ) : ℂ) = -((D : ℝ) : ℂ) then pole else pt (((D : ℝ) : ℂ) * ((x : ℝ) : ℂ) / (((D : ℝ) : ℂ) + ((x : ℝ) : ℂ)))) = _
  rw [ite_eq_right h1]
  unfold realPt
  push_cast
  rfl

theorem target_pole (D : ℝ) : targetMap D pole = realPt D := rfl

theorem branch_pole (K : ℝ) (w : Word) (g : HField) : targetBranch K w pole g = graphPath K w g := by
  have h : pole ≠ pt 0 := OnePoint.infty_ne_coe _
  unfold targetBranch
  rw [ite_eq_right h, ite_eq_left rfl]

theorem branch_real (K : ℝ) (w : Word) {x : ℝ} (hx : x ≠ 0) (g : HField) :
    targetBranch K w (realPt x) g = (graphPath K (w.retarget K x) (targetField K x g)).map (targetMap x) := by
  have h1 : realPt x ≠ pt 0 := fun h => hx (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h))
  have h2 : realPt x ≠ pole := OnePoint.coe_ne_infty _
  unfold targetBranch
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (N7_3Fin.realPt_not_half _)]
  rfl

end IGBlueprint.Lib.N51_2Fin
