import IGBlueprint.Lib.N15_8FinGL
import IGBlueprint.Lib.N15_8FinMove
import IGBlueprint.Lib.N15_6S
import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N9_4FinTgt

/-!
# Node 15.8: the field in the left pocket of a landed path

`eligible_of`: the pocket over `-1` of a landed path is eligible for node 4.5. `pocket_word`: the law of its
field. `turned_zero`: in the coordinate `x ↦ -1/x` this is the field of the word of the second arm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

local notation "I" => unitInterval

variable {k : ℝ} {c : Curve} {q : Pocket}

/-- **The pocket over `-1` is eligible.** -/
theorem eligible_of (h : Inc c q) : q.eligible (outgoing k) c := by
  obtain ⟨y, hy, hf⟩ := h.land.finish
  have hy' : y < -1 := hy
  have hs := h.land.simple
  have hexit : q.exit = realPt y := by
    show q.chart pole = _
    rw [N5_3Fin.chart_pole h.spec.1, h.last]
    exact hf.symm
  have hval : (value q.exit).re = y := by rw [hexit]; rfl
  refine ⟨h.spec.1, Or.inr (Or.inr ⟨by rw [hexit]; exact OnePoint.coe_ne_infty _, ?_, ?_⟩)⟩
  · rw [hval, outgoing_eq, three_marks]
    rintro (h1 | h1)
    · linarith
    · linarith [show y = -1 from h1]
  · intro t ht
    refine ⟨fun he => ?_, fun x hx he => ?_⟩
    · rw [hexit, hf] at he
      have := hs (Ico_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ he
      linarith [ht.2]
    · have hx' : 0 < q.side.sign * x := hx
      rw [h.side] at hx'
      have hx0 : 0 < (-1 : ℝ) * x := hx'
      rcases h.land.before ⟨t, ht, rfl⟩ with h1 | ⟨u, hu, h1⟩
      · rw [he] at h1
        exact absurd h1 (N15_6P.realPt_not_half x)
      · have := N9_8.realPt_injective (h1.trans he)
        linarith [show (0 : ℝ) ≤ u from hu]

/-- The word of the field in the pocket. -/
def inside₀ (k : ℝ) : Word := three (avoid k) (-k/2) (-2)

/-- **The law of the field in the pocket.** -/
theorem pocket_word (h : Inc c q) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hG : InteractingSLE.IsGFFWithBoundaryData μ (q.inPocket k) (q.pocketHeights (outgoing k) k)
      (q.changes (outgoing k))) : μ.map (q.inPocket k) = (inside₀ k).field k := by
  have hr : (-1 : ℝ) ∈ q.side.ray := h.ray (by norm_num)
  have hsgn : q.side.sign = -1 := by rw [h.side]; rfl
  have hmarks : (outgoing k).marks = {0, -1} := by rw [outgoing_eq, three_marks]
  refine N14_1.map_eq_word_field_of_boundary hG k (inside₀ k) ?_ fun x hx => ?_
  · unfold inside₀
    rw [three_marks]
    rintro x (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hr, by rw [h.at_mark, hmarks]; exact Or.inr rfl⟩
  · have hx0 : x ≠ 0 := fun h0 => hx (Or.inl h0)
    unfold inside₀
    rw [three_heights _ _ _ hx0, Pocket.pocketHeights]
    rcases lt_or_gt_of_ne hx0 with h1 | h1
    · have hxr : x ∈ q.side.ray := h.ray h1
      have hb := N5_3Fin.coord_base h.spec.1 hxr
      have hneg : q.atReal x < 0 := by
        have h6 : 0 < q.side.sign * q.atReal x := hb.2.2
        rw [hsgn] at h6
        linarith
      have hm := N5_3Fin.atReal_mono h.spec.1
      rw [ite_eq_left h1, ite_eq_left hxr, outgoing_eq, three_heights _ _ _ hneg.ne, ite_eq_left hneg]
      by_cases h2 : x < -1
      · have h3 := hm hxr hr h2
        rw [h.at_mark] at h3
        rw [ite_eq_left h2, ite_eq_left h3]
      · have h3 := hm.monotoneOn hr hxr (not_lt.1 h2)
        rw [h.at_mark] at h3
        rw [ite_eq_right h2, ite_eq_right (not_lt.2 h3)]
    · have hxr : x ∉ q.side.ray := fun h2 => by
        have h3 : 0 < q.side.sign * x := h2
        rw [hsgn] at h3
        linarith
      rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right hxr, hsgn]
      ring

theorem endw_marks : (endw k 1).marks = {0, 1} := by
  ext x
  rw [N7_1H.mem_marks]
  simp [endw]
  tauto

theorem endw_heights {x : ℝ} (h0 : x ≠ 0) : (endw k 1).heights k x =
    if x < 0 then -lam k * (1 + (k - 4)) else lam k * (1 + if 1 ≤ x then -k/2 else 0) := by
  rw [N7_1H.heights_eq]
  change (if x < 0 then -(π / √k) * (1 + ((if x < 0 then k - 4 else 0) + 0))
    else π / √k * (1 + ((if 0 ≤ x then (0 : ℝ) else 0) + ((if 1 ≤ x then -k/2 else 0) + 0)))) = _
  rw [show lam k = π / √k from rfl]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_zero]
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le), ite_self, zero_add, add_zero]

/-- **The field of the second arm.** -/
theorem turned_zero (hk : 0 < k) :
    ((inside₀ k).field k).map (through 0 0 (chi k)) = (endw k 1).field k := by
  have := N7_1F.isProb_word k (inside₀ k)
  have hG := gff_mv (c := 0) (d := 0) (B' := (endw k 1).heights k) (S' := (endw k 1).marks) (chi k)
    (N7_1F.mean_spec k (inside₀ k)) (N7_1H.finite_marks (endw k 1)) (N7_1F.gff_word k (inside₀ k))
    fun x hx => by
      rw [endw_marks] at hx
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hp := N9_4Fin.period_lam hk
      have hi0 : 0 - (x + 0)⁻¹ ≠ 0 := by
        rw [add_zero, zero_sub]; exact neg_ne_zero.2 (inv_ne_zero hx0)
      refine ⟨by rwa [neg_zero], ?_, ?_⟩
      · unfold inside₀
        rw [three_marks]
        rintro (h | h)
        · exact hi0 h
        · have h' : 0 - (x + 0)⁻¹ = -1 := h
          rw [add_zero, zero_sub, neg_inj] at h'
          exact hx1 (by rw [← inv_inv x, h', inv_one])
      · unfold inside₀
        rw [endw_heights hx0, three_heights _ _ _ hi0, add_zero, zero_sub, neg_zero]
        rcases lt_or_gt_of_ne hx0 with h | h
        · have h2 : ¬ (-x⁻¹ < 0) := by
            rw [not_lt]; exact (neg_pos.2 (inv_lt_zero.2 h)).le
          rw [ite_eq_left h, ite_eq_right h2, ite_eq_left h, hp]
          ring
        · have h2 : -x⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 h)
          rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h2, ite_eq_right (not_lt.2 h.le), add_zero]
          by_cases h3 : 1 ≤ x
          · have h4 : ¬ (-x⁻¹ < -1) := by
              rw [neg_lt_neg_iff, not_lt]; exact inv_le_one_of_one_le₀ h3
            rw [ite_eq_left h3, ite_eq_right h4]
            unfold avoid
            ring
          · have h4 : -x⁻¹ < -1 := by
              rw [neg_lt_neg_iff]; exact (one_lt_inv₀ h).2 (not_le.1 h3)
            rw [ite_eq_right h3, ite_eq_left h4]
            unfold avoid
            ring
  exact N14_1.map_eq_word_field_of_boundary hG k (endw k 1) Subset.rfl fun _ _ => rfl

end IGBlueprint.Lib.N15_8Fin
