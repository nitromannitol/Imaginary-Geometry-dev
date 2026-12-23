import IGBlueprint.Lib.N44_3FinDefs
import IGBlueprint.Lib.N44_1FinFilOrd
import IGBlueprint.Lib.N44_1FinTur
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N39_2FinQ

/-!
# Node 44.3, DiskStep

In the disc coordinate the two arms are a crosscut of the unit disc. The line interval between their ends is an arc of the circle
through `-1`; the rest of the circle is its image under the exchange of ends. So the side of the opening is the inside of a Jordan
curve which misses the point `1` (the pole).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N44_3Fin

open IGBlueprint
open IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N44_1Fin
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn)

/-- The real point `x` on the circle. -/
def rp (x : ℝ) : ℂ := IGBlueprint.cayley (realPt x)

theorem mem_cl (x : ℝ) : realPt x ∈ closure half := frontier_subset_closure (N17_2Far.pt_real_mem x)

theorem norm_rp (x : ℝ) : ‖rp x‖ = 1 := norm_real_round x

theorem rp_inj {x y : ℝ} (h : rp x = rp y) : x = y :=
  N43_3Fin.realPt_injective (cayley_inj (mem_cl x) (mem_cl y) h)

theorem continuous_rp : Continuous rp := continuousOn_toRound.comp_continuous N43_3Fin.continuous_realPt mem_cl

theorem rp_zero : rp 0 = -1 := by
  show ((0 : ℝ) - Complex.I : ℂ) / ((0 : ℝ) + Complex.I) = -1
  rw [Complex.ofReal_zero, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]

theorem rp_ne_one (x : ℝ) : rp x ≠ 1 := fun h => by
  have h1 : IGBlueprint.cayley (realPt x) = IGBlueprint.cayley pole := h
  exact OnePoint.coe_ne_infty _ (cayley_inj (mem_cl x) N17_2Chart.pole_mem h1)

theorem rp_inv {x : ℝ} (hx : x ≠ 0) : -rp (-x⁻¹) = rp x := by
  have h1 : (x : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h2 : ((-x⁻¹ : ℝ) : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h3 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  show -((((-x⁻¹ : ℝ) : ℂ) - Complex.I) / (((-x⁻¹ : ℝ) : ℂ) + Complex.I)) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)
  rw [← neg_div, div_eq_div_iff h2 h1]
  push_cast
  field_simp
  linear_combination 2 * (x : ℂ) * Complex.I_sq

/-- A point of the circle is `1` or a real point. -/
theorem circle_cases {q : ℂ} (hq : ‖q‖ = 1) : q = 1 ∨ ∃ x, q = rp x := by
  have h1 := toRound_ofRound q
  have h2 : ofRound q ∈ closure half := ofRound_mem hq.le
  rcases N5_3Fin.closed_half_cases h2 with h | ⟨z, hz, h⟩
  · left; rw [← h1, h]; rfl
  · right
    have h3 : ¬ 0 < z.im := fun h4 => by
      have := mem_ball_zero_iff.1 (toRound_mem_ball (x := ofRound q) (h ▸ ⟨z, h4, rfl⟩))
      rw [h1, hq] at this; exact lt_irrefl _ this
    have h4 : (0 : ℝ) ≤ z.im := hz
    refine ⟨z.re, ?_⟩
    have h5 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp; linarith)
    rw [← h1, h, h5]; simp; rfl

/-- The two arcs of the circle between the real points `x < 0 < y`. -/
theorem circle_arcs {x y : ℝ} (hx : x < 0) (hy : 0 < y) : ∃ u v : ℝ → ℂ, IsArcFrom u (rp x) (rp y) ∧ IsArcFrom v (rp x) (rp y) ∧
    arc u ∩ arc v ⊆ {rp x, rp y} ∧ arc u ∪ arc v = sphere 0 1 ∧ arc u = rp '' Icc x y ∧ (1 : ℂ) ∈ arc v ∧ (-1 : ℂ) ∈ arc u := by
  have hx' : 0 < -x⁻¹ := neg_pos.2 (inv_lt_zero.2 hx)
  have hy' : -y⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hy)
  let u : ℝ → ℂ := fun t => rp (x + t * (y - x))
  let v : ℝ → ℂ := fun t => -rp (-x⁻¹ + t * (-y⁻¹ - -x⁻¹))
  have hu : arc u = rp '' Icc x y := by
    ext q; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hd : 0 < y - x := by linarith
      refine ⟨(r - x) / (y - x), ⟨div_nonneg (by linarith [hr.1]) hd.le, (div_le_one hd).2 (by linarith [hr.2])⟩, ?_⟩
      show rp _ = rp r
      congr 1; field_simp; ring
  have hv : arc v = (fun r => -rp r) '' Icc (-y⁻¹) (-x⁻¹) := by
    ext q; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hd : 0 < -x⁻¹ - -y⁻¹ := by linarith
      refine ⟨(-x⁻¹ - r) / (-x⁻¹ - -y⁻¹), ⟨div_nonneg (by linarith [hr.2]) hd.le, (div_le_one hd).2 (by linarith [hr.1])⟩, ?_⟩
      show -rp _ = -rp r
      congr 2
      have := div_mul_cancel₀ (-x⁻¹ - r) hd.ne'
      linear_combination -this
  have sgn : ∀ {r s : ℝ}, rp r = -rp s → s ≠ 0 ∧ r = -s⁻¹ := by
    intro r s h
    have hs : s ≠ 0 := by
      rintro rfl
      rw [rp_zero, neg_neg] at h
      exact rp_ne_one r h
    refine ⟨hs, rp_inj ?_⟩
    have := rp_inv (inv_ne_zero hs |> neg_ne_zero.2)
    rw [inv_neg, inv_inv, neg_neg] at this
    rw [h, this]
  refine ⟨u, v, ⟨(continuous_rp.comp (by fun_prop)).continuousOn, ?_, ?_, ?_⟩,
    ⟨(continuous_rp.comp (by fun_prop)).neg.continuousOn, ?_, ?_, ?_⟩, ?_, ?_, hu, ?_, ?_⟩
  · intro s _ t _ h
    have := rp_inj h
    exact mul_right_cancel₀ (show y - x ≠ 0 by linarith) (by linarith)
  · show rp _ = _; congr 1; ring
  · show rp _ = _; congr 1; ring
  · intro s _ t _ h
    have := rp_inj (neg_injective h)
    exact mul_right_cancel₀ (show -y⁻¹ - -x⁻¹ ≠ 0 by linarith) (by linarith)
  · show -rp _ = _; rw [zero_mul, add_zero]; exact rp_inv hx.ne
  · show -rp _ = _; rw [one_mul, add_sub_cancel]; exact rp_inv hy.ne'
  · rw [hu, hv]
    rintro _ ⟨⟨r, hr, rfl⟩, s, hs, h⟩
    obtain ⟨h0, rfl⟩ := sgn h.symm
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · right
      have h2 : s⁻¹ ≤ -y := by
        have := (inv_le_inv_of_neg (by linarith) (by linarith)).2 hs.1
        rwa [inv_neg, inv_inv] at this
      show rp _ = rp y
      congr 1; linarith [hr.2]
    · left
      have h2 : -x ≤ s⁻¹ := by
        have := inv_anti₀ h1 hs.2
        rwa [inv_neg, inv_inv] at this
      show rp _ = rp x
      congr 1; linarith [hr.1]
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rw [hu, hv]
      rintro _ (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
      · exact mem_sphere_zero_iff_norm.2 (norm_rp r)
      · exact mem_sphere_zero_iff_norm.2 ((norm_neg _).trans (norm_rp r))
    · rw [hu, hv]
      rcases circle_cases (mem_sphere_zero_iff_norm.1 hq) with rfl | ⟨r, rfl⟩
      · right; exact ⟨0, ⟨hy'.le, hx'.le⟩, by show -rp 0 = 1; rw [rp_zero, neg_neg]⟩
      · by_cases h1 : r < x
        · right
          refine ⟨-r⁻¹, ⟨?_, ?_⟩, rp_inv (by linarith)⟩
          · linarith [neg_pos.2 (inv_lt_zero.2 (h1.trans hx))]
          · exact neg_le_neg ((inv_le_inv_of_neg hx (h1.trans hx)).2 h1.le)
        · by_cases h2 : y < r
          · right
            refine ⟨-r⁻¹, ⟨neg_le_neg (inv_anti₀ hy h2.le), ?_⟩, rp_inv (by linarith)⟩
            linarith [inv_pos.2 (hy.trans h2)]
          · left; exact ⟨r, ⟨not_lt.1 h1, not_lt.1 h2⟩, rfl⟩
  · rw [hv]; exact ⟨0, ⟨hy'.le, hx'.le⟩, by show -rp 0 = 1; rw [rp_zero, neg_neg]⟩
  · rw [hu]; exact ⟨0, ⟨hx.le, hy.le⟩, rp_zero⟩

end IGBlueprint.Lib.N44_3Fin
