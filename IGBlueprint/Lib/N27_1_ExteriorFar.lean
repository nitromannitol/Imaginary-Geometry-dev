import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: a far point of the real axis which dominates the past. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ExteriorFar {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    (hInf : Tendsto (fun r : ℝ => (ψ r).re) atTop atTop)
    (hd : ∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re)
    (hm : ∃ a : ℝ, 0 < a ∧ StrictMonoOn (fun r : ℝ => (ψ r).re) (Ici a))
    (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ M < (ψ R).re ∧ ∀ r ∈ Icc 0 R, 0 < (dd ψ (r : ℂ) R).re := by
  obtain ⟨a, ha, hmono⟩ := hm
  have hmap : MapsTo (fun r : ℝ => (r : ℂ)) (Icc 0 a) (insert (0 : ℂ) {w : ℂ | 0 < w.re}) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact Or.inl (by simp [← h])
    · exact Or.inr (by simpa using h)
  have hcont : ContinuousOn (fun r : ℝ => (ψ r).re) (Icc 0 a) :=
    Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn hmap)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  obtain ⟨R, hR1, hR2, hR3⟩ :=
    ((eventually_gt_atTop a).and (hd.and (hInf.eventually_gt_atTop (max M B)))).exists
  refine ⟨R, ha.trans hR1, (le_max_left _ _).trans_lt hR3, fun r hr => ?_⟩
  rcases eq_or_lt_of_le hr.2 with h | h
  · rw [h, show dd ψ (R : ℂ) R = deriv ψ R from if_pos rfl]
    exact hR2
  have hlt : (ψ r).re < (ψ R).re := by
    rcases le_or_gt r a with h' | h'
    · exact (hB ⟨r, ⟨hr.1, h'⟩, rfl⟩).trans_lt ((le_max_right _ _).trans_lt hR3)
    · exact hmono h'.le hR1.le h
  have hne : (r : ℂ) ≠ (R : ℂ) := fun e => h.ne (Complex.ofReal_injective e)
  have e : dd ψ (r : ℂ) R = (ψ R - ψ r) / ((R - r : ℝ) : ℂ) := by
    rw [show dd ψ (r : ℂ) R = (ψ r - ψ R) / ((r : ℂ) - R) from if_neg hne, Complex.ofReal_sub,
      ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [e, Complex.div_ofReal_re, Complex.sub_re]
  exact div_pos (sub_pos.2 hlt) (sub_pos.2 h)

end IGBlueprint.Lib.N27_1
