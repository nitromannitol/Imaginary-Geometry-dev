import IGBlueprint.Lib.N14_1PocketShift
import IGBlueprint.Lib.N5_3

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib
/-- The target word can be represented using the holder's original marks
and two added root increments. This keeps the genuine change set under
control even when the given target word has extra passive marks. -/
theorem shifted_word_cum {k d : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.ordered) (hv : v.legal) (h : DiffBy k d w v) :
    let u := w.more (d/lam k) (-(d/lam k))
    u.legal ∧ (∀ s r, 0 ≤ r → u.cum s r = v.cum s r) ∧ u.marks = w.marks ∧
      (∀ x, u.heights k x = w.heights k x-d) := by
  intro u
  have hc (s : Side) (r : ℝ) (hr : 0 ≤ r) : u.cum s r = v.cum s r := by
    rw [N14_1.cum_more' _ _ _ _ hr]
    obtain ⟨hR,hL⟩ := cum_of_diffBy hk hw hv.1 h hr
    cases s <;> simp [Side.select,hR,hL] <;> ring
  refine ⟨⟨N14_1.ordered_more' hw _ _,fun s r hr => by rw [hc s r hr]; exact hv.2 s r hr⟩,hc,
    N14_1.marks_more_eq w _ _,?_⟩
  intro x
  have hlam := lam_pos hk
  change (w.more (d/lam k) (-(d/lam k))).heights k x = _
  rw [N14_1.heights_more]
  split_ifs <;> field_simp [hlam.ne'] <;> ring

end IGBlueprint.Lib.N5_3
