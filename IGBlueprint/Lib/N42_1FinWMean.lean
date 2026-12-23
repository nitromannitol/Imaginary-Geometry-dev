import IGBlueprint.Lib.N42_1FinMWord
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N37_3Kern0

/-!
# Node 42.1: the mean of a word is measurable in the word

`measurable_mean_int`: the pairing of the mean with a test; `measurable_wfield`: the law of the field of a
word as a kernel in the word.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint InteractingSLE.Impl

/-- The mean by the formula of the bounded harmonic extension. -/
def wm (k : ℝ) (w : Word) (z : ℂ) : ℝ :=
  Real.pi / Real.sqrt k * (-1 + 2 * jumpExt 0 z
    - (w.left.map fun m => m.2 * (1 - jumpExt (min 0 m.1) z)).sum
    + (w.right.map fun m => m.2 * jumpExt (max 0 m.1) z).sum)

theorem mean_eq_wm (k : ℝ) (w : Word) : EqOn (w.mean k) (wm k w) IGBlueprint.H := by
  intro z hz
  rw [N37_3A.eqOn_mean w k hz]
  unfold forceExt wm InteractingSLE.Ito.weightWord
  simp only
  have h1 : ∀ (l : Marks) (g : ℝ × ℝ → ℝ), ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := fun l g =>
    Fin.sum_univ_fun_getElem l g
  rw [← h1 w.left fun m => m.2 * (1 - jumpExt (min 0 m.1) z),
    ← h1 w.right fun m => m.2 * jumpExt (max 0 m.1) z]
  rfl

theorem measurable_jump {α : Type} [MeasurableSpace α] {b : α → ℝ} {c : α → ℂ} (hb : Measurable b)
    (hc : Measurable c) : Measurable fun q => jumpExt (b q) (c q) := by
  simp_rw [jumpExt_eq]
  exact measurable_const.sub ((Complex.measurable_arg.comp
    (hc.sub (Complex.measurable_ofReal.comp hb))).div_const _)

theorem measurable_wmL : Measurable fun p : Word × ℂ =>
    (p.1.left.map fun m => m.2 * (1 - jumpExt (min 0 m.1) p.2)).sum := by
  have hL : Measurable fun q : (Word × ℂ) × (ℝ × ℝ) => q.2.2 * (1 - jumpExt (min 0 q.2.1) q.1.2) :=
    (measurable_snd.comp measurable_snd).mul (measurable_const.sub
      (measurable_jump (measurable_const.min (measurable_fst.comp measurable_snd))
        (measurable_snd.comp measurable_fst)))
  have hl : Measurable fun p : Word × ℂ => p.1.left := measurable_atSide measurable_fst .left
  have h := measurable_sum_map hl (f := fun (p : Word × ℂ) (m : ℝ × ℝ) =>
    m.2 * (1 - jumpExt (min 0 m.1) p.2)) hL
  exact h

theorem measurable_wmR : Measurable fun p : Word × ℂ =>
    (p.1.right.map fun m => m.2 * jumpExt (max 0 m.1) p.2).sum := by
  have hR : Measurable fun q : (Word × ℂ) × (ℝ × ℝ) => q.2.2 * jumpExt (max 0 q.2.1) q.1.2 :=
    (measurable_snd.comp measurable_snd).mul
      (measurable_jump (measurable_const.max (measurable_fst.comp measurable_snd))
        (measurable_snd.comp measurable_fst))
  have hl : Measurable fun p : Word × ℂ => p.1.right := measurable_atSide measurable_fst .right
  have h := measurable_sum_map hl (f := fun (p : Word × ℂ) (m : ℝ × ℝ) =>
    m.2 * jumpExt (max 0 m.1) p.2) hR
  exact h

theorem measurable_wm (k : ℝ) : Measurable fun p : Word × ℂ => wm k p.1 p.2 := by
  have h0 : Measurable fun p : Word × ℂ => jumpExt 0 p.2 := measurable_jump measurable_const measurable_snd
  have h := (((h0.const_mul 2).const_add (-1)).sub measurable_wmL).add measurable_wmR
  have h3 := h.const_mul (Real.pi / Real.sqrt k)
  exact h3

/-- **The pairing of the mean with a test is measurable in the word.** -/
theorem measurable_mean_int (k : ℝ) (φ : HTest) : Measurable fun w : Word => ∫ z, w.mean k z * φ z := by
  have h1 : Measurable fun p : Word × ℂ => wm k p.1 p.2 * φ p.2 :=
    (measurable_wm k).mul (φ.continuous.measurable.comp measurable_snd)
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  have h3 : (fun w : Word => ∫ z, w.mean k z * φ z) = fun w => ∫ z, wm k w z * φ z :=
    funext fun w => N37_3K0.integral_eq_of_eqOn (mean_eq_wm k w) φ
  rw [h3]
  exact h2

/-- **The law of the field of a word is a kernel.** -/
theorem measurable_wfield (k : ℝ) : Measurable fun w : Word => w.field k :=
  N37_3.measurable_gffLaw_comp (fun w => N37_3.locInt_mean k w) (measurable_mean_int k)

end IGBlueprint.Lib.N42_1Fin
