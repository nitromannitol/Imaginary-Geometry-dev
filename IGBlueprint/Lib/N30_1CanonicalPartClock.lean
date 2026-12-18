import IGBlueprint.Lib.N30_1RawClock

/-! The canonical subrecord has a strictly increasing continuous
parameter in the original raw traversal. This keeps the time of a
contact even if the original curve has other visits to that point. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1CanonicalPartClock

open N4_5B

/-- Composing the raw inverse clock with the affine part parameter
preserves the absence of constant intervals. -/
theorem partP_no_constant {p : RawCurve}
    (h : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b,
      partP (Curve.ofRaw p) u v x ≠ partP (Curve.ofRaw p) u v a := by
  obtain ⟨E,hE,hEi,-,-,hErun⟩ := N30_1RawClock.exists_raw_clock h
  let A (t : unitInterval) : unitInterval := ⟨u+(v-u)*(t : ℝ),by
    constructor <;> nlinarith [t.2.1,t.2.2]⟩
  have hA : StrictMono A := by
    intro a b hab
    change u+(v-u)*(a : ℝ) < u+(v-u)*(b : ℝ)
    nlinarith [mul_lt_mul_of_pos_left (show (a : ℝ) < (b : ℝ) from hab) (sub_pos.2 huv)]
  have hAimg (a b : unitInterval) (hab : a ≤ b) : A '' Icc a b = Icc (A a) (A b) := by
    have hc : Continuous A := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    exact (hA.monotone.image_Icc_subset).antisymm (intermediate_value_Icc hab hc.continuousOn)
  intro a b hab
  obtain ⟨x,hx,hne⟩ := h (E.symm (A a)) (E.symm (A b)) (hEi (hA hab))
  have hEx : E x ∈ Icc (A a) (A b) := by
    constructor
    · simpa only [E.apply_symm_apply] using hE.monotone hx.1
    · simpa only [E.apply_symm_apply] using hE.monotone hx.2
  obtain ⟨y,hy,he⟩ := (hAimg a b hab.le).symm ▸ hEx
  refine ⟨y,hy,?_⟩
  intro heq
  change (Curve.ofRaw p).run (A y : ℝ) = (Curve.ofRaw p).run (A a : ℝ) at heq
  rw [he,← E.apply_symm_apply (A a),hErun,hErun] at heq
  exact hne heq

/-- A nondegenerate canonical part is parametrized by a strictly
increasing continuous subclock of the original raw traversal. -/
theorem exists_part_raw_clock {p : RawCurve}
    (h : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, p x ≠ p a)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ G : unitInterval → unitInterval, Continuous G ∧ StrictMono G ∧
      ∀ t : unitInterval, ((Curve.ofRaw p).part u v).run t = p (G t) := by
  obtain ⟨E,hE,hEi,-,-,hErun⟩ := N30_1RawClock.exists_raw_clock h
  obtain ⟨F,hF,hFi,-,-,hFrun⟩ := N30_1RawClock.exists_raw_clock (partP_no_constant h hu huv hv)
  let A (t : unitInterval) : unitInterval := ⟨u+(v-u)*(t : ℝ),by
    constructor <;> nlinarith [t.2.1,t.2.2]⟩
  have hA : StrictMono A := by
    intro a b hab
    change u+(v-u)*(a : ℝ) < u+(v-u)*(b : ℝ)
    nlinarith [mul_lt_mul_of_pos_left (show (a : ℝ) < (b : ℝ) from hab) (sub_pos.2 huv)]
  have hAc : Continuous A := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let G := E.symm ∘ A ∘ F.symm
  refine ⟨G,E.symm.continuous.comp (hAc.comp F.symm.continuous),hEi.comp (hA.comp hFi),?_⟩
  intro t
  have hFr := hFrun (F.symm t)
  rw [F.apply_symm_apply] at hFr
  rw [part_eq,hFr]
  change (Curve.ofRaw p).run (A (F.symm t)) = p (E.symm (A (F.symm t)))
  simpa only [E.apply_symm_apply] using hErun (E.symm (A (F.symm t)))

end IGBlueprint.Lib.N30_1CanonicalPartClock
