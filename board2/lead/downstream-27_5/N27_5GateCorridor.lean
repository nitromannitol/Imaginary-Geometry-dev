import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N5_2Y

/-! The single common corridor field is compared to the fixed gate
law. The corridor clause of 4.1 permits any ordered word, so the
zero-angle word at zero gives the literal unshifted step-data law.
The individual graph comparisons may still use their own translated
and angle-shifted fields. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_5GateCorridor

/-- In a proper union fiber, the matched mean of the unshifted
normalized gate gives exactly the reference field measure class.
This application needs no legality or survival assertion for the
zero-angle word used in the field comparison. -/
theorem corridor_gate_equivalent {k : ℝ} (hk : 0<k) (b : Steps) (hb : b.valid)
    (C : Corridor) (V : Window) (m : ℂ→ℝ) (hfit : C.fits V)
    (hm : Harmonic (points V) m)
    (hmatch : ∀ x∈C.contacts,∃ r>0,∀ t∈Ioo (x-r) (x+r),
      Tendsto (fun z=>m (C.f z)-chi k*C.a z-b.mean z) (𝓝[H] (t:ℂ)) (𝓝 0)) :
    Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      (b.law.map (restrictField C.obs)) := by
  let w := b.word k 0 0
  have hw : w.ordered := N5_2.word_ordered b k 0 0
  have hmean : EqOn (w.mean k) b.mean H := by
    simpa [w] using N42_1WordField.word_mean hb hk 0 0
  have hmw : C.matched k w m := by
    intro x hx
    obtain ⟨r,hr,hx'⟩ := hmatch x hx
    refine ⟨r,hr,fun t ht=>?_⟩
    refine (hx' t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hmean hz]
  have h := (n4_1 k hk).2 C V w m hfit hw hm hmw
  unfold Corridor.comparison at h
  rw [show w.field k=b.law from N42_1WordField.initial_word_law hb hk] at h
  exact h

end IGBlueprint.Lib.N27_5GateCorridor

#print axioms IGBlueprint.Lib.N27_5GateCorridor.corridor_gate_equivalent
