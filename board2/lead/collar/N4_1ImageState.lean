import IGBlueprint.Lib.N4_1SlabClock
import InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprint.Chordal
import InteractingSLE.Spec.Sec2.Assembly2Life
import InteractingSLE.Spec.Sec2.Assembly2Cont

/-! The image force system has an ordered legal state wherever the
original shared force system has that state. Ties are preserved
exactly by the real chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {w : Word} {T : ℝ≥0} (p : SharedSlab (Fin w.left.length ⊕ Fin w.right.length) T)

theorem image_state_of_real_mono
    (hm : ∀ t ∈ Icc 0 (T : ℝ), StrictMonoOn (fun x : ℝ => (p.f t (x : ℂ)).re) (Icc p.left p.right))
    (hL : ∀ t ∈ Icc 0 (T : ℝ), Antitone fun i : Fin w.left.length => p.v t (.inl i))
    (hLW : ∀ t ∈ Icc 0 (T : ℝ), ∀ i : Fin w.left.length, p.v t (.inl i) ≤ p.w t)
    (hWR : ∀ t ∈ Icc 0 (T : ℝ), ∀ i : Fin w.right.length, p.w t ≤ p.v t (.inr i))
    (hR : ∀ t ∈ Icc 0 (T : ℝ), Monotone fun i : Fin w.right.length => p.v t (.inr i))
    {u : ℝ} (hu : u ∈ Icc 0 (p.s T)) :
    (Antitone fun i : Fin w.left.length => p.V u (.inl i)) ∧
    (∀ i : Fin w.left.length, p.V u (.inl i) ≤ p.W u) ∧
    (∀ i : Fin w.right.length, p.W u ≤ p.V u (.inr i)) ∧
    (Monotone fun i : Fin w.right.length => p.V u (.inr i)) ∧
    (∀ i : Fin w.left.length, ∀ t : ℝ≥0, t ≤ T → p.s t = u →
      (p.V u (.inl i) = p.W u ↔ p.v t (.inl i) = p.w t)) ∧
    (∀ j : Fin w.right.length, ∀ t : ℝ≥0, t ≤ T → p.s t = u →
      (p.V u (.inr j) = p.W u ↔ p.v t (.inr j) = p.w t)) := by
  obtain ⟨t,ht,rfl⟩ := p.read_clock hu
  have ht' : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩
  have hmark (i : Fin w.left.length ⊕ Fin w.right.length) :
      (p.f t (p.v t i)).re = p.V (p.s t) i := by rw [p.marks t ht' i,ofReal_re]
  have hdriver : (p.f t (p.w t : ℂ)).re = p.W (p.s t) := by rw [p.mapped t ht',ofReal_re]
  have hLa : Antitone fun i : Fin w.left.length => p.V (p.s t) (.inl i) := by
    intro i j hij
    change p.V (p.s t) (.inl j) ≤ p.V (p.s t) (.inl i)
    rw [← hmark,← hmark]
    exact (hm t ht').monotoneOn (p.forces (.inl j) ht') (p.forces (.inl i) ht') (hL t ht' hij)
  have hLw : ∀ i : Fin w.left.length, p.V (p.s t) (.inl i) ≤ p.W (p.s t) := by
    intro i
    rw [← hmark,← hdriver]
    exact (hm t ht').monotoneOn (p.forces (.inl i) ht') (p.driver ht') (hLW t ht' i)
  have hwR : ∀ i : Fin w.right.length, p.W (p.s t) ≤ p.V (p.s t) (.inr i) := by
    intro i
    rw [← hmark,← hdriver]
    exact (hm t ht').monotoneOn (p.driver ht') (p.forces (.inr i) ht') (hWR t ht' i)
  have hRa : Monotone fun i : Fin w.right.length => p.V (p.s t) (.inr i) := by
    intro i j hij
    change p.V (p.s t) (.inr i) ≤ p.V (p.s t) (.inr j)
    rw [← hmark,← hmark]
    exact (hm t ht').monotoneOn (p.forces (.inr i) ht') (p.forces (.inr j) ht') (hR t ht' hij)
  have hc (i : Fin w.left.length ⊕ Fin w.right.length) {s : ℝ≥0} (hs : s ≤ T) :
      p.V (p.s s) i = p.W (p.s s) ↔ p.v s i = p.w s := by
    have hs' : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg,NNReal.coe_le_coe.2 hs⟩
    have hm' := (hm s hs').injOn
    have hmark' : (p.f s (p.v s i)).re = p.V (p.s s) i := by rw [p.marks s hs' i,ofReal_re]
    have hdriver' : (p.f s (p.w s : ℂ)).re = p.W (p.s s) := by rw [p.mapped s hs',ofReal_re]
    rw [← hmark',← hdriver']
    exact ⟨hm' (p.forces i hs') (p.driver hs'),fun h => congrArg (fun x : ℝ => (p.f s (x : ℂ)).re) h⟩
  refine ⟨hLa,hLw,hwR,hRa,?_,?_⟩
  · intro i s hs h
    rw [← h]
    exact hc (.inl i) hs
  · intro j s hs h
    rw [← h]
    exact hc (.inr j) hs

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_state_of_real_mono
