import IGBlueprint.Lib.N4_1SlabClock
import IGBlueprint.Lib.N61_1L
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

theorem image_order_of_real_mono
    (hm : ∀ t ∈ Icc 0 (T : ℝ), StrictMonoOn (fun x : ℝ => (p.f t (x : ℂ)).re) (Icc p.left p.right))
    (hL : ∀ t ∈ Icc 0 (T : ℝ), Antitone fun i : Fin w.left.length => p.v t (.inl i))
    (hLW : ∀ t ∈ Icc 0 (T : ℝ), ∀ i : Fin w.left.length, p.v t (.inl i) ≤ p.w t)
    (hWR : ∀ t ∈ Icc 0 (T : ℝ), ∀ i : Fin w.right.length, p.w t ≤ p.v t (.inr i))
    (hR : ∀ t ∈ Icc 0 (T : ℝ), Monotone fun i : Fin w.right.length => p.v t (.inr i))
    (htieL : ∀ t ∈ Icc 0 (T : ℝ), ∀ i j, w.xL i = w.xL j → p.v t (.inl i) = p.v t (.inl j))
    (htieR : ∀ t ∈ Icc 0 (T : ℝ), ∀ i j, w.xR i = w.xR j → p.v t (.inr i) = p.v t (.inr j))
    (hw : w.legal) {u : ℝ} (hu : u ∈ Icc 0 (p.s T)) :
    (Antitone fun i : Fin w.left.length => p.V u (.inl i)) ∧
    (∀ i : Fin w.left.length, p.V u (.inl i) ≤ p.W u) ∧
    (∀ i : Fin w.right.length, p.W u ≤ p.V u (.inr i)) ∧
    (Monotone fun i : Fin w.right.length => p.V u (.inr i)) ∧
    ¬ ForceWord.ThresholdCondition w.ρL w.ρR (p.W u) (fun i => p.V u (.inl i)) (fun i => p.V u (.inr i)) := by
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
  refine ⟨hLa,hLw,hwR,hRa,N61_1.not_threshold_of_legal hw _ _ _ hLa hLw hRa hwR ?_ ?_⟩
  · intro i j hij
    rw [← hmark,← hmark,htieL t ht' i j hij]
  · intro i j hij
    rw [← hmark,← hmark,htieR t ht' i j hij]

theorem image_goodWord
    (hm : StrictMonoOn (fun x : ℝ => (p.f T (x : ℂ)).re) (Icc p.left p.right))
    (hsep : ∀ (i : Fin w.left.length) (j : Fin w.right.length), p.v T (.inl i) < p.v T (.inr j))
    (hL : Antitone fun i : Fin w.left.length => p.V (p.s T) (.inl i))
    (hLW : ∀ i : Fin w.left.length, p.V (p.s T) (.inl i) ≤ p.W (p.s T))
    (hWR : ∀ i : Fin w.right.length, p.W (p.s T) ≤ p.V (p.s T) (.inr i))
    (hR : Monotone fun i : Fin w.right.length => p.V (p.s T) (.inr i))
    (hthr : ¬ ForceWord.ThresholdCondition w.ρL w.ρR (p.W (p.s T)) (fun i => p.V (p.s T) (.inl i)) (fun i => p.V (p.s T) (.inr i))) :
    Sec2.Assembly2.GoodWord w.ρL w.ρR
      (fun i => p.V (p.s T) (.inl i)-p.W (p.s T), fun j => p.V (p.s T) (.inr j)-p.W (p.s T)) := by
  have ht : (T : ℝ) ∈ Icc 0 (T : ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hmark (i : Fin w.left.length ⊕ Fin w.right.length) :
      (p.f T (p.v T i)).re = p.V (p.s T) i := by rw [p.marks T ht i,ofReal_re]
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j
    apply sub_lt_sub_right
    rw [← hmark,← hmark]
    exact hm (p.forces (.inl i) ht) (p.forces (.inr j) ht) (hsep i j)
  · intro i j hij
    exact sub_le_sub_right (hL hij) _
  · intro i
    exact sub_nonpos.2 (hLW i)
  · intro i j hij
    exact sub_le_sub_right (hR hij) _
  · intro j
    exact sub_nonneg.2 (hWR j)
  · have h := Sec2.Assembly2.thr_sub_iff (ρL := w.ρL) (ρR := w.ρR) (p.W (p.s T)) (p.W (p.s T))
      (fun i => p.V (p.s T) (.inl i)) (fun i => p.V (p.s T) (.inr i))
    rw [sub_self] at h
    exact fun e => hthr (h.1 e)

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_order_of_real_mono
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_goodWord
