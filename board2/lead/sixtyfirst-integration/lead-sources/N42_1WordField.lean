import IGBlueprint.Boundary
import IGBlueprint.Lib.N25_2GffLaw
import InteractingSLE.Impl.ForceBoundaryData
import Mathlib.Data.List.OfFn
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
import InteractingSLE.Spec.Exist.FlowField
import InteractingSLE.Spec.Restart.RetPlumbLine

/-! Exact boundary heights and harmonic means for the word of a piecewise
constant field at a translated root and a changed angle. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1WordField


/-- The bounded harmonic extension used in `Steps.law` is the actual one. -/
theorem steps_mean_spec {b : Steps} (hb : b.valid) :
    IsBoundedHarmonicExtension b.value b.changes b.mean := by
  obtain ⟨u,hu,-⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  exact Classical.epsilon_spec ⟨u,hu⟩

/-- The `List.ofFn` force word retains the exact boundary data of its indexed
flow-line word. -/
theorem word_heights (b : Steps) (k x θ : ℝ) :
    (b.word k x θ).heights k =
      forceBoundaryData k (flowLineRhoL k b.value b.changes x θ)
        (flowLineRhoR k b.value b.changes x θ) (flowLineXL b.value b.changes x)
        (flowLineXR b.value b.changes x) := by
  funext y
  unfold Word.heights
  refine Restart.RetAux79.forceBoundaryData_eq_of_cast
    (show (b.word k x θ).left.length = flowLineNL b.value b.changes x by simp [Steps.word])
    (show (b.word k x θ).right.length = flowLineNR b.value b.changes x by simp [Steps.word])
    ?_ ?_ ?_ ?_ y
  · intro i
    exact congrArg Prod.snd (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
      flowLineRhoL k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.snd (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
      flowLineRhoR k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
      flowLineRhoL k b.value b.changes x θ j)) i)
  · intro i
    exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
      flowLineRhoR k b.value b.changes x θ j)) i)

/-- The same reindexing preserves every marked vertex, including zero. -/
theorem word_marks (b : Steps) (k x θ : ℝ) : (b.word k x θ).marks =
    forceJumpSet (flowLineXL b.value b.changes x) (flowLineXR b.value b.changes x) := by
  have el : range (b.word k x θ).xL = range (flowLineXL b.value b.changes x) := by
    have h : (b.word k x θ).left.length = flowLineNL b.value b.changes x := by simp [Steps.word]
    have he : (b.word k x θ).xL = fun i => flowLineXL b.value b.changes x (Fin.cast h i) := by
      funext i
      exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXL b.value b.changes x j,
        flowLineRhoL k b.value b.changes x θ j)) i)
    rw [he]
    exact (finCongr h).surjective.range_comp _
  have er : range (b.word k x θ).xR = range (flowLineXR b.value b.changes x) := by
    have h : (b.word k x θ).right.length = flowLineNR b.value b.changes x := by simp [Steps.word]
    have he : (b.word k x θ).xR = fun i => flowLineXR b.value b.changes x (Fin.cast h i) := by
      funext i
      exact congrArg Prod.fst (List.get_ofFn (fun j => (flowLineXR b.value b.changes x j,
        flowLineRhoR k b.value b.changes x θ j)) i)
    rw [he]
    exact (finCongr h).surjective.range_comp _
  unfold Word.marks forceJumpSet
  rw [el,er]

private theorem word_mean_spec (k : ℝ) (w : Word) :
    IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
  obtain ⟨u,hu,-⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec ⟨u,hu⟩

/-- The literal mean of the flow-line word agrees with the translated and
angle-shifted original mean throughout the half plane. -/
theorem word_mean {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ) :
    EqOn ((b.word k x θ).mean k) (fun z => b.mean (z+x)+θ*chi k) H := by
  have h := word_mean_spec k (b.word k x θ)
  rw [word_heights,word_marks] at h
  exact Exist.eqOn_flowLine_harmonicExtension hk hb x θ (steps_mean_spec hb) h

/-- At the initial root, the zero-angle word has precisely the prescribed
original field law. -/
theorem initial_word_law {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) :
    (b.word k 0 0).field k = b.law := by
  have hm : EqOn ((b.word k 0 0).mean k) b.mean H := by
    simpa using word_mean hb hk 0 0
  have e : ∀ φ : HTest, ∫ z, (b.word k 0 0).mean k z * φ z = ∫ z, b.mean z * φ z := by
    intro φ
    congr 1
    funext z
    by_cases hz : z ∈ H
    · rw [hm hz]
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [hzero,mul_zero,mul_zero]
  unfold Word.field Steps.law gffLaw GFF
  simp_rw [e]

/-- The literal GFF law of a bounded harmonic extension satisfies the
upstream boundary-field specification for every bounded extension. -/
theorem gffLaw_boundary {g : ℝ → ℝ} {J : Set ℝ} (hJ : J.Finite)
    {m : ℂ → ℝ} (hm : IsBoundedHarmonicExtension g J m) :
    IsGFFWithBoundaryData (gffLaw hWin m) id g J := by
  have hmi : LocallyIntegrableOn m (points hWin) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hG := N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  refine ⟨hG.2.1, fun u hu => ?_⟩
  have he := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hJ hm hu
  have e : ∀ φ : HTest, ∫ z, u z * φ z = ∫ z, m z * φ z := by
    intro φ
    congr 1
    funext z
    by_cases hz : z ∈ H
    · rw [he hz]
    · have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [hzero,mul_zero,mul_zero]
  simpa only [e] using hG.2.2

/-- The actual field after translation and angle shift has the law of the
word formed from the original finite boundary data at that root. -/
theorem word_flow_field_law {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ) :
    b.law.map (Exist.flowField x (θ*chi k)) = (b.word k x θ).field k := by
  have hB := gffLaw_boundary b.changes.finite_toSet (steps_mean_spec hb)
  have h := Exist.isGFFWithBoundaryData_flowField hk hb x θ hB
  rw [← word_heights, ← word_marks] at h
  let w := b.word k x θ
  have hF : w.marks.Finite := ((finite_range _).union (finite_range _)).insert 0
  have hw := gffLaw_boundary hF (word_mean_spec k w)
  have he := Exist.map_eq_of_isGFFWithBoundaryData h hw (word_mean_spec k w)
  rw [Measure.map_id] at he
  exact he

end IGBlueprint.Lib.N42_1WordField

#print axioms IGBlueprint.Lib.N42_1WordField.steps_mean_spec
#print axioms IGBlueprint.Lib.N42_1WordField.word_heights
#print axioms IGBlueprint.Lib.N42_1WordField.word_marks
#print axioms IGBlueprint.Lib.N42_1WordField.word_mean
#print axioms IGBlueprint.Lib.N42_1WordField.initial_word_law

#print axioms IGBlueprint.Lib.N42_1WordField.gffLaw_boundary
#print axioms IGBlueprint.Lib.N42_1WordField.word_flow_field_law
