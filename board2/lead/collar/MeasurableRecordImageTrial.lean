import IGBlueprint.Lib.N4_1RecordControlRead
import IGBlueprint.Lib.N4_1RecordImageControlReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper InteractingSLE IGBlueprint ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- The actual image clock, driver and every retained mark at an
arbitrary stopped time are jointly Borel on a measurable family of
protected original records. -/
theorem measurable_protected_image_reads {Y : Type} [MeasurableSpace Y]
    {W : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0}
    (hWm : ∀ t, Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d))
    (hW0 : ∀ d, W d 0=0) (hT : Measurable T)
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ d, ProtectedChartGeometry (fun u : ℝ => W d u.toNNReal) (T d) a l r K φ)
    (q : ℝ) (w : Word) {nL nR : ℕ} (eL : Fin nL ↪ Fin w.left.length) (eR : Fin nR ↪ Fin w.right.length)
    (hL : ∀ i, w.xL (eL i)∈Icc l 0) (hR : ∀ i, w.xR (eR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range eL → w.xL i≤l) (hRo : ∀ i, i∉range eR → r≤w.xR i) :
    Measurable (fun d : ℝ≥0 × Y => recordImageClock a K (W d.2) (min d.1 (T d.2))) ∧
    Measurable (fun d : ℝ≥0 × Y => recordImageValue a K (W d.2) (min d.1 (T d.2))) ∧
    ∀ i, Measurable (fun d : ℝ≥0 × Y => recordImageMark a K w.xL w.xR eL eR (W d.2) (min d.1 (T d.2)) i) := by
  let F : Filtration ℝ≥0 ‹MeasurableSpace Y› := ⊤
  have hA : Adapted F (fun t d => W d t) := fun t => hWm t
  have hstop : IsStoppingTime F (fun d => (T d:WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet {d | (T d:WithTop ℝ≥0)≤t}
    simpa only [WithTop.coe_le_coe] using (measurableSet_le hT (measurable_const (a:=t)))
  obtain ⟨hControls,_⟩ := record_control_reads hA hWc hW0 hstop ha hl hr hra hK hφ p
    q w.xL w.ρL w.xR w.ρR eL eR hL hR hLo hRo
  obtain ⟨hVal,hMark⟩ := record_image_control_reads hA hWc hW0 hstop ha hl hr hra hK hφ p
    q w.xL w.ρL w.xR w.ρR eL eR hL hR hLo hRo
  have hJoint {Y₀ : ℝ≥0 → Y → ℝ} (hY : StoppedScalarRead F T Y₀) :
      Measurable (fun d : ℝ≥0 × Y => Y₀ d.1 d.2) :=
    measurable_uncurry_of_continuous_of_measurable hY.continuous (fun t => (hY.adapted t).measurable)
  refine ⟨?_,hJoint hVal,fun i => hJoint (hMark i)⟩
  have h := hJoint (hControls (4:Fin 7))
  simpa [recordControlVector] using h

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.measurable_protected_image_reads
