import IGBlueprint.Lib.N4_1AmbientFullReferenceLaw
import IGBlueprint.Lib.OnGood

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint ZhanGT4 N2_2Ito N2_2Adapt N2_2Integrand N4_1Hit
variable {q : ℝ} {w : Word}

set_option maxHeartbeats 1000000 in
theorem exists_ambient_full_reference_law {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hq : 0<q) (hw : w.ready)
    {R₀ : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R₀) (hRc : ∀ d, Continuous (R₀ d).2)
    (hread : ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<T →
        (T:ℝ≥0∞)≤a.life → (∀ t<T, pt (a.η t)∉targetPhysicalChart A x φ '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈targetPhysicalChart A x φ '' N.inner.edge.trace) →
        (a.path.through (targetPhysicalChart A x φ '' N.inner.edge.trace)).trace⊆
          targetPhysicalChart A x φ '' closure (onSphere N.inner.inside) →
        R₀ (referenceRecord N (targetPhysicalChart A x φ) a.path)=((T:ℝ≥0∞),fun t => a.W (min t T)))
    (ξ : HTest) :
    ∃ j : Curve → ℝ, Measurable j ∧ TendstoInMeasure
      ((chordal q w).map (referenceRecord N (targetPhysicalChart A x φ)))
      (ambientReferenceSum q w R₀ ξ) atTop j := by
  obtain ⟨e,X,hRun,hXlaw⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw.1)
  obtain ⟨F,B,hE⟩ := hRun.2.1
  haveI := hE.1
  obtain ⟨G,hG,hGa,hGood⟩ := OnGood.exists_good
    (hRun.2.2.and (hE.2.2.2.2.2.and hE.2.1.1.cont))
  let P := OnGood.onG e.law G
  haveI := OnGood.isProbabilityMeasure_onG hG hGa
  let F' := usualAugmentation (OnGood.filt F G) P
  let X' (ω : G) := X ω.1
  let B' (t : ℝ≥0) (ω : G) := B t ω.1
  have hE' := Ito.isIntegratedSLEEvolution_usualAugmentation (OnGood.evolution_onG hG hGa hE.2)
  have hXm : Measurable X' := hRun.1.comp measurable_subtype_coe
  have hg (ω : G) : (X' ω).generated ∧ (X' ω).toDrive.frozen w ∧ (X' ω).W 0=0 ∧ 0<(X' ω).life := by
    obtain ⟨⟨hf,hgen⟩,hp,hc⟩ := hGood ω.1 ω.2
    refine ⟨hgen,hf,hp.1,?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hp
    exact pos_iff_ne_zero.2 fun hz => hw.2 (h0 hz)
  have hp : Measurable (Stage.path ∘ X') := by
    convert PathMeasurable.measurable_path'.comp hXm using 1
    funext ω
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hg ω).1)
  have hmap : P.map X'=stageLaw q w := by
    rw [show X'=X ∘ Subtype.val from rfl,←Measure.map_map hRun.1 measurable_subtype_coe,OnGood.map_val hG hGa]
    exact hXlaw.2
  have hpm : HasLawOn P (Stage.path ∘ X') (chordal q w) := by
    refine ⟨hp.aemeasurable,?_⟩
    rw [chordal,←hmap]
    exact (AEMeasurable.map_map_of_aemeasurable
      (by rw [hmap]; exact PathMeasurable.aemeasurable_path hq hw.1) hXm.aemeasurable).symm
  exact ambient_full_reference_law hN hA hx hL hLi hRi hRx hK hφ hq hw
    (ZhanGT4.A1Ref.usualAugmentation_idem _ _) hXm hpm hE' (fun ω => (hGood ω.1 ω.2).2.2) hg hR hRc hread ξ

end IGBlueprint.Lib.N4_1
