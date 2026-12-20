import IGBlueprint.Lib.N4_1AmbientReferenceClosedStop
import IGBlueprint.Lib.N4_1AmbientReferenceRecordStopRead
import IGBlueprint.Lib.N4_1AmbientReferenceFullIntegral
import IGBlueprint.Lib.N4_1AmbientFrozenAdapted
import IGBlueprint.Lib.N4_1ReferenceSupport

/-! On the actual reference chordal law, predictable sums read from
the common physical record converge to one Borel tested scalar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N2_2Ito N2_2Adapt N2_2Integrand N4_1Hit
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {q : ℝ} {w : Word}

set_option maxHeartbeats 1000000 in
theorem ambient_full_reference_law {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hq : 0<q) (hw : w.ready) (hF : usualAugmentation F P=F)
    (hX : Measurable X) (hlaw : HasLawOn P (Stage.path ∘ X) (chordal q w))
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) B (drvζ X))
    (hBc : ∀ ω, Continuous (B · ω))
    (hg : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen w ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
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
  let f := targetPhysicalChart A x φ
  let E := f '' N.inner.edge.trace
  have hWc (ω : Ω) : Continuous (X ω).W := (hg ω).2.1.1
  obtain ⟨hfc,hfi,_,hfJ⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  have hJ : N.inner.edge.trace⊆closure (onSphere N.inner.inside) := fun p hp =>
    frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hEc : IsClosed E := ((isCompact_trace N.inner.edge).image_of_continuousOn (hfc.mono hJ)).isClosed
  have hex : ∀ᵐ ω ∂P, ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤(X ω).life ∧
      (∀ t<T, pt ((X ω).η t)∉E) ∧ ((T:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η T)∈E) := ae_of_all _ fun ω => by
    obtain ⟨T,hT,hTl,hbe,hte,_⟩ := reference_image_stop hN hA hx hL hLi hRi hRx hK hφ (hg ω).1 (hg ω).2.2.2
    refine ⟨T,hT,hTl,fun t ht h => hbe t ht (OnePoint.coe_injective.mem_set_image.1 (hfJ ▸ h)),?_⟩
    refine hte.imp id (fun h => ?_)
    change pt ((X ω).η T)∈f '' N.inner.edge.trace
    rw [show f '' N.inner.edge.trace=pt '' (targetInitialChart (A.wall x) φ '' launchCapEdge N A) from hfJ]
    exact ⟨_,h,rfl⟩
  have r : RecordedDrive w X := N2_3.isMeasurableKilledDriving_of (N2_3.measurable_toDrive.comp hX)
  have hreg : Regular X P := ae_of_all _ fun ω => ⟨(hWc ω).continuousOn,(hg ω).2.2.1,(hg ω).1⟩
  obtain ⟨T,hT,hTae⟩ := ambient_reference_closed_stop hq hw hE r hX hreg hEc hex
  rw [hF] at hT
  let σ (ω : Ω) := if (T ω:ℝ≥0∞)≤(X ω).life then T ω else 0
  have hTm : Measurable T := ENNReal.measurable_toNNReal.comp hT.measurable'
  have hσm : Measurable σ := Measurable.ite (measurableSet_le (measurable_coe_nnreal_ennreal.comp hTm)
    (PathMeasurable.measurable_life.comp hX)) hTm measurable_const
  have heq : σ=ᵐ[P]T := hTae.mono fun ω h => if_pos h.2.1
  have hσ : IsStoppingTime F (stopE σ) := by
    intro t
    rw [← hF]
    have hm : MeasurableSet {ω | stopE σ ω≤(t:ℝ≥0∞)} :=
      measurableSet_le (measurable_coe_nnreal_ennreal.comp hσm) measurable_const
    exact N4_1Hit.measurableSet_aug_of_ae hm (hT t)
      (heq.mono fun ω h => by simp only [mem_setOf_eq,stopE,h])
  have hle (ω : Ω) : (σ ω:ℝ≥0∞)≤(X ω).life := by
    unfold σ
    split <;> simp_all
  have hσae : ∀ᵐ ω ∂P, 0<σ ω ∧ (σ ω:ℝ≥0∞)≤(X ω).life ∧
      (∀ t<σ ω, pt ((X ω).η t)∉E) ∧ ((σ ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (σ ω))∈E) := by
    filter_upwards [hTae,heq] with ω h he
    rwa [he]
  have hW := ambient_frozen_adapted hF hE.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hX)
    (ae_of_all _ fun ω => ⟨(hg ω).2.2.2,hWc ω,fun t ht => ((hg ω).2.1.2.2.2 t ht).1⟩)
  let Z := referenceRecord N f ∘ Stage.path ∘ X
  have hp : Measurable (Stage.path ∘ X) := by
    convert PathMeasurable.measurable_path'.comp hX using 1
    funext ω
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hg ω).1)
  have hZ := (measurable_referenceRecord hN hfc hfi).comp hp
  have hread' : ∀ᵐ ω ∂P, R₀ (Z ω)=((σ ω:ℝ≥0∞),fun t => (X ω).W (min t (σ ω))) := by
    filter_upwards [hσae] with ω h
    exact hread (X ω) (σ ω) (hg ω).1 (hWc ω) (hg ω).2.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2
      (reference_cut_trace hN hA hx hL hLi hRi hRx hK hφ (hg ω).1 (hg ω).2.2.2 (hWc ω))
  have hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ Continuous (B · ω) ∧
      (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      0<σ ω ∧ (σ ω:ℝ≥0∞)≤(X ω).life := by
    filter_upwards [hE.2.2.2.2,hσae] with ω hh h
    exact ⟨hh,hWc ω,hBc ω,fun i => (hg ω).2.1.2.1 .left i,fun i => (hg ω).2.1.2.1 .right i,h.1,h.2.1⟩
  obtain ⟨J,j,hj,_,_,_,hlim⟩ := ambient_reference_full_integral hq hE.1 hBc hW hWc
    (fun ω => (hg ω).2.2.1) (fun ω => (hg ω).1.1) hσ hle hR hRc hZ hread' hpath ξ
  have he : P.map Z=(chordal q w).map (referenceRecord N f) := by
    have hm : Measurable (referenceRecord N f) := measurable_referenceRecord hN hfc hfi
    rw [show Z=referenceRecord N f ∘ (Stage.path ∘ X) from rfl,←Measure.map_map hm hp,hlaw.2]
  exact ⟨j,hj,he ▸ hlim⟩

end IGBlueprint.Lib.N4_1
