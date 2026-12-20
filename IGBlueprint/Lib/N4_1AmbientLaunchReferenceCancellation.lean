import IGBlueprint.Lib.N4_1AmbientReferenceScaledSuccess
import IGBlueprint.Lib.N4_1AmbientReferenceDilationRecord
import IGBlueprint.Lib.N4_1AmbientFrozenAdapted
import IGBlueprint.Lib.N4_1ReferenceSupport

/-! On each successful bounded comparison, the reference integral is
the same Borel scalar of the actual physical stopped record, expressed
in the common reference normalization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N2_2Ito N2_2Adapt N2_2Integrand N61_1
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {q : ℝ} {w : Word} {Y : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {S : Ω → ℝ≥0}
    {Z : Ω → Curve} {E : Set Ω}

set_option maxHeartbeats 1000000 in
theorem ambient_launch_reference_cancellation {N : Nest} (hN : N.valid) {F₀ G : Sph → Sph}
    (hFc : ContinuousOn F₀ (closure (onSphere N.inner.inside)))
    (hFi : InjOn F₀ (closure (onSphere N.inner.inside)))
    (hGc : ContinuousOn G (closure (onSphere N.inner.inside)))
    (hGi : InjOn G (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0) (hq : 0<q)
    (hFG : EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)))
    (hF : usualAugmentation F Q=F) (hYm : Measurable Y)
    (hYlaw : HasLawOn Q (Stage.path ∘ Y) (chordal q w))
    (hYE : Evolves q w Q F (Stage.toDrive ∘ Y) B) (hBc : ∀ ω, Continuous (B · ω))
    (hYg : ∀ ω, (Y ω).generated ∧ (Y ω).toDrive.frozen w ∧ (Y ω).W 0=0 ∧ 0<(Y ω).life)
    (hS : IsStoppingTime F (stopE S)) {T : ℝ≥0}
    (hSle : ∀ ω, 0<S ω ∧ (S ω:ℝ≥0∞)≤(Y ω).life ∧ S ω≤T)
    {L : ℝ} (hL : 0≤L) (hBK : ∀ ω t, |B (min t (S ω)) ω|≤L)
    (hEm : MeasurableSet E)
    (hsuccess : ∀ᵐ ω ∂Q, ω∈E → referenceRecord N G (Y ω).path=Z ω ∧
      (∀ t<S ω, pt ((Y ω).η t)∉G '' N.inner.edge.trace) ∧
      ((S ω:ℝ≥0∞)=(Y ω).life ∨ pt ((Y ω).η (S ω))∈G '' N.inner.edge.trace) ∧
      ((Y ω).path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside))
    {R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2)
    (hRread : ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<T →
        (T:ℝ≥0∞)≤a.life → (∀ t<T, pt (a.η t)∉F₀ '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈F₀ '' N.inner.edge.trace) →
        (a.path.through (F₀ '' N.inner.edge.trace)).trace⊆F₀ '' closure (onSphere N.inner.inside) →
        R (referenceRecord N F₀ a.path)=((T:ℝ≥0∞),fun t => a.W (min t T)))
    (ξ ξ' : HTest) (hpush : ∀ f, against f ξ'=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ)
    {Jref : Ω → ℝ} {j : Curve → ℝ} (hj : Measurable j)
    (hlim : TendstoInMeasure Q (predSum (stoppedProcess B (stopE S)) (ambientTestedPoisson (drvW Y) S ξ)) atTop Jref)
    (hν : TendstoInMeasure ((chordal q w).map (referenceRecord N G))
      (ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ w) R ξ') atTop j) :
    ∀ᵐ ω ∂Q, ω∈E → Jref ω=j (Z ω) := by
  let Z' := referenceRecord N G ∘ Stage.path ∘ Y
  have hp : Measurable (Stage.path ∘ Y) := by
    convert PathMeasurable.measurable_path'.comp hYm using 1
    funext ω
    exact PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hYg ω).1)
  have hGm := measurable_referenceRecord hN hGc hGi
  have hZ'm : Measurable Z' := hGm.comp hp
  have hZlaw : Q.map Z'=(chordal q w).map (referenceRecord N G) := by
    rw [show Z'=referenceRecord N G ∘ (Stage.path ∘ Y) from rfl,←Measure.map_map hGm hp,hYlaw.2]
  have hAC : (Q.restrict E).map Z'≪(chordal q w).map (referenceRecord N G) := by
    rw [←hZlaw]
    exact (Measure.map_mono Measure.restrict_le_self hZ'm).absolutelyContinuous
  have hread : ∀ᵐ ω ∂Q.restrict E, R (Z' ω)=(((S ω/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c (Y ω)).W (min t (S ω/c))) := by
    filter_upwards [ae_restrict_mem hEm,ae_mono Measure.restrict_le_self hsuccess] with ω hω h
    obtain ⟨_,hbefore,hterm,hsupport⟩ := h hω
    exact ambient_reference_dilation_record hN hFc hFi hGc hGi hc hFG hRread (hYg ω).1
      (hYg ω).2.1.1 (hYg ω).2.2.1 (hSle ω).1 (hSle ω).2.1 hbefore hterm hsupport
  have hW := ambient_frozen_adapted hF hYE.2.2.1 (fun t => (N4_1Stage.measurable_W_at t).comp hYm)
    (ae_of_all _ fun ω => ⟨(hYg ω).2.2.2,(hYg ω).2.1.1,fun t ht => ((hYg ω).2.1.2.2.2 t ht).1⟩)
  haveI : IsFiniteMeasure ((chordal q w).map (referenceRecord N G)) := by
    rw [←hZlaw]
    infer_instance
  have hSuc := ambient_reference_scaled_success hc hq hYE hBc hW (fun ω => ⟨(hYg ω).1,(hYg ω).2.1,(hYg ω).2.2.1⟩)
    hS (fun ω => (hSle ω).2.1) (fun ω => (hSle ω).1) (fun ω => (hSle ω).2.2)
    hL hBK hR hRc hZ'm hEm hAC hread ξ ξ' hpush hj hlim hν
  filter_upwards [hSuc,hsuccess] with ω h1 h2 hω
  exact (h1 hω).trans (congrArg j (h2 hω).1)

end IGBlueprint.Lib.N4_1
