import IGBlueprint.Lib.N4_1StoppedRecordRead
import IGBlueprint.Lib.N4_1StoppedThrough
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1ClosedCurveMap

/-! The full normalized stopped driver is read from its directed curve,
including edge hits and finite terminal lifetimes. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1Cut

theorem ambient_reference_record_stop_read {R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (hR : ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 →
      (T:ℝ≥0∞)≤a.life →
      R (stopSt (stopF a.η T) T).path=((T:ℝ≥0∞),fun t => a.W (min T t)))
    {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) {E : Set Sph}
    (hbefore : ∀ t<T, pt (a.η t)∉E)
    (hterminal : (T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈E) :
    R (a.path.through E)=((T:ℝ≥0∞),fun t => a.W (min t T)) := by
  have he : a.path.through E=(stopSt (stopF a.η T) T).path := by
    rcases hterminal with ht|ht
    · have hfin : a.life≠⊤ := ht.symm ▸ ENNReal.coe_ne_top
      have h := path_stopSt_life ha hfin
      rw [←ht,ENNReal.toNNReal_coe] at h
      rw [←h]
      exact stopped_through_eq (N4_3Start.eta_continuous ha) hT hbefore
    · rw [←through_stopSt ha ht hbefore le_rfl]
      exact stopped_through_eq (N4_3Start.eta_continuous ha) hT hbefore
  rw [he,hR a T ha hW hW0 hTl]
  simp only [min_comm]

theorem ambient_reference_physical_map_read {N : Nest} {F : Sph → Sph}
    (hc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hi : InjOn F (closure (onSphere N.inner.inside)))
    {a : Curve} (ha : (a.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside)) :
    (referenceRecord N F a).map F=a.through (F '' N.inner.edge.trace) := by
  classical
  let K := closure (onSphere N.inner.inside)
  let b := a.through (F '' N.inner.edge.trace)
  let g := Function.invFunOn F K
  have hK : IsCompact K := isClosed_closure.isCompact
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn hc
  have hg := LiftedFuture.continuousOn_invFunOn hK hc hi
  have hgK : MapsTo g (F '' K) K := by
    rintro _ ⟨z,hz,rfl⟩
    change Function.invFunOn F K (F z)∈K
    rw [show Function.invFunOn F K (F z)=z from hi.leftInvOn_invFunOn hz]
    exact hz
  rw [referenceRecord,compactCurveRead,if_pos ha]
  change (b.map g).map F=b
  rw [N17_2Chart.map_map hFK hK ha hg hgK hc]
  have he : EqOn (F ∘ g) id (F '' K) := by
    rintro _ ⟨z,hz,rfl⟩
    exact congrArg F (hi.leftInvOn_invFunOn hz)
  rw [N17_2Chart.map_congr ha he,N1_1.map_id]

theorem exists_ambient_reference_physical_read {N : Nest} {F : Sph → Sph}
    (hc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hi : InjOn F (closure (onSphere N.inner.inside))) :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧ (∀ d, Continuous (R d).2) ∧
      ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<T →
        (T:ℝ≥0∞)≤a.life → (∀ t<T, pt (a.η t)∉F '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈F '' N.inner.edge.trace) →
        (a.path.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside) →
        R (referenceRecord N F a.path)=((T:ℝ≥0∞),fun t => a.W (min t T)) := by
  classical
  let K := closure (onSphere N.inner.inside)
  obtain ⟨R,hRm,hRc,hR⟩ := exists_stopped_record_read
  refine ⟨R ∘ compactCurveRead K F,hRm.comp (measurable_compactCurveRead isClosed_closure.isCompact hc),
    fun d => hRc _,?_⟩
  intro a T ha hW hW0 hT hTl hbefore hterm hsupp
  have hK : IsCompact K := isClosed_closure.isCompact
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn hc
  have hInv := LiftedFuture.continuousOn_invFunOn hK hc hi
  have hmaps : MapsTo (Function.invFunOn F K) (F '' K) K := by
    rintro _ ⟨z,hz,rfl⟩
    change Function.invFunOn F K (F z)∈K
    rw [show Function.invFunOn F K (F z)=z from hi.leftInvOn_invFunOn hz]
    exact hz
  have htrace : (referenceRecord N F a.path).trace⊆K := by
    rw [referenceRecord,compactCurveRead,if_pos hsupp]
    exact N17_2Comp.trace_map_subset hFK hsupp hInv hmaps hK.isClosed
  change R (compactCurveRead K F (referenceRecord N F a.path))=_
  rw [compactCurveRead,if_pos htrace,ambient_reference_physical_map_read hc hi hsupp]
  exact ambient_reference_record_stop_read hR ha hW hW0 hT hTl hbefore hterm

end IGBlueprint.Lib.N4_1
