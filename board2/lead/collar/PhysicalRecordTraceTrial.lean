import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_1ClosedHull

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

/-- The physical stopped segment stays in the inner closed cap. -/
theorem physical_segment_trace_inner {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    (A.segment N c).trace⊆closure (onSphere N.inner.inside) := by
  let K := closure (onSphere N.outer.inside)
  let J := A.embed '' closure (onSphere N.inner.inside)
  let V := InverseOn A.embed K
  let d := c.through (A.embed '' N.inner.edge.trace)
  have hd : d.trace⊆J := segment_trace_subset hN hA h0 hc
  have hV : MapsTo V J (closure (onSphere N.inner.inside)) := by
    rintro _ ⟨p,hp,rfl⟩
    have h := Classical.epsilon_spec (show ∃ x∈K, A.embed x=A.embed p from ⟨p,closure_inner_subset hN hp,rfl⟩)
    have he : V (A.embed p)=p := hA.2.2.2.1 h.1 (closure_inner_subset hN hp) h.2
    rw [he]; exact hp
  exact N17_2Comp.trace_map_subset (isCompact_F hN hA) hd (continuousOn_inverseOn hN hA) hV isClosed_closure

theorem trace_map_compact {K : Set Sph} (hK : IsCompact K) {f : Sph → Sph} {c : Curve}
    (hc : c.trace⊆K) (hf : ContinuousOn f K) : (c.map f).trace=f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf,N4_7Dim.trace_ofRaw,N4_7Dim.trace_eq_range]
  ext z
  constructor
  · rintro ⟨u,rfl⟩; exact ⟨c.rep u,⟨u,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨u,rfl⟩

theorem finite_stage_trace {a : Stage} (ha : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T) :
    a.path.trace=pt '' (a.η '' Icc 0 T) := by
  rw [finite_stage_path_raw ha hT hl,N4_7Dim.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨((T:ℝ)*u).toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg u.2.2)⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    let u : unitInterval := ⟨(t:ℝ)/T,div_nonneg t.coe_nonneg T.coe_nonneg,
      (div_le_one (NNReal.coe_pos.2 hT)).2 (NNReal.coe_le_coe.2 ht.2)⟩
    refine ⟨u,?_⟩
    change pt (a.η ((T:ℝ)*((t:ℝ)/T)).toNNReal)=pt (a.η t)
    rw [mul_comm,div_mul_cancel₀ _ (NNReal.coe_pos.2 hT).ne',Real.toNNReal_coe]

/-- The trace of a common physical record is its compact set of complex
points, and either finite generated original stage has its exact image. -/
theorem physical_record_trace {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) {d : Curve}
    (hd : d.trace⊆closure (onSphere N.inner.inside)) :
    let Γ := value '' d.trace
    IsCompact Γ ∧ Γ⊆closure (points N.inner.inside) ∧
      ∀ {a : Stage} (ha : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T),
        a.path=launchRecordMap N A d → a.η '' Icc 0 T=localCoord A.embed '' Γ := by
  intro Γ
  have hnp (p : Sph) (hp : p∈d.trace) : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hd hp)
  have hvc : ContinuousOn value d.trace := by
    intro p hp
    rcases p with _ | z
    · exact (hnp pole hp rfl).elim
    · exact (N1_1.continuousAt_value z).continuousWithinAt
  have hpc (p : Sph) (hp : p∈d.trace) : pt (value p)=p := by
    rcases p with _ | z
    · exact (hnp pole hp rfl).elim
    · rfl
  have hΓ : Γ⊆closure (points N.inner.inside) := by
    rintro _ ⟨p,hp,rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    change pt (value p)∈closure (onSphere N.inner.inside)
    rw [hpc p hp]; exact hd hp
  refine ⟨(isCompact_trace d).image_of_continuousOn hvc,hΓ,?_⟩
  intro a ha T hT hl hpath
  have hdOut := hd.trans (closure_inner_subset hN)
  have he : a.path=d.map A.embed := by
    classical
    rw [hpath,launchRecordMap,if_pos hdOut]
  have htrace := trace_map_compact isClosed_closure.isCompact hdOut hA.2.2.1
  rw [←he,finite_stage_trace ha hT hl] at htrace
  have hmap : A.embed '' d.trace=pt '' (localCoord A.embed '' Γ) := by
    rw [image_image,image_image]
    apply EqOn.image_eq
    intro p hp
    change A.embed p=pt (localCoord A.embed (value p))
    rw [launch_outer_pt_closure hA (closure_mono (inner_subset_outer hN) (hΓ ⟨p,hp,rfl⟩)),hpc p hp]
  rw [hmap] at htrace
  exact OnePoint.coe_injective.image_injective htrace

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.physical_segment_trace_inner
#print axioms IGBlueprint.Lib.N4_1.trace_map_compact
#print axioms IGBlueprint.Lib.N4_1.finite_stage_trace
#print axioms IGBlueprint.Lib.N4_1.physical_record_trace
