import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N4_1Transfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The first edge hit exists within the actual generated prefix if
its endpoint has escaped the compact inner image. -/
theorem opening_first_hit_prefix (o : Opening) (N : Nest) (hN : N.valid)
    (hz : 0<o.z.im) (hTarget : o.z∉closure (points N.outer.inside))
    (r : Radial) (S : ℝ≥0) (hrc : ContinuousOn r.tip (Icc 0 S))
    (hrD : ∀ t≤S,r.tip t∈closure D)
    (hr0 : r.tip 0=o.f 0) (hEscape : r.tip S∉o.f '' closure (points N.inner.inside)) :
    ∃ T : ℝ≥0, 0<T ∧ T<S ∧ pt (o.inv (r.tip T))∈N.inner.edge.trace ∧
    (∀ u<T,pt (o.inv (r.tip u))∉N.inner.edge.trace) ∧
    ∀ u≤T, o.inv (r.tip u)∈closure (points N.inner.inside) ∧
      o.f (o.inv (r.tip u))=r.tip u := by
  let K := closure (points N.inner.inside)
  let E := pt ⁻¹' N.inner.edge.trace
  let F := o.f '' K
  let B := o.f '' E
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.1
  have hEK : E⊆K := by
    intro u hu
    have h : pt u∈frontier (onSphere N.inner.inside) := by
      rw [N4_1.frontier_of_valid hN.1]
      exact Or.inl hu
    have hc := frontier_subset_closure h
    rw [onSphere,N30_1Chart.closure_pt_image hK] at hc
    obtain ⟨w,hw,he⟩ := hc
    exact OnePoint.coe_injective he ▸ hw
  have hEc : IsClosed E := (N4_1.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  obtain ⟨hf,hmap,hleft,hright⟩ := opening_closed_specs o hz
  have hKH : K⊆Hbar := cap_closure_Hbar hN.1
  have hF : IsClosed F := (hK.image_of_continuousOn (hf.mono hKH)).isClosed
  have hB : IsClosed B := ((hK.of_isClosed_subset hEc hEK).image_of_continuousOn
    (hf.mono (hEK.trans hKH))).isClosed
  have hFB : B⊆F := image_mono hEK
  have h0K : (0:ℂ)∈K := by
    simpa using N4_1.cap_real_mem_closure hN.1
      (show (0:ℝ)∈N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩)
  have h0F : r.tip 0∈F := hr0.symm ▸ mem_image_of_mem o.f h0K
  have h0B : r.tip 0∉B := by
    intro h
    obtain ⟨u,hu,he⟩ := h
    have hu0 : u=0 := by
      rw [hr0] at he
      rw [← (hleft u (hKH (hEK hu))).2,he,(hleft 0 (hKH h0K)).2]
    exact N4_1.cap_root_off_edge hN (hu0 ▸ hu)
  let a (t : ℝ≥0) := r.tip (min t S)
  have hac : Continuous a := continuousOn_univ.1 (hrc.comp
    (continuous_id.min continuous_const).continuousOn
    (fun t _=>⟨zero_le,min_le_right _ _⟩))
  have haD (t : ℝ≥0) : a t∈closure D := hrD _ (min_le_right _ _)
  have ha0 : a 0=r.tip 0 := by simp [a]
  have haS : a S∉F := by
    rw [show a S=r.tip S by simp [a]]
    exact hEscape
  let T := sInf {t | a t∈B}
  obtain ⟨hT0,hTS,hTH,hTprev,hTK⟩ := first_hit_within hF hB hFB
    (fun v hv he=>opening_cap_local hN.1 o hz hv he) hac haD
    (ha0.symm ▸ h0F) (ha0.symm ▸ h0B) haS
  have hEq (t : ℝ≥0) (ht : t≤T) : a t=r.tip t := by
    rw [show a t=r.tip (min t S) from rfl,min_eq_left (ht.trans hTS.le)]
  have hHit (t : ℝ≥0) (htS : t≤S) : r.tip t∈B ↔ pt (o.inv (r.tip t))∈N.inner.edge.trace := by
    constructor
    · rintro ⟨u,hu,he⟩
      rw [←he,(hleft u (hKH (hEK hu))).2]
      exact hu
    · intro ht
      have hne : r.tip t≠o.poleImage := by
        intro h
        have hzero : o.inv o.poleImage=0 := by simp [Opening.inv]
        rw [h,hzero] at ht
        exact N4_1.cap_root_off_edge hN ht
      exact ⟨o.inv (r.tip t),ht,(hright _ (hrD t htS) hne).2.2⟩
  refine ⟨T,hT0,hTS,(hHit T hTS.le).1 ((hEq T le_rfl) ▸ hTH),
    fun u hu h=>hTprev u hu ((hEq u hu.le).symm ▸ (hHit u (hu.trans hTS).le).2 h),?_⟩
  intro u hu
  obtain ⟨v,hv,he⟩ := hTK u hu
  rw [hEq u hu] at he
  rw [←he,(hleft v (hKH hv)).2]
  exact ⟨hv,rfl⟩

end IGBlueprint.Lib.N25_6
