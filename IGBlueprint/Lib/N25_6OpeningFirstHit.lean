import IGBlueprint.Lib.N25_6OpeningTube
import IGBlueprint.Lib.N25_6FirstHit
import IGBlueprint.Lib.N4_1ReferenceObservation
import IGBlueprint.Lib.N4_1Transfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The closed inner cap has a compact image disjoint from the disk target. -/
theorem opening_inner_image_avoids_target (o : Opening) (N : Nest) (hN : N.valid)
    (hz : 0<o.z.im) (hTarget : o.z∉closure (points N.outer.inside)) :
    IsCompact (o.f '' closure (points N.inner.inside)) ∧ (0:ℂ)∉o.f '' closure (points N.inner.inside) := by
  let K := closure (points N.inner.inside)
  let F := o.f '' K
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.1
  have hKH : K⊆Hbar := cap_closure_Hbar hN.1
  have hf := (opening_closed_specs o hz).1
  refine ⟨hK.image_of_continuousOn (hf.mono hKH),?_⟩
  have hTargetK : o.z∉K := fun h=>hTarget (closure_mono (N4_1.inner_subset_outer hN) h)
  have hz0 : o.z≠0 := fun he=>by simpa [he] using hz
  have hP : o.poleImage≠0 := div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have h0notF : (0:ℂ)∉F := by
    rintro ⟨u,hu,he⟩
    have hden : u-star o.z≠0 := by
      intro h
      have h' := congrArg Complex.im h
      simp at h'
      have h'' : 0≤u.im := hKH hu
      linarith
    change o.poleImage*(u-o.z)/(u-star o.z)=0 at he
    have hprod : o.poleImage*(u-o.z)=0 := by
      simpa using (div_eq_iff hden).1 he
    exact hTargetK ((sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left hP)) ▸ hu)
  exact h0notF

/-- Every continuous radial path that escapes the compact inner image
hits its edge first, with its complete earlier prefix in the cap. -/
theorem opening_first_hit_of_escape (o : Opening) (N : Nest) (hN : N.valid)
    (hz : 0<o.z.im) (hTarget : o.z∉closure (points N.outer.inside))
    (r : Radial) (hrc : Continuous r.tip) (hrD : ∀ t,r.tip t∈closure D)
    (hr0 : r.tip 0=o.f 0) (hEscape : ∃ t,r.tip t∉o.f '' closure (points N.inner.inside)) :
    let T := o.exitClock N r
    0<T ∧ pt (o.inv (r.tip T))∈N.inner.edge.trace ∧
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
  obtain ⟨S,hS⟩ := hEscape
  obtain ⟨hT0,-,hTH,hTprev,hTK⟩ := first_hit_within hF hB hFB
    (fun v hv he=>opening_cap_local hN.1 o hz hv he) hrc hrD h0F h0B hS
  have hHit (t : ℝ≥0) : r.tip t∈B ↔ pt (o.inv (r.tip t))∈N.inner.edge.trace := by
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
      exact ⟨o.inv (r.tip t),ht,(hright _ (hrD t) hne).2.2⟩
  have hset : {t|r.tip t∈B}={t|pt (o.inv (r.tip t))∈N.inner.edge.trace} :=
    Set.ext hHit
  rw [show o.exitClock N r=sInf {t|r.tip t∈B} by rw [hset];rfl]
  refine ⟨hT0,(hHit _).1 hTH,fun u hu h=>hTprev u hu ((hHit u).2 h),?_⟩
  intro u hu
  obtain ⟨v,hv,he⟩ := hTK u hu
  rw [←he,(hleft v (hKH hv)).2]
  exact ⟨hv,rfl⟩


/-- The actual radial future moving to zero escapes the compact image,
so it has the same literal first-hit and complete earlier cap prefix. -/
theorem opening_first_hit (o : Opening) (N : Nest) (hN : N.valid)
    (hz : 0<o.z.im) (hTarget : o.z∉closure (points N.outer.inside))
    (r : Radial) (hrc : Continuous r.tip) (hrD : ∀ t,r.tip t∈closure D)
    (hr0 : r.tip 0=o.f 0) (hrEnd : Tendsto r.tip atTop (𝓝 0)) :
    let T := o.exitClock N r
    0<T ∧ pt (o.inv (r.tip T))∈N.inner.edge.trace ∧
    (∀ u<T,pt (o.inv (r.tip u))∉N.inner.edge.trace) ∧
    ∀ u≤T, o.inv (r.tip u)∈closure (points N.inner.inside) ∧
      o.f (o.inv (r.tip u))=r.tip u := by
  obtain ⟨hK,h0⟩ := opening_inner_image_avoids_target o N hN hz hTarget
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hrEnd.eventually (hK.isClosed.isOpen_compl.mem_nhds h0))
  exact opening_first_hit_of_escape o N hN hz hTarget r hrc hrD hr0 ⟨S,hS S le_rfl⟩

end IGBlueprint.Lib.N25_6
