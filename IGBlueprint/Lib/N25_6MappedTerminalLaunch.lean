import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N25_6MappedLaunch
import IGBlueprint.Lib.N25_6TerminalLaunchMatch
import IGBlueprint.Lib.N25_6UpperCollarExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N37_3Mu N6_3Nest QuantumZipper

/-- A sheared cap in the fixed auxiliary chart yields an actual usable
reciprocal opening nest and one matched finite-word launch. Every
inner, middle and outer image retains its exact geometric record. -/
theorem mapped_terminal_launch {m ε v ρ : ℝ} (hε : 0<ε) (hρ : 0<ρ) (hm : |m|<ε*ρ)
    {o : Opening} (ho : o.valid) (hUnforced : o.unforced)
    {w : Word} (hw : w.ready) {k : ℝ} {q f : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hqd : DifferentiableOn ℂ q U) (hfd : DifferentiableOn ℂ f U)
    (hK : closure (points (tCap m ε v (ρ+2)).inside)⊆U)
    (hqI : InjOn q (closure (points (tCap m ε v (ρ+2)).inside)))
    (hfI : InjOn f (closure (points (tCap m ε v (ρ+2)).inside)))
    (hqm : MapsTo q H H) (hfm : MapsTo f H H) (hq0 : q 0=0) (hf0 : f 0=0)
    (hqr : ∀ t∈(tCap m ε v (ρ+2)).flat,(q t).im=0)
    (hfr : ∀ t∈(tCap m ε v (ρ+2)).flat,(f t).im=0)
    (hqM : StrictMonoOn (fun t:ℝ=>(q t).re) (tCap m ε v (ρ+2)).flat)
    (hfM : StrictMonoOn (fun t:ℝ=>(f t).re) (tCap m ε v (ρ+2)).flat)
    (hqD : ∀ t∈(tCap m ε v (ρ+2)).flat,∃ a:ℝ,0<a∧deriv q t=(a:ℂ))
    (hAvoid : ∀ z∈closure (points (tCap m ε v (ρ+2)).inside),q z≠o.z)
    {a b : ℂ→ℝ} (ha : Lift H q a) (hb : Lift H f b)
    (haB : ∀ t∈(tCap m ε v (ρ+2)).flat,Tendsto a (𝓝[H] (t:ℂ)) (𝓝 0))
    (hbB : ∀ t∈(tCap m ε v (ρ+2)).flat,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0))
    {r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hSource : MapsTo (fun t:ℝ=>(q t).re) (tCap m ε v (ρ+2)).flat (Ioo (-r) r))
    (hTarget : MapsTo (fun t:ℝ=>(f t).re) (tCap m ε v (ρ+2)).flat (Ioo (-d) d))
    (h₁ : ∀ t∈Ioo (-r) r,t≠0→t∉o.word.marks∧o.word.heights k t=if t<0 then -lam k else lam k)
    (h₂ : ∀ t∈Ioo (-d) d,t≠0→t∉w.marks∧w.heights k t=if t<0 then -lam k else lam k) :
    let N := tNest m ε v ρ
    ∃ D : Nest,∃ B : Launch,o.usable D∧B.valid D∧o.model.matchesOn D k B∧
      (∀ i : Bool, onSphere (if i then D.inner.inside else D.middle.inside)=
        (atInfinity q) '' onSphere (if i then N.inner.inside else N.middle.inside))∧
      onSphere D.outer.inside=(atInfinity q) '' onSphere N.outer.inside∧
      D.inner.edge.trace=(atInfinity q) '' N.inner.edge.trace∧
      D.middle.edge.trace=(atInfinity q) '' N.middle.edge.trace∧
      D.outer.edge.trace=(atInfinity q) '' N.outer.edge.trace∧
      B.embed '' D.inner.edge.trace=(atInfinity f) '' N.inner.edge.trace∧
      (∀ z∈closure (points N.outer.inside),B.embed (pt (q z))=pt (f z))∧
      (∀ z∈points N.outer.inside,B.arg (q z)=b z-a z)∧
      q '' closure (points N.outer.inside)=closure (points D.outer.inside)∧
      q '' points N.outer.inside=points D.outer.inside∧
      q '' closure (points N.inner.inside)=closure (points D.inner.inside)∧
      B.embed '' closure (onSphere D.inner.inside)=(atInfinity f) '' closure (onSphere N.inner.inside)∧B.word=w := by
  intro N
  have hN:=tNest_valid (k:=v) hε hρ hm
  obtain ⟨D,hD,hImage,hOuter,hEdge₀,hEdge₁,hEdge₂,hCl,hFlat⟩:=
    image_sheared_nest hε hρ hm hU hqd hK hqI hqm hq0 hqr hqM hqD
  have hNcap := hN.2.2.1
  have hDcap := hD.2.2.1
  have hI : q '' points N.outer.inside=points D.outer.inside := by
    apply Set.image_injective.mpr OnePoint.coe_injective
    change pt '' (q '' points N.outer.inside)=onSphere D.outer.inside
    rw [hOuter]
    change pt '' (q '' points N.outer.inside)=(atInfinity q) '' (pt '' points N.outer.inside)
    rw [image_image,image_image]
    rfl
  rw [N5_2.closed_cap_image hNcap,N5_2.closed_cap_image hDcap] at hCl
  have hClosure : q '' closure (points N.outer.inside)=closure (points D.outer.inside) := by
    apply Set.image_injective.mpr OnePoint.coe_injective
    change pt '' (q '' closure (points N.outer.inside))=pt '' closure (points D.outer.inside)
    rw [hCl,image_image,image_image]
    rfl
  have hND : points N.outer.inside⊆H:=N4_1.inside_le_hWin hNcap
  let K:=closure (points N.outer.inside)
  let I:=Function.invFunOn q K
  let B : Launch:=⟨w,atInfinity (f∘I),fun z=>b (I z)-a (I z)⟩
  obtain ⟨hB,hBarg,_⟩:=mapped_cap_launch hN hD hw
    (hqd.continuousOn.mono hK) hqI (hfd.continuousOn.mono hK) hfI hq0 hf0
    (hqm.mono_left hND) (hfm.mono_left hND) (hqd.mono (subset_closure.trans hK))
    (hfd.mono (subset_closure.trans hK)) hI hClosure hFlat hqr hfr hqM hfM
    ⟨ha.1.mono hND,fun z hz=>ha.2 z (hND hz)⟩
    ⟨hb.1.mono hND,fun z hz=>hb.2 z (hND hz)⟩
    (fun t ht=>(haB t ht).mono_left (nhdsWithin_mono _ hND))
    (fun t ht=>(hbB t ht).mono_left (nhdsWithin_mono _ hND))
  have hUse : o.usable D := by
    refine ⟨ho,hD,?_⟩
    rw [←hClosure]
    rintro ⟨u,hu,he⟩
    exact hAvoid u hu he
  have hB0 : B.wall 0=0:=by
    change (value (B.embed (pt 0))).re=0
    rw [hB.2.1];rfl
  have hSrc : D.outer.flat⊆Ioo (-r) r := by rw [←hFlat];rintro _ ⟨t,ht,rfl⟩;exact hSource ht
  have hTgt : MapsTo B.wall D.outer.flat (Ioo (-d) d) := by
    intro t ht
    obtain ⟨u,hu,he⟩:=hFlat.symm ▸ ht
    have hq : q u=(t:ℂ):=Complex.ext he (by simpa using hqr u hu)
    have hIq : I (q u)=u:=hqI.leftInvOn_invFunOn (N4_1.cap_real_mem_closure hNcap hu)
    change (f (I t)).re∈Ioo (-d) d
    rw [←hq,hIq]
    exact hTarget hu
  have hMatch := terminal_launch_matches hD hB hB0 hr hd hSrc hTgt h₁ h₂
    (fun t ht=>hBarg t (Ioo_subset_Icc_self ht))
  have hPoint (z:ℂ) (hz:z∈K) : B.embed (pt (q z))=pt (f z) := by
    change pt (f (I (q z)))=pt (f z)
    have h : I (q z)=z := hqI.leftInvOn_invFunOn hz
    rw [h]
  have hArg (z:ℂ) (hz:z∈points N.outer.inside) : B.arg (q z)=b z-a z := by
    change b (I (q z))-a (I (q z))=_
    have h : I (q z)=z := hqI.leftInvOn_invFunOn (subset_closure hz)
    rw [h]
  have hInnerI : q '' points N.inner.inside=points D.inner.inside := by
    apply Set.image_injective.mpr OnePoint.coe_injective
    change pt '' (q '' points N.inner.inside)=onSphere D.inner.inside
    rw [show onSphere D.inner.inside=(atInfinity q) '' onSphere N.inner.inside from hImage true]
    change pt '' (q '' points N.inner.inside)=(atInfinity q) '' (pt '' points N.inner.inside)
    rw [image_image,image_image]
    rfl
  have hInnerC : q '' closure (points N.inner.inside)=closure (points D.inner.inside) := by
    rw [←hInnerI]
    have hqc := hqd.continuousOn.mono ((closure_mono (N4_1.inner_subset_outer hN)).trans hK)
    exact (hqc.image_closure).antisymm (closure_minimal (image_mono subset_closure)
      ((N4_1.isCompact_closure_cap hN.1).image_of_continuousOn hqc).isClosed)
  have hInnerMap : B.embed '' closure (onSphere D.inner.inside) =
      (atInfinity f) '' closure (onSphere N.inner.inside) := by
    rw [N5_2.closed_cap_image hD.1,N5_2.closed_cap_image hN.1,←hInnerC]
    rw [image_image,image_image,image_image]
    exact EqOn.image_eq (fun z hz=>hPoint z (closure_mono (N4_1.inner_subset_outer hN) hz))
  refine ⟨D,B,hUse,hB,hMatch,hImage,hOuter,hEdge₀,hEdge₁,hEdge₂,?_,hPoint,hArg,hClosure,hI,hInnerC,hInnerMap,rfl⟩
  rw [hEdge₀,image_image]
  have hEdgeK : N.inner.edge.trace⊆pt '' K := by
    rw [←N5_2.closed_cap_image hNcap]
    exact (show N.inner.edge.trace⊆closure (onSphere N.inner.inside) from
      fun z hz=>frontier_subset_closure (by rw [N4_1.frontier_of_valid hN.1];exact Or.inl hz)).trans
      (closure_mono (image_mono (N4_1.inner_subset_outer hN)))
  apply EqOn.image_eq
  intro z hz
  obtain ⟨u,hu,rfl⟩:=hEdgeK hz
  change pt (f (I (q u)))=pt (f u)
  have h : I (q u)=u := hqI.leftInvOn_invFunOn hu
  rw [h]

end IGBlueprint.Lib.N25_6
