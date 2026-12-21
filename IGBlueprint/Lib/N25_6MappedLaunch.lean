import InteractingSLE.Spec.Sec7.Lemma71EJordan
import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N25_6RealCollarLift
import IGBlueprint.Lib.N25_6MappedShearedNest
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N5_4LaunchValid

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- In a transported compact cap, the analytic change back to the
finite comparison coordinate is an actual valid launch. The inverse
on the compact closure preserves its endpoints and increasing wall. -/
theorem mapped_cap_launch {N D : Nest} (hN : N.valid) (hD : D.valid)
    {w : Word} (hw : w.ready) {q f : ℂ→ℂ}
    (hqc : ContinuousOn q (closure (points N.outer.inside)))
    (hqI : InjOn q (closure (points N.outer.inside)))
    (hfc : ContinuousOn f (closure (points N.outer.inside)))
    (hfI : InjOn f (closure (points N.outer.inside)))
    (hq0 : q 0=0) (hf0 : f 0=0)
    (hqm : MapsTo q (points N.outer.inside) H)
    (hfm : MapsTo f (points N.outer.inside) H)
    (hqd : DifferentiableOn ℂ q (points N.outer.inside))
    (hfd : DifferentiableOn ℂ f (points N.outer.inside))
    (hImage : q '' points N.outer.inside=points D.outer.inside)
    (hCl : q '' closure (points N.outer.inside)=closure (points D.outer.inside))
    (hFlat : (fun t:ℝ=>(q t).re) '' N.outer.flat=D.outer.flat)
    (hqr : ∀ t∈N.outer.flat,(q t).im=0)
    (hfr : ∀ t∈N.outer.flat,(f t).im=0)
    (hqM : StrictMonoOn (fun t:ℝ=>(q t).re) N.outer.flat)
    (hfM : StrictMonoOn (fun t:ℝ=>(f t).re) N.outer.flat)
    {a b : ℂ→ℝ} (ha : Lift (points N.outer.inside) q a)
    (hb : Lift (points N.outer.inside) f b)
    (haB : ∀ t∈N.outer.flat,Tendsto a (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0))
    (hbB : ∀ t∈N.outer.flat,Tendsto b (𝓝[points N.outer.inside] (t:ℂ)) (𝓝 0)) :
    let K := closure (points N.outer.inside)
    let I := Function.invFunOn q K
    let B : Launch := ⟨w,atInfinity (f∘I),fun z=>b (I z)-a (I z)⟩
    B.valid D ∧
    (∀ t∈D.outer.flat, Tendsto B.arg (𝓝[points D.outer.inside] (t:ℂ)) (𝓝 0))∧
    (∀ z∈points D.outer.inside,localCoord B.embed z=f (I z)) := by
  intro K I B
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.2.2.1
  have hDK : IsCompact (closure (points D.outer.inside)) := N4_1.isCompact_closure_cap hD.2.2.1
  have hI (z:ℂ) (hz:z∈closure (points D.outer.inside)) : I z∈K∧q (I z)=z := by
    rw [←hCl] at hz
    exact Function.invFunOn_pos hz
  have hIq (z:ℂ) (hz:z∈K) : I (q z)=z:=hqI.leftInvOn_invFunOn hz
  have hIc : ContinuousOn I (closure (points D.outer.inside)) := by
    intro z hz
    exact InteractingSLE.Sec7.Lemma71E.tendsto_inv_of_isCompact hK hqc hqI nhdsWithin_le_nhds (hI z hz).1 (hI z hz).2
      (eventually_nhdsWithin_of_forall fun y hy=>(hI y hy).1)
      (eventually_nhdsWithin_of_forall fun y hy=>(hI y hy).2)
  have hIi : InjOn I (closure (points D.outer.inside)) := by
    intro u hu v hv he
    rw [←(hI u hu).2,←(hI v hv).2,he]
  have hIin : MapsTo I (points D.outer.inside) (points N.outer.inside) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=hImage.symm ▸ hz
    rw [hIq v (subset_closure hv)]
    exact hv
  have hId : DifferentiableOn ℂ I (points D.outer.inside) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=hImage.symm ▸ hz
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv N.outer.inside.isOpen hqd
      (hqI.mono subset_closure) (fun u hu=>hIq u (subset_closure hu)) (mem_image_of_mem q hv)).differentiableAt.differentiableWithinAt
  have hIder (z:ℂ) (hz:z∈points D.outer.inside) :
      deriv I z=(deriv q (I z))⁻¹ := by
    obtain ⟨v,hv,rfl⟩:=hImage.symm ▸ hz
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv N.outer.inside.isOpen hqd
      (hqI.mono subset_closure) (fun u hu=>hIq u (subset_closure hu)) (mem_image_of_mem q hv)).deriv
  have hP : localCoord B.embed=f∘I := by funext z;rfl
  have hPc : ContinuousOn (f∘I) (closure (points D.outer.inside)) :=
    hfc.comp hIc (fun z hz=>(hI z hz).1)
  have hPi : InjOn (f∘I) (closure (points D.outer.inside)) :=
    fun u hu v hv he=>hIi hu hv (hfI (hI u hu).1 (hI v hv).1 he)
  have hDC := N30_1Chart.closure_pt_image hDK
  have h0N : (0:ℂ)∈K := by
    simpa using N4_1.cap_real_mem_closure hN.2.2.1 (show (0:ℝ)∈N.outer.flat from ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩)
  have hI0 : I 0=0:=by
    have h:=hIq 0 h0N
    rwa [hq0] at h
  have hFlatI (t:ℝ) (ht:t∈D.outer.flat) : ∃ u∈N.outer.flat,I t=(u:ℂ) := by
    obtain ⟨u,hu,he⟩:=hFlat.symm ▸ ht
    have hq : q u=(t:ℂ):=Complex.ext he (by simpa using hqr u hu)
    have huK : (u:ℂ)∈K := N4_1.cap_real_mem_closure hN.2.2.1 hu
    exact ⟨u,hu,hq ▸ hIq _ huK⟩
  have hLift : Lift (points D.outer.inside) (localCoord B.embed) B.arg := by
    refine ⟨(hb.1.comp hId.continuousOn hIin).sub (ha.1.comp hId.continuousOn hIin),?_⟩
    intro z hz
    rw [hP,(((hfd.differentiableAt (N.outer.inside.isOpen.mem_nhds (hIin hz))).hasDerivAt.comp z
      (hId.differentiableAt (D.outer.inside.isOpen.mem_nhds hz)).hasDerivAt).deriv),hIder z hz,←div_eq_mul_inv]
    exact N5_3LiftDivide.argOf_quotient (hb.2 _ (hIin hz)) (ha.2 _ (hIin hz))
  have hBinj : InjOn B.embed (closure (onSphere D.outer.inside)) := by
    unfold onSphere
    rw [hDC]
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg pt (hPi hu hv (OnePoint.coe_injective he))
  have hBvalid : B.valid D := by
    refine ⟨hw,?_,?_,hBinj,?_,?_,(by rw [hP];exact hfd.comp hId hIin),hLift,?_,?_⟩
    · change pt (f (I 0))=pt 0;rw [hI0,hf0]
    · unfold onSphere
      rw [hDC]
      have hVal : ContinuousOn value (pt '' closure (points D.outer.inside)) :=
        fun z hz=>(N4_5.continuousAt_value (by obtain ⟨a,ha,rfl⟩:=hz;exact pt_ne_pole a)).continuousWithinAt
      have hValM : MapsTo value (pt '' closure (points D.outer.inside)) (closure (points D.outer.inside)) :=
        by rintro _ ⟨z,hz,rfl⟩;exact hz
      exact (OnePoint.continuous_coe.continuousOn.comp (hPc.comp hVal hValM) (mapsTo_univ _ _)).congr
        (by rintro _ ⟨z,hz,rfl⟩;rfl)
    · rintro _ ⟨z,hz,rfl⟩
      exact N1_1.pt_mem_half_iff.2 (hfm (hIin hz))
    · unfold onSphere
      rw [hDC]
      rintro ⟨_,⟨z,hz,rfl⟩,he⟩
      exact pt_ne_pole _ he
    · intro u hu v hv huv
      obtain ⟨a,ha,hIa⟩:=hFlatI u hu
      obtain ⟨b,hb,hIb⟩:=hFlatI v hv
      have hqa : q a=(u:ℂ):=by rw [←hIa,(hI _ (N4_1.cap_real_mem_closure hD.2.2.1 hu)).2]
      have hqb : q b=(v:ℂ):=by rw [←hIb,(hI _ (N4_1.cap_real_mem_closure hD.2.2.1 hv)).2]
      have hab : a<b:=by
        by_contra! hn
        have hh:=hqM.monotoneOn hb ha hn
        rw [hqa,hqb] at hh
        exact (not_le_of_gt huv) (by simpa using hh)
      change (f (I u)).re<(f (I v)).re
      rw [hIa,hIb]
      exact hfM ha hb hab
    · intro t ht
      obtain ⟨u,hu,he⟩:=hFlatI t ht
      change pt (f (I t))=pt ((f (I t)).re:ℂ)
      rw [he]
      exact congrArg pt (Complex.ext rfl (by simpa using hfr u hu))
  refine ⟨hBvalid,?_,fun z hz=>congrFun hP z⟩
  intro t ht
  obtain ⟨u,hu,he⟩:=hFlatI t ht
  have htK : (t:ℂ)∈closure (points D.outer.inside) := N4_1.cap_real_mem_closure hD.2.2.1 ht
  have hlim : Tendsto I (𝓝[points D.outer.inside] (t:ℂ)) (𝓝[points N.outer.inside] (u:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · rw [←he];exact (hIc _ htK).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    · exact eventually_nhdsWithin_of_forall fun z hz=>hIin hz
  simpa [B,Function.comp_def] using ((hbB u hu).comp hlim).sub ((haB u hu).comp hlim)

end IGBlueprint.Lib.N25_6
