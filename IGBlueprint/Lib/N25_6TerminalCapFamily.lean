import IGBlueprint.Lib.N25_6MappedCapField
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6OpeningNoForce
import IGBlueprint.Lib.N5_4ShearedPrefix
import IGBlueprint.Lib.N37_3MushParams

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N37_3Mu N5_4

/-- All rational caps in the fixed auxiliary chart become actual
usable tested proper openings. Their compact physical images select
deterministic later exit levels, and every local field is the exact
read of the single common finite-coordinate observation. -/
theorem terminal_mapped_cap_family {U A : Window} (hAU : A≤U)
    {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {C : Corridor} (hC : C.fits A) {e : PlaneRay} {s : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s) (hov : o.valid) (hu : o.unforced)
    (hEx : Exhausts U (exhauster U)) (n : ℕ)
    {G : SphereMap} {d r₁ r₂ : ℝ} (hd : 0<d) (hr₁ : 0<r₁) (hr₂ : 0<r₂)
    {q f g : ℂ→ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hQd : DifferentiableOn ℂ q O) (hFd : DifferentiableOn ℂ f O)
    (hDomain : H∪(Complex.ofReal '' Ioo (-d) d)⊆O)
    (hQi : InjOn q (H∪(Complex.ofReal '' Ioo (-d) d)))
    (hFi : InjOn f (H∪(Complex.ofReal '' Ioo (-d) d)))
    (hq0 : q 0=0) (hf0 : f 0=0) (hqm : MapsTo q H H)
    (hfm : MapsTo f H (points C.obs))
    (hQr : ∀ t∈Ioo (-d) d,(q t).im=0)
    (hFr : ∀ t∈Ioo (-d) d,(f t).im=0)
    (hQmono : StrictMonoOn (fun t:ℝ=>(q t).re) (Ioo (-d) d))
    (hFmono : StrictMonoOn (fun t:ℝ=>(f t).re) (Ioo (-d) d))
    (hQderiv : ∀ t∈Ioo (-d) d,∃ a:ℝ,0<a∧deriv q t=(a:ℂ))
    (hSource : MapsTo (fun t:ℝ=>(q t).re) (Ioo (-d) d) (Ioo (-r₁) r₁))
    (hTarget : MapsTo (fun t:ℝ=>(f t).re) (Ioo (-d) d) (Ioo (-r₂) r₂))
    (hSourceHeight : ∀ t∈Ioo (-r₁) r₁,t≠0→t∉o.word.marks∧
      o.word.heights k t=if t<0 then -lam k else lam k)
    (hTargetHeight : ∀ t∈Ioo (-r₂) r₂,t≠0→t∉w.marks∧
      w.heights k t=if t<0 then -lam k else lam k)
    (hAvoid : ∀ z∈H∪(Complex.ofReal '' Ioo (-d) d),q z≠o.z)
    (hGcoord : ∀ z∈H∪(Complex.ofReal '' Ioo (-d) d),G (pt z)=pt (f z))
    (hPhys : ∀ z∈H∪(Complex.ofReal '' Ioo (-d) d),
      localCoord (e.inv s) (o.f (q z))=C.f (f z))
    (hPcont : ContinuousOn (C.f∘f) (H∪(Complex.ofReal '' Ioo (-d) d)))
    (hPmap : MapsTo (C.f∘f) (H∪(Complex.ofReal '' Ioo (-d) d)) (points U))
    (hg : DifferentiableOn ℂ g H) (hgEq : EqOn (g∘f) (o.f∘q) H)
    {a b δ θ : ℂ→ℝ} (ha : Lift H q a) (hb : Lift H f b)
    (haB : ∀ t∈Ioo (-d) d,Tendsto a (𝓝[H] (t:ℂ)) (𝓝 0))
    (hbB : ∀ t∈Ioo (-d) d,Tendsto b (𝓝[H] (t:ℂ)) (𝓝 0))
    (hδ : ContinuousOn δ H) (hδarg : ∀ z∈H,ArgOf (δ z) (g z)) (hθ : Lift H g θ)
    (hδ0 : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 o.a.w))
    (hθ0 : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (o.a.w+π/2)))
    (hα : ∀ z∈H,C.a (f z)=exteriorPhase e s (C.f (f z))-2*δ (f z)+θ (f z)) :
    ∀ p : ℚ×ℚ×ℕ×ℕ,GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1→
      ∃ N : Nest,∃ B : Launch,∃ i : ℕ,
        o.usable N∧B.valid N∧o.model.matchesOn N k B∧B.word=w∧
        MapsTo (localCoord (e.inv s)∘o.f) (closure (points N.outer.inside))
          (points (exhauster U (n+i)))∧
        B.embed '' closure (onSphere N.inner.inside)=G '' closure (onSphere (pNest p).inner.inside)∧
        B.embed '' N.inner.edge.trace=G '' (pNest p).inner.edge.trace∧
        (∀ z∈closure (points N.inner.inside),localCoord (e.inv s) (o.f z)=
          C.f (value (B.embed (pt z))))∧
        ∀ {x : ExitPair U},x.1.absolute s=e→∀ {hRef : HField},
          coordField C.obs C.f C.a (chi k) (restrictField A x.2)=restrictField C.obs hRef→
          (o.fromExit N (Seed.flow k 0 0) s x).2=B.localField N k hRef := by
  intro p hp
  have hObsH : points C.obs⊆H := hC.2.2.2.2.2.2.1.trans hC.2.2.1
  let D:=pNest p
  let S:=H∪(Complex.ofReal '' Ioo (-d) d)
  obtain ⟨hD,hFlat⟩:=pNest_valid hp
  let K:=closure (points D.outer.inside)
  have hK : K⊆S := by
    intro z hz
    have hzc : pt z∈closure (onSphere D.outer.inside):=by
      rw [N5_2.closed_cap_image hD.2.2.1];exact ⟨z,hz,rfl⟩
    rcases closure_pt hD.2.2.1 hzc with hH|⟨hR,hFl⟩
    · exact Or.inl hH
    · exact Or.inr ⟨z.re,hFlat hFl,(Complex.ext rfl (by simpa using hR.symm))⟩
  have hRpos : (0:ℝ)<p.2.2.1:=Nat.cast_pos.2 hp.2.1
  have hε : 0<(p.2.1:ℝ)/p.2.2.1:=div_pos hp.1 hRpos
  have hm : |(p.1:ℝ)|<(p.2.1:ℝ)/p.2.2.1*p.2.2.1:=by
    rw [div_mul_cancel₀ _ hRpos.ne'];exact hp.2.2.1
  obtain ⟨N,B,hUse,hB,hMatch,hIm,hOuter,hEdge₀,hEdge₁,hEdge₂,hBE,hPoint,hArg,hClosure,hI,hInner,hInnerMap,hW⟩:=
    mapped_terminal_launch hε hRpos hm hov hu hw hO hQd hFd (hK.trans hDomain)
      (hQi.mono hK) (hFi.mono hK) hqm
      (hfm.mono_right hObsH) hq0 hf0
      (fun t ht=>hQr t (hFlat ht)) (fun t ht=>hFr t (hFlat ht))
      (hQmono.mono hFlat) (hFmono.mono hFlat)
      (fun t ht=>hQderiv t (hFlat ht)) (fun z hz=>hAvoid z (hK hz))
      ha hb (fun t ht=>haB t (hFlat ht)) (fun t ht=>hbB t (hFlat ht))
      hr₁ hr₂ (hSource.mono_left hFlat) (hTarget.mono_left hFlat) hSourceHeight hTargetHeight
  have hImageK : IsCompact ((C.f∘f) '' K) :=
    (N4_1.isCompact_closure_cap hD.2.2.1).image_of_continuousOn (hPcont.mono hK)
  have hJcov : (C.f∘f) '' K⊆⋃ j,points (exhauster U j) := by
    rw [hEx.2]
    exact image_subset_iff.2 (hPmap.mono_left hK)
  have hMono : Monotone (fun j=>points (exhauster U j)) :=
    monotone_nat_of_le_succ fun j=>subset_closure.trans (hEx.1 j).2.2
  obtain ⟨j,hJ⟩ := hImageK.elim_directed_cover _ (fun j=>(exhauster U j).isOpen) hJcov hMono.directed_le
  let i:=j
  have hFit : MapsTo (localCoord (e.inv s)∘o.f) (closure (points N.outer.inside))
      (points (exhauster U (n+i))) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩:=hClosure.symm ▸ hz
    rw [Function.comp_apply,hPhys u (hK hu)]
    exact hMono (Nat.le_add_left _ _) (hJ ⟨u,hu,rfl⟩)
  have hCoord : EqOn (atInfinity f) G (closure (onSphere D.outer.inside)) := by
    intro z hz
    rw [N5_2.closed_cap_image hD.2.2.1] at hz
    obtain ⟨u,hu,rfl⟩:=hz
    exact (hGcoord u (hK hu)).symm
  have hCapEq : B.embed '' closure (onSphere N.inner.inside)=G '' closure (onSphere D.inner.inside) := by
    rw [hInnerMap]
    exact EqOn.image_eq (hCoord.mono (closure_mono (image_mono (N4_1.inner_subset_outer hD))))
  have hEdgeEq : B.embed '' N.inner.edge.trace=G '' D.inner.edge.trace := by
    rw [hBE]
    exact EqOn.image_eq (hCoord.mono (fun z hz=>closure_mono (image_mono (N4_1.inner_subset_outer hD))
      (frontier_subset_closure (by change z∈frontier (onSphere D.inner.inside);rw [N4_1.frontier_of_valid hD.1];exact Or.inl hz))))
  have hPhys' (z:ℂ) (hz:z∈closure (points N.inner.inside)) :
      localCoord (e.inv s) (o.f z)=C.f (value (B.embed (pt z))) := by
    obtain ⟨u,hu,rfl⟩:=hInner.symm ▸ hz
    have huK := closure_mono (N4_1.inner_subset_outer hD) hu
    rw [hPhys u (hK huK),hPoint u huK]
    rfl
  have hInside : points D.outer.inside⊆H:=N4_1.inside_le_hWin hD.2.2.1
  have h0K : (0:ℂ)∈K:=by
    simpa using N4_1.cap_real_mem_closure hD.2.2.1
      (show (0:ℝ)∈D.outer.flat from ⟨hD.2.2.1.1.le,hD.2.2.1.2.1.le⟩)
  have h0O : (0:ℂ)∈O:=hDomain (hK h0K)
  have hqL : Tendsto q (𝓝[points D.outer.inside] (0:ℂ)) (𝓝 0) := by
    simpa [hq0] using ((hQd.continuousOn.continuousAt (hO.mem_nhds h0O)).tendsto.mono_left nhdsWithin_le_nhds)
  have hfL : Tendsto f (𝓝[points D.outer.inside] (0:ℂ)) (𝓝 0) := by
    simpa [hf0] using ((hFd.continuousOn.continuousAt (hO.mem_nhds h0O)).tendsto.mono_left nhdsWithin_le_nhds)
  letI : SimplyConnectedSpace (points D.outer.inside):=N4_1.cap_simplyConnected hD.2.2.1
  have hPre : IsPreconnected (points D.outer.inside):=(isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
  have hqd:=hQd.mono (subset_closure.trans (hK.trans hDomain))
  have hfd:=hFd.mono (subset_closure.trans (hK.trans hDomain))
  have hqm' : MapsTo q (points D.outer.inside) (points N.outer.inside) := fun z hz=>hI ▸ mem_image_of_mem q hz
  have hfm' : MapsTo f (points D.outer.inside) H := (hfm.mono_left hInside).mono_right hObsH
  have hCal:=terminal_opening_phase_calibration hUse D.outer.inside.isOpen hPre h0K hqd hfd hqm' hfm'
    hg (hgEq.mono hInside) ⟨ha.1.mono hInside,fun z hz=>ha.2 z (hInside hz)⟩
    ⟨hb.1.mono hInside,fun z hz=>hb.2 z (hInside hz)⟩ hδ hδarg hθ hqL hfL
    ((haB 0 ⟨by linarith,hd⟩).mono_left (nhdsWithin_mono _ hInside))
    ((hbB 0 ⟨by linarith,hd⟩).mono_left (nhdsWithin_mono _ hInside)) hδ0 hθ0
  have hPhase (z:ℂ) (hz:z∈points D.outer.inside) :
      exteriorPhase e s (C.f (f z))-2*Opening.sameBranch N o.f o.a.w (q z)+
        Opening.sameBranch N (deriv o.f) (o.a.w+π/2) (q z)=C.a (f z)+b z-a z := by
    obtain ⟨hδe,hθe⟩:=hCal z hz
    rw [hα z (hInside hz),hδe]
    linarith
  refine ⟨N,B,i,hUse,hB,hMatch,hW,hFit,hCapEq,hEdgeEq,hPhys',?_⟩
  intro x hx hRef hCommon
  exact terminal_mapped_cap_field hAU hC hk he hUse hB ho hD hI hPoint hArg
    (hfm.mono_left hInside) rfl (fun z hz=>hPhys z (Or.inl (hInside hz))) hPhase hx hCommon

end IGBlueprint.Lib.N25_6
