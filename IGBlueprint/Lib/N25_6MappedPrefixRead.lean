import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N25_6TerminalPrefixAtLevel
import IGBlueprint.Lib.N25_6RawShearedCover

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The raw arc cut in the auxiliary chart lifts to the actual proper
opening cap, then reads exactly from the selected compact record. -/
theorem mapped_prefix_read {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ j,(γ j).admissibleTo (Ray.endTime U γ j))
    (hCont : ∀ j,γ j∈N20_0.planeCont)
    {s : ℝ} {e : PlaneRay} {j : ℕ} (hs : s<Ray.endTime U γ j)
    (he : (γ j).absolute s=e)
    {o : Opening} {N : Nest} {B : Launch} (hu : o.usable N) (hB : B.valid N)
    (hFit : MapsTo (localCoord (e.inv s)∘o.f)
      (closure (points N.outer.inside)) (points (exhauster U j)))
    (hRoot : cis ((γ j).w s)=o.f 0)
    {path : ℝ→Sph} (hPath : ContinuousOn path unitInterval)
    (hPathI : InjOn path unitInterval) (hPath₀ : path 0=pt 0)
    (hPathH : MapsTo path (Ioo 0 1) half) {t : ℝ} (ht : t∈Ioo 0 1)
    {clock : ℝ→ℝ} (hc : ContinuousOn clock (Icc 0 t))
    (hcm : StrictMonoOn clock (Icc 0 t)) (h0 : clock 0=s)
    (hLive : ∀ v∈Icc 0 t,Ray.live U γ (clock v))
    (hCap : ∀ v∈Icc 0 t,path v∈B.embed '' closure (onSphere N.inner.inside))
    (hBefore : ∀ v∈Ico 0 t,path v∉B.embed '' N.inner.edge.trace)
    (hHit : path t∈B.embed '' N.inner.edge.trace)
    {f : ℂ→ℂ}
    (hPhys : ∀ w∈closure (points N.inner.inside),
      localCoord (e.inv s) (o.f w)=f (value (B.embed (pt w))))
    (hPathRead : ∀ v∈Icc 0 t,f (value (path v))=
      (Ray.atClock U γ (clock v)).η (clock v))
    (hExt : ∀ v∈Ioc 0 t,(Ray.atClock U γ (clock v)).η (clock v)∈e.exterior s)
    (p : Seed) (g : Fld U) :
    ((o.fromExit N p s (γ j,g)).1).map B.embed=Curve.ofFun (fun u=>path (t*u)) := by
  have hExist (v:ℝ) (hv:v∈Icc 0 t) :
      ∃ w∈closure (points N.inner.inside),B.embed (pt w)=path v := by
    obtain ⟨w,hw,heq⟩ := hCap v hv
    rw [N5_2.closed_cap_image hu.2.1.1] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    exact ⟨z,hz,heq⟩
  let ψ (v:ℝ):=if hv:v∈Icc 0 t then Classical.choose (hExist v hv) else 0
  have hψ (v:ℝ) (hv:v∈Icc 0 t) :
      ψ v∈closure (points N.inner.inside)∧B.embed (pt (ψ v))=path v := by
    have hEq : ψ v=Classical.choose (hExist v hv) := dif_pos hv
    rw [hEq]
    exact Classical.choose_spec (hExist v hv)
  have hCl : closure (onSphere N.inner.inside)⊆closure (onSphere N.outer.inside) :=
    closure_mono (image_mono (N4_1.inner_subset_outer hu.2.1))
  have hPt (v:ℝ) (hv:v∈Icc 0 t) : pt (ψ v)∈closure (onSphere N.inner.inside) := by
    rw [N5_2.closed_cap_image hu.2.1.1]
    exact ⟨_,(hψ v hv).1,rfl⟩
  have hψ₀ : ψ 0=0 := by
    have hz : (0:ℝ)∈Icc 0 t:=⟨le_rfl,ht.1.le⟩
    have hz' : pt 0∈closure (onSphere N.outer.inside) :=
      N4_1.realPt_mem_closure hu.2.1.2.2.1 ⟨hu.2.1.2.2.1.1.le,hu.2.1.2.2.1.2.1.le⟩
    apply OnePoint.coe_injective
    exact hB.2.2.2.1 (hCl (hPt 0 hz)) hz' ((hψ 0 hz).2.trans (hPath₀.trans hB.2.1.symm))
  have hψH : MapsTo ψ (Ioc 0 t) H := by
    intro v hv
    have hv' : v∈Icc 0 t:=⟨hv.1.le,hv.2⟩
    have hbar := cap_closure_Hbar hu.2.1.1 (hψ v hv').1
    rcases (show 0≤(ψ v).im from hbar).eq_or_lt with hreal | hpos
    · have heq : ψ v=((ψ v).re:ℂ):=Complex.ext rfl (by simp [hreal.symm])
      have hflat := N4_1.cap_real_mem_flat_of_closure hu.2.1.2.2.1
        (heq ▸ (closure_mono (N4_1.inner_subset_outer hu.2.1) (hψ v hv').1))
      have hreal' := hB.2.2.2.2.2.2.2.2.2 _ hflat
      have h := hPathH ⟨hv.1,hv.2.trans_lt ht.2⟩
      rw [←(hψ v hv').2,heq] at h
      change B.embed (realPt (ψ v).re)∈half at h
      rw [hreal'] at h
      exact False.elim ((N4_5B.realPt_mem_frontier _).2 h)
    · exact hpos
  have hPrev (v:ℝ) (hv:v∈Ico 0 t) : pt (ψ v)∉N.inner.edge.trace := by
    intro h
    exact hBefore v hv ⟨_,h,(hψ v ⟨hv.1,hv.2.le⟩).2⟩
  have hEdge : pt (ψ t)∈N.inner.edge.trace := by
    obtain ⟨w,hw,heq⟩:=hHit
    have hwK : w∈closure (onSphere N.inner.inside):=
      frontier_subset_closure (by rw [N4_1.frontier_of_valid hu.2.1.1];exact Or.inl hw)
    have htt : t∈Icc 0 t:=⟨ht.1.le,le_rfl⟩
    have heq' := hB.2.2.2.1 (hCl (hPt t htt)) (hCl hwK) ((hψ t htt).2.trans heq.symm)
    rwa [heq']
  exact terminal_prefix_at_level hEx hC hAd hCont hs he hu hB hFit hRoot
    hPath hPathI ht hc hcm h0 hLive (fun v hv=>(hψ v hv).1) hψ₀ hψH hPrev hEdge
    (fun v hv=>by rw [hPhys _ (hψ v hv).1,(hψ v hv).2];exact hPathRead v hv)
    hExt (fun v hv=>(hψ v hv).2) p g

end IGBlueprint.Lib.N25_6
