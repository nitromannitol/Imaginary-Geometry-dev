import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N25_6TerminalGraphFamily
import IGBlueprint.Lib.N25_6MappedPrefixRead
import IGBlueprint.Lib.N25_6MaxLevelReadMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N5_4 N37_3Mu

/-- The compact tested laws of one fixed conditional history imply
the actual reference landing for every crossing confined to the
observation, by the countable family of transported sheared caps. -/
theorem conditional_terminal_graphs {U A : Window} (hAU : A≤U)
    {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {C : Corridor} (hC : C.fits A)
    {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s) (hUnforced : o.unforced)
    (hEx : Exhausts U (exhauster U)) {μ : Measure (MaxPair U)} [IsProbabilityMeasure μ] (n : ℕ)
    (hSupp : ∀ᵐ x∂μ,Ray.consistent (exhauster U) x.1∧
      (∀ j,(x.1 j).admissibleTo (Ray.endTime U x.1 j))∧
      (∀ j,x.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime U x.1 (n+i)∧(x.1 (n+i)).absolute s=e)
    (hTest : ∀ i:ℕ,cutTested (Seed.flow k 0 0) (exhauster U (n+i)) (s,e)
      (μ.map (maxLevelRead (n+i))))
    {G : SphereMap} {d : ℝ} (hd : 0<d)
    (hG₀ : G (pt 0)=pt 0) (hGc : ContinuousOn G (closure half))
    (hGi : InjOn G (closure half)) (hGim : G '' closure half=pt '' closure (points C.obs))
    (hG : SupercriticalConformalCovariance.IsConformalBijection (localCoord G) H (points C.obs))
    (hGH : MapsTo G half half) {b : ℂ→ℝ} (hb : Lift H (localCoord G) b)
    (hReal : ∀ t∈Ioo (-d) d,G (realPt t)=realPt (localCoord G t).re)
    (hMono : StrictMonoOn (fun t:ℝ=>(localCoord G t).re) (Ioo (-d) d))
    (hSmall : ∀ t∈Ioo (-d) d,(localCoord G t).re∈Ioo (-(1/2)) (1/2))
    (hMapped : ∀ p : ℚ×ℚ×ℕ×ℕ,GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1→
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
          (o.fromExit N (Seed.flow k 0 0) s x).2=B.localField N k hRef)
    {Success : MaxPair U→Prop}
    (hSuccess : ∀ᵐ x∂μ,Success x→∃ path : ℝ→Sph,∃ clock : ℝ→ℝ,
      ContinuousOn path unitInterval∧InjOn path unitInterval∧path 0=pt 0∧path 1=realPt 1∧
      MapsTo path (Ioo 0 1) half∧MapsTo path (Ioo 0 1) (pt '' points C.obs)∧
      ContinuousOn clock (Ico 0 1)∧StrictMonoOn clock (Ico 0 1)∧clock 0=s∧
      (∀ v∈Ico 0 1,Ray.live U x.1 (clock v))∧
      (∀ v∈Ico 0 1,C.f (value (path v))=(Ray.atClock U x.1 (clock v)).η (clock v))∧
      (∀ v∈Ioo 0 1,(Ray.atClock U x.1 (clock v)).η (clock v)∈e.exterior s))
    {P : Measure (MaxPair U×HField)} (hP₁ : P.map Prod.fst=μ) (hP₂ : P.map Prod.snd≪w.field k)
    (hCommon : ∀ᵐ x∂P,coordField C.obs C.f C.a (chi k) (restrictField A x.1.2)=restrictField C.obs x.2) :
    ∀ᵐ x∂P,Success x.1→FreshLanding (graphPath k w x.2) 1 := by
  let ι := {p : ℚ×ℚ×ℕ×ℕ // GoodM (Ioo (-d) d) p.1 p.2.1 p.2.2.1}
  choose N B i hUse hB hMatch hW hFit hCap hEdge hPhys hField using
    fun p:ι=>hMapped p.1 p.2
  let j (p:ι):=n+i p
  let seed:=Seed.flow k 0 0
  have hp := ordinary_seed_good hk
  have hc : ∀ᵐ x∂μ,∀ j,x.1 j∈planeCont := hSupp.mono fun _ h=>h.2.2.1
  have hsupp (p:ι) : ∀ᵐ x∂μ,(x.1 (j p)).stoppedAt (exhauster U (j p))∧
      s≤(x.1 (j p)).exitTime (exhauster U (j p))∧
      (x.1 (j p)).admissibleTo ((x.1 (j p)).exitTime (exhauster U (j p)))∧
      (x.1 (j p)).absolute s=e :=
    hSupp.mono fun x hx=>⟨(hx.1 (j p)).1,(hx.2.2.2 (i p)).1.le,hx.2.1 _,(hx.2.2.2 (i p)).2⟩
  have hTests (p:ι) : o.tested (N p) k ((μ.map (maxLevelRead (j p))).map (o.fromExit (N p) seed s)) :=
    hTest (i p) o (N p) ho (hUse p) hUnforced (hFit p)
  have hMeas (p:ι) : AEMeasurable (o.fromExit (N p) seed s) (μ.map (maxLevelRead (j p))) :=
    aemeasurable_maxLevel_fromExit (subset_closure.trans (hEx.1 (j p)).1.2.2.2)
      he (hUse p) ho (hFit p) hc (hsupp p)
  have hRead (p:ι) : ∀ᵐ x∂P,(o.fromExit (N p) seed s (maxLevelRead (j p) x.1)).2= (B p).localField (N p) k x.2 := by
    have hS:=ae_of_ae_map measurable_fst.aemeasurable (hP₁.symm ▸ hsupp p)
    filter_upwards [hS,hCommon] with x hx hC
    exact hField p hx.2.2.2 hC
  apply terminal_graph_of_compact_tests hp hw N B j
    (fun p=>⟨(hUse p).2.1,hB p,hMatch p,hW p⟩) hTests hMeas _ hP₁ hP₂ hRead
  filter_upwards [hSupp,hSuccess] with x hx hS hsuccess
  obtain ⟨path,clock,hPath,hPathI,h0,h1,hH,hObs,hClock,hMonoC,hClock₀,hLive,hPhysical,hExt⟩:=hS hsuccess
  refine ⟨path,hPath,hPathI,h0,h1,hH,?_⟩
  intro a ha
  obtain ⟨p,hp',t,ht,hPcap,hPprev,hPhit⟩:=
    raw_sheared_prefix_cover hd hG₀ hGc hGi hGim hG hGH hb hReal hMono hSmall hw
      hPath hPathI h0 h1 hObs hH ha
  let q : ι:=⟨p,hp'⟩
  have hJ := hx.2.2.2 (i q)
  have hRoot : cis ((x.1 (j q)).w s)=o.f 0 := by
    have hz : 0<o.z.im:=by linarith [(hUse q).1.2.1,(hUse q).1.2.2.1]
    have hF0 : o.f 0=cis o.a.w := by
      unfold Opening.f Opening.poleImage
      have hz0 : o.z≠0:=fun h=>by rw [h] at hz;simp at hz
      field_simp [hz0,star_ne_zero.2 hz0]
      ring
    have hU := congrArg (fun a:PlaneRay=>a.U s) hJ.2
    simp only [PlaneRay.absolute,min_self] at hU
    rw [hF0,ho]
    change cis (-fracTurn ((x.1 (j q)).U s))=cis (-e.U s)
    have hU' : (x.1 (j q)).U s=e.U s := by simpa [Function.comp_apply] using hU
    rw [N29_1.cis_neg_fracTurn,hU']
  have hct : Icc 0 t⊆Ico 0 1 := fun v hv=>⟨hv.1,hv.2.trans_lt ht.2⟩
  refine ⟨t,ht,q,?_⟩
  exact mapped_prefix_read hEx hx.1 hx.2.1 hx.2.2.1 hJ.1 hJ.2
    (hUse q) (hB q) (hFit q) hRoot hPath hPathI h0 hH ⟨by linarith [ha.1,ht.1],ht.2⟩
    (hClock.mono hct) (hMonoC.mono hct) hClock₀ (fun v hv=>hLive v (hct hv))
    (fun v hv=>by rw [hCap q];exact hPcap v hv)
    (fun v hv=>by rw [hEdge q];exact hPprev v hv)
    (by rw [hEdge q];exact hPhit) (hPhys q)
    (fun v hv=>hPhysical v (hct hv)) (fun v hv=>hExt v ⟨hv.1,hv.2.trans_lt ht.2⟩)
    seed x.2

end IGBlueprint.Lib.N25_6
