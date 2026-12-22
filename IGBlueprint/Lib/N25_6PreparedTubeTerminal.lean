import IGBlueprint.Lib.N25_6ObservationCaps
import IGBlueprint.Lib.N25_6ConditionalTerminalGraphs
import IGBlueprint.Lib.N25_6GroundedCorridorFamily
import IGBlueprint.Lib.N25_6TubeTailObservation

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval N25Bank Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N5_4 N22_1

/-- On one fixed earlier history, all fresh crossings of a calibrated
tube obey the exact finite-word terminal inequalities. The countable
compact observation family and its tested openings are chosen before
the conditional maximal sample is read. -/
theorem prepared_tube_terminal {U A : Window} (hAU : A≤U)
    {e : PlaneRay} {s k : ℝ} {z : ℂ} {x : ℝ} (hk : flowing k)
    (he : reciprocalDisk (e.trace s) s (e.inv s)) (hX : e.X s∈Ioo 0 fullTurn)
    (hFront : ∀ w∈e.trace s,-z.im<w.im) (T : TerminalTube e s z x)
    (hU : Greenian U) (hA : Greenian A) (hRes : points A=points U\e.trace s)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m) {M : Fld U}
    (hM : e.grounded (Seed.flow k 0 0) m s M)
    (hEx : Exhausts U (exhauster U)) {μ : Measure (MaxPair U)} [IsProbabilityMeasure μ] (n : ℕ)
    (hSupp : ∀ᵐ y∂μ,Ray.consistent (exhauster U) y.1∧
      (∀ j,(y.1 j).admissibleTo (Ray.endTime U y.1 j))∧
      (∀ j,y.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime U y.1 (n+i)∧(y.1 (n+i)).absolute s=e)
    (hTest : ∀ i:ℕ,cutTested (Seed.flow k 0 0) (exhauster U (n+i)) (s,e)
      (μ.map (maxLevelRead (n+i))))
    (hField : ∀ g : ℂ→ℝ,Harmonic (points A) g→Represents M (points A) g→
      (μ.map Prod.snd).map (restrictField A)=gffLaw A g)
    {β δ θ : ℂ→ℝ} {hL hR a : ℝ}
    (hf : DifferentiableOn ℂ (tubeFinitePhys T) H) (hfi : InjOn (tubeFinitePhys T) H)
    (hfm : MapsTo (tubeFinitePhys T) H (points A)) (hβ : Lift H (tubeFinitePhys T) β)
    (hf₀ : tubeFinitePhys T 0∈e.trace s) (hf₁ : tubeFinitePhys T 1∉points U)
    {R : ℝ} (hRpos : 0<R)
    (hBoundary₀ : ∀ t∈Ioo (-R) R,tubeFinitePhys T t∈e.trace s∧
      Tendsto (tubeFinitePhys T) (𝓝[H] (t:ℂ)) (𝓝 (tubeFinitePhys T t)))
    (hBoundary₁ : ∀ t∈Ioo (1-R) (1+R),tubeFinitePhys T t∉points U∧
      Tendsto (tubeFinitePhys T) (𝓝[H] (t:ℂ)) (𝓝 (tubeFinitePhys T t)))
    (hLaunchL : ∀ t∈Ioo (-R) 0,Tendsto
      (fun z=>e.mean (Seed.flow k 0 0) s (tubeFinitePhys T z)-chi k*β z)
      (𝓝[H] (t:ℂ)) (𝓝 (-lam k)))
    (hLaunchR : ∀ t∈Ioo 0 R,Tendsto
      (fun z=>e.mean (Seed.flow k 0 0) s (tubeFinitePhys T z)-chi k*β z)
      (𝓝[H] (t:ℂ)) (𝓝 (lam k)))
    (hReceiveL : ∀ t∈Ioo (1-R) 1,Tendsto (fun z=>m (tubeFinitePhys T z)-chi k*β z)
      (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)))
    (hReceiveR : ∀ t∈Ioo 1 (1+R),Tendsto (fun z=>m (tubeFinitePhys T z)-chi k*β z)
      (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)))
    (hBound₀ : ∃ B : ℝ,∀ᶠ z in 𝓝[H] (0:ℂ),
      |e.mean (Seed.flow k 0 0) s (tubeFinitePhys T z)-chi k*β z|≤B)
    (hBound₁ : ∃ B : ℝ,∀ᶠ z in 𝓝[H] (1:ℂ),|m (tubeFinitePhys T z)-chi k*β z|≤B)
    (hgd : DifferentiableOn ℂ (tubeFiniteDisk T) H) (hgi : InjOn (tubeFiniteDisk T) H)
    (hgm : MapsTo (tubeFiniteDisk T) H N21_3.puncDisc)
    (hgc : ContinuousOn (tubeFiniteDisk T) QuantumZipper.Hbar)
    {R₀ : ℝ} (hR₀ : 0<R₀) {Gd : ℂ→ℂ}
    (hGd : DifferentiableOn ℂ Gd (Metric.ball 0 R₀))
    (hGde : EqOn Gd (tubeFiniteDisk T) (Metric.ball 0 R₀∩H))
    (hGdr : ∀ z∈Metric.ball 0 R₀,z.im=0→‖Gd z‖=1) (hGd₀ : Gd 0=cis (-e.U s))
    (hPhys : ∀ u∈H∪(Complex.ofReal '' Ioo (-R₀) R₀),tubeFinitePhys T u=
      localCoord (e.inv s) (tubeFiniteDisk T u))
    (hPcont : ContinuousOn (tubeFinitePhys T) (H∪(Complex.ofReal '' Ioo (-R₀) R₀)))
    (hPmap : MapsTo (tubeFinitePhys T) (H∪(Complex.ofReal '' Ioo (-R₀) R₀)) (points U))
    (hδ : ContinuousOn δ H) (hδarg : ∀ v∈H,ArgOf (δ v) (tubeFiniteDisk T v))
    (hθ : Lift H (tubeFiniteDisk T) θ)
    (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s))))
    (hθ₀ : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-(e.U s)+π/2)))
    (hFormula : EqOn β (fun v=>exteriorPhase e s (tubeFinitePhys T v)-2*δ v+θ v) H) :
    ∀ᵐ y∂μ,Nonempty (TubeTail T U y.1)→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*a)/lam k-1 := by
  let w:=terminalWord k hL hR a
  have hw:=terminalWord_ready k hL hR a
  obtain ⟨g,hg,hRep,r,hr,hrsmall,hCorr⟩:=grounded_corridor_family hk hU hA hAU hRes hK hKU hm hM
    hf hfi hfm hβ hf₀ hf₁ hRpos hBoundary₀ hBoundary₁ hLaunchL hLaunchR hReceiveL hReceiveR hBound₀ hBound₁
  let Iv:=Ioo (-r) r∪Ioo (1-r) (1+r)
  let J:={j:ℕ // (0:ℂ)∈innerRecord Iv j∧(1:ℂ)∈innerRecord Iv j}
  choose C hCf hCa hCx hCy hFit hCmp hObs hCl G hGc hGi hGim hG₀ hG hGH d hd b hb hReal hMono hArg using
    fun j:J=>hCorr j.1 j.2.1 j.2.2
  obtain ⟨o,ho,hov,hu,r₁,hr₁,hSource⟩:=separated_opening_choice hk hX
  have hTarget (t:ℝ) (ht:t∈Ioo (-(1/4)) (1/4)) (hne:t≠0) :
      t∉w.marks∧w.heights k t=if t<0 then -lam k else lam k := by
    have hh:=terminalWord_bank_values hk.1 hL hR a
    have hM : w.marks={0,1/2,1}:=terminalWord_marks k hL hR a
    refine ⟨?_,?_⟩
    · rw [hM]
      intro he
      rcases (show t=0∨t=1/2∨t=1 by simpa using he) with h|h|h
      · exact hne h
      · linarith [ht.2]
      · linarith [ht.2]
    · rcases lt_or_gt_of_ne hne with h|h
      · rw [if_pos h];exact hh.1 t h
      · rw [if_neg h.not_gt];exact hh.2.1 t ⟨h,by linarith [ht.2]⟩
  let Success (j:J) (y:MaxPair U):Prop := ∃ c:TubeTail T U y.1,∃ path:ℝ→Sph,
    ContinuousOn path unitInterval∧InjOn path unitInterval∧path 0=pt 0∧path 1=realPt 1∧
    MapsTo path (Ioo 0 1) half∧MapsTo path (Ioo 0 1) (pt '' points (C j).obs)∧
    ∀ u∈unitInterval,tubeFinitePhys T (value (path u))=c.η u
  have hc : ∀ᵐ y∂μ,∀ j,y.1 j∈planeCont:=hSupp.mono fun _ h=>h.2.2.1
  have hTerm (j:J) : ∀ᵐ y∂μ,Success j y→
      (hR-hL)/lam k≤-2∧avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1∧avoid k≤ (hL-chi k*a)/lam k-1 := by
    have hPhys' : ∀ u∈H∪(Complex.ofReal '' Ioo (-R₀) R₀),(C j).f u=
        localCoord (e.inv s) (tubeFiniteDisk T u) := by simpa [hCf j] using hPhys
    have hPcont' : ContinuousOn (C j).f (H∪(Complex.ofReal '' Ioo (-R₀) R₀)):=by simpa [hCf j] using hPcont
    have hPmap' : MapsTo (C j).f (H∪(Complex.ofReal '' Ioo (-R₀) R₀)) (points U):=by simpa [hCf j] using hPmap
    have how : o.a.w= -(e.U s) := by rw [ho];rfl
    obtain ⟨ε,hε,hεd,hSmall,hMapped⟩:=observation_mapped_caps hAU hk hw (hFit j) he ho hov hu hEx n
      (hd j) (hGc j) (hGi j) (hGim j) (hG₀ j) (hG j) (hGH j) (hReal j) (hb j) (hArg j)
      hr₁ (by norm_num : 0<(1:ℝ)/4) hSource hTarget hR₀ hgd hgi hgm hgc hGd hGde hGdr
      (by rw [how];exact hGd₀) hPhys' hPcont' hPmap' hδ hδarg hθ
      (by rw [how];exact hδ₀) (by rw [how];exact hθ₀)
      (fun v hv=>by rw [hCa j,hCf j];exact hFormula hv)
    apply fixed_chart_terminal hAU hc hk (hField g hg hRep) (hFit j) (hCmp j)
    intro P hP hP₁ hP₂ hCommon
    exact conditional_terminal_graphs hAU hk hw (hFit j) he ho hu hEx n hSupp hTest
      hε (hG₀ j) (hGc j) (hGi j) (hGim j) (hG j) (hGH j) (hb j)
      (fun t ht=>hReal j t ⟨by linarith [ht.1],ht.2.trans_le hεd⟩)
      ((hMono j).mono fun t ht=>⟨by linarith [ht.1],ht.2.trans_le hεd⟩)
      hSmall hMapped (by
        filter_upwards [hSupp] with y hy hyS
        obtain ⟨c,path,hpc,hpi,hp0,hp1,hpH,hpObs,hpRead⟩:=hyS
        let E:=Ray.endTime U y.1
        have hE : StrictMono E:=strictMono_nat_of_lt_succ fun l=>(adjacent_strict_record hEx hy.1 hy.2.1 l).1
        have hs : Ray.live U y.1 s:=⟨n+0,(hy.2.2.2 0).1.le⟩
        obtain ⟨hClock,hClockM,hClock₀,hClockR⟩:=tailClock_spec hE hs
        refine ⟨path,tailClock E s,hpc,hpi,hp0,hp1,hpH,hpObs,hClock,hClockM,hClock₀,?_,?_,?_⟩
        · intro u hu
          have hh:=mem_image_of_mem (tailClock E s) hu
          rw [hClockR] at hh
          exact hh.2
        · intro u hu
          rw [hCf j,hpRead u ⟨hu.1,hu.2.le⟩]
          exact c.actual u hu
        · intro u hu
          rw [←c.actual u ⟨hu.1.le,hu.2⟩]
          exact c.exterior ⟨hu.1,hu.2.le⟩)
      hP₁ hP₂ hCommon
  filter_upwards [ae_all_iff.2 hTerm] with y hy ⟨c⟩
  obtain ⟨path,hpc,hpi,hp0,hp1,hpH,hpRead⟩:=tube_tail_path he hFront c
  obtain ⟨j,hj₀,hj₁,hj⟩:=tube_path_record hr hrsmall hpc hp0 hp1 hpH
  let i:J:=⟨j,hj₀,hj₁⟩
  apply hy i
  refine ⟨c,path,hpc,hpi,hp0,hp1,hpH,?_,hpRead⟩
  intro u hu
  obtain ⟨v,hv,heq⟩:=hpH hu
  have hVal : value (path u)=v:=by rw [←heq];rfl
  exact ⟨v,hObs i ⟨hVal ▸ hj u (Ioo_subset_Icc_self hu),hv⟩,heq⟩

end IGBlueprint.Lib.N25_6
