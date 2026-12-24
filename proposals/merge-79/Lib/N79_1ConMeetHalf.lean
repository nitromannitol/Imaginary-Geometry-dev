import IGBlueprint.Lib.N79_1ConMeetLaunch
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 79.1: two stopped samples go on together, in the half plane

The forms of the extension lemmas whose conclusion is `L '' a[0,p'] = b[0,q']`.  No maps of the sphere are used, so the
transition map need only be defined near the launch.
-/

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N79_1
open IGBlueprint.Lib.N62_4 InteractingSLE
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar fwdMap fwdHull)

/-- **One launch, read in the half plane.** -/
theorem half_agreement {i : DiskRadii} {A B : Launch} (hAv : A.valid (diskRadiiNest i))
    (hBv : B.valid (diskRadiiNest i)) {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (hSeg : A.segment (diskRadiiNest i) a.path=B.segment (diskRadiiNest i) b.path)
    {U : Set ℂ} {L : ℂ→ℂ} (hLc : ContinuousOn L U) (hLi : InjOn L U)
    (hP : ∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),
      ∃ v∈U∩Hbar,A.embed z=pt v ∧ B.embed z=pt (L v))
    {p q : ℝ≥0}
    (hAvoid₁ : ∀ v∈Icc 0 (cl a p),a.path.run v∉A.embed '' (diskRadiiNest i).inner.edge.trace)
    (hAvoid₂ : ∀ v∈Icc 0 (cl b q),b.path.run v∉B.embed '' (diskRadiiNest i).inner.edge.trace)
    (hEnds : L (a.η p)=b.η q) :
    ∃ p' q' : ℝ≥0,p<p' ∧ q<q' ∧ a.track p'⊆U ∧ L (a.η p')=b.η q' ∧ L '' a.track p'=b.track q' := by
  obtain ⟨hTipA0,haN,haC0⟩ := stage_path_ends ha haW ha0 haTop
  obtain ⟨hTipB0,hbN,-⟩ := stage_path_ends hb hbW hb0 hbTop
  have haSimple : a.path.Simple := (N4_5I.path_good ha haS haTop).1
  have hbSimple : b.path.Simple := (N4_5I.path_good hb hbS hbTop).1
  set N := diskRadiiNest i with hNdef
  have hN : N.valid := diskRadiiNest_valid i
  set K := closure (onSphere N.outer.inside) with hKdef
  have hK : IsCompact K := isClosed_closure.isCompact
  have hAc : ContinuousOn A.embed K := hAv.2.2.1
  have hBc : ContinuousOn B.embed K := hBv.2.2.1
  have hEdge : N.inner.edge.trace⊆K := by
    intro z hz
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hE₁ : IsClosed (A.embed '' N.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image_of_continuousOn (hAc.mono hEdge)).isClosed
  have hE₂ : IsClosed (B.embed '' N.inner.edge.trace) :=
    ((N4_1.isCompact_trace _).image_of_continuousOn (hBc.mono hEdge)).isClosed
  obtain ⟨hcK,hcEq⟩ := N4_1.launch_segment_map_spec hN hAv hTipA0 (N4_1.trace_path_subset ha)
  obtain ⟨hdK,hdEq⟩ := N4_1.launch_segment_map_spec hN hBv hTipB0 (N4_1.trace_path_subset hb)
  have hcp1 : cl a p<1 := cl_lt_one ha haS
    (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))
    (by rw [haTop]; exact ENNReal.coe_lt_top)
  have hcq1 : cl b q<1 := cl_lt_one hb hbS
    (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))
    (by rw [hbTop]; exact ENNReal.coe_lt_top)
  set b₁ := a.path.firstTime (A.embed '' N.inner.edge.trace) with hb₁def
  set e₁ := b.path.firstTime (B.embed '' N.inner.edge.trace) with he₁def
  have hb₁ : cl a p<b₁ := firstTime_gt_prefix hE₁ hcp1 hAvoid₁
  have he₁ : cl b q<e₁ := firstTime_gt_prefix hE₂ hcq1 hAvoid₂
  have hb1 : b₁≤1 := N2_9.firstTime_le_one _ _
  have he1 : e₁≤1 := N2_9.firstTime_le_one _ _
  have hb0' : 0<b₁ := (cl_mem a p).1.trans_lt hb₁
  have he0' : 0<e₁ := (cl_mem b q).1.trans_lt he₁
  have hcpart : a.path.part 0 b₁=(A.segment N a.path).map A.embed := hcEq.symm
  have hdpart : b.path.part 0 e₁=(B.segment N b.path).map B.embed := hdEq.symm
  have hctr : (a.path.part 0 b₁).trace⊆A.embed '' K := by
    rw [hcpart,N4_1.trace_map_compact hK hcK hAc]
    exact image_mono hcK
  have hAK : A.embed '' K⊆pt '' (U∩Hbar) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,he,-⟩ := hP z hz
    exact ⟨v,hv,he.symm⟩
  set F : SphereMap := fun z=>pt (L (value z)) with hFdef
  have hFpt (v : ℂ) : F (pt v)=pt (L v) := rfl
  have hptinj : Function.Injective pt := fun x y h=>OnePoint.coe_injective h
  have hFc : ContinuousOn F (pt '' U) := by
    rintro _ ⟨x,hx,rfl⟩
    have e : Filter.map pt (𝓝[U] x)=𝓝[pt '' U] (pt x) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq U x
    change Tendsto F (𝓝[pt '' U] (pt x)) (𝓝 (pt (L x)))
    rw [←e,tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto (L x)).comp (hLc x hx)
  have hFi : InjOn F (pt '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [hFpt,hFpt] at h
    rw [hLi hx hy (hptinj h)]
  have hcU : (a.path.part 0 b₁).trace⊆pt '' U :=
    (hctr.trans hAK).trans (image_mono inter_subset_left)
  have hFA : ContinuousOn (F ∘ A.embed) K := by
    refine hFc.comp hAc fun z hz=>?_
    exact image_mono inter_subset_left (hAK ⟨z,hz,rfl⟩)
  have hcoord : EqOn (F ∘ A.embed) B.embed K := by
    intro z hz
    obtain ⟨v,-,he,he'⟩ := hP z hz
    change F (A.embed z)=B.embed z
    rw [he,he',hFpt]
  have hMap : (a.path.part 0 b₁).map F=b.path.part 0 e₁ := by
    rw [hcpart,hdpart,N17_2Chart.map_map hK (hK.image_of_continuousOn hAc) hcK hAc (mapsTo_image _ _)
      (hFc.mono (hAK.trans (image_mono inter_subset_left))),
      N17_2Chart.map_congr hcK hcoord,hSeg]
  set c := a.path.part 0 b₁ with hcdef
  let β : unitInterval := ⟨b₁,hb0'.le,hb1⟩
  have hcrun0 : c.start=pt 0 := by
    rw [hcdef,N1_1J.part_start]
    exact hTipA0
  have hcfin : c.finish=a.path.run b₁ := N1_1J.part_finish _ _ _
  have hcN : ¬c.trace.Subsingleton := fun h=>by
    have h1 : c.start=c.finish := h ⟨0,unitInterval.zero_mem,rfl⟩ ⟨1,unitInterval.one_mem,rfl⟩
    rw [hcrun0,hcfin,←hTipA0] at h1
    exact hb0'.ne (haSimple unitInterval.zero_mem β.2 h1)
  obtain ⟨hSm,-,-,hS0,hS1,hSrun,hSpart⟩ := N5_4.mapped_prefix_clock (c := c) (F := F)
    (N4_1.isCompact_trace _) subset_rfl (hFc.mono hcU) (hFi.mono hcU) hcN
  generalize hSA : (N4_3Rep.Phi (N17_2Chart.comp F c.rep (hFc.mono hcU)
    (fun u => N17_2Chart.rep_mem_trace c u))) = SA at *
  -- the correspondence of the prefixes
  have hcut (x : ℝ) (hx : x∈Icc 0 b₁) : ∀ γ : unitInterval,(γ:ℝ)=x/b₁ →
      (a.path.part 0 x).map F=b.path.part 0 (e₁*SA γ) := by
    intro γ hγ
    have h := hSpart γ
    rw [hMap,hcdef,N1_1.part_part _ β.2 γ.2,N1_1.part_part _ ⟨he0'.le,he1⟩ (SA γ).2,hγ,
      mul_div_cancel₀ _ hb0'.ne'] at h
    exact h
  obtain ⟨v,-,hvc,-⟩ := exists_alive_time_of_run ha haW ha0
    (show 0<a.life by rw [haTop]; exact ENNReal.zero_lt_top)
    (show (cl a p+b₁)/2∈Ico (0:ℝ) 1 from ⟨by linarith [(cl_mem a p).1],by linarith⟩)
  have hpv : p<v := by
    by_contra! h
    have := cl_mono a h
    linarith
  have hvb : cl a v<b₁ := by rw [hvc]; linarith
  have hpvc : cl a p<cl a v := by rw [hvc]; linarith
  have hr (x : ℝ) (hx : x∈Icc 0 b₁) : x/b₁∈unitInterval :=
    ⟨div_nonneg hx.1 hb0'.le,(div_le_one hb0').2 hx.2⟩
  have hvI : cl a v∈Icc 0 b₁ := ⟨(cl_mem a v).1,hvb.le⟩
  have hpI : cl a p∈Icc 0 b₁ := ⟨(cl_mem a p).1,hb₁.le⟩
  let γv : unitInterval := ⟨_,hr _ hvI⟩
  let γp : unitInterval := ⟨_,hr _ hpI⟩
  have hv := hcut _ hvI γv rfl
  have hp := hcut _ hpI γp rfl
  have hsub (x : ℝ) (hx : x∈Icc 0 b₁) : (a.path.part 0 x).trace⊆c.trace := by
    rw [hcdef,N15_1.trace_part _ le_rfl hx.1 (hx.2.trans hb1),N15_1.trace_part _ le_rfl hb0'.le hb1]
    exact image_mono (Icc_subset_Icc_right hx.2)
  have hfin (x y : ℝ) (hx : x∈Icc 0 b₁) (h : (a.path.part 0 x).map F=b.path.part 0 y) :
      F (a.path.run x)=b.path.run y := by
    have h' := congrArg Curve.finish h
    rwa [IGBlueprint.Lib.N62_6Fin.finish_map' (hFc.mono ((hsub x hx).trans hcU)),
      N1_1J.part_finish,N1_1J.part_finish] at h'
  have hrunA (x : ℝ≥0) : a.path.run (cl a x)=pt (a.η x) :=
    run_cl_eq ha (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top)) _
  have hrunB (x : ℝ≥0) : b.path.run (cl b x)=pt (b.η x) :=
    run_cl_eq hb (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top)) _
  have hmem (y : unitInterval) : e₁*(SA y:ℝ)∈unitInterval :=
    ⟨mul_nonneg he0'.le (SA y).2.1,mul_le_one₀ he1 (SA y).2.1 (SA y).2.2⟩
  have hPv := hfin _ _ hvI hv
  have hPp := hfin _ _ hpI hp
  rw [hrunA,hFpt] at hPv hPp
  have hq : e₁*(SA γp:ℝ)=cl b q := by
    refine hbSimple (hmem γp) (cl_mem b q) ?_
    rw [←hPp,hrunB,hEnds]
  set σ : ℝ := e₁*(SA γv:ℝ) with hσdef
  have hqσ : cl b q<σ := by
    rw [←hq]
    have h : SA γp<SA γv := hSm (show γp<γv from div_lt_div_of_pos_right hpvc hb0')
    exact mul_lt_mul_of_pos_left h he0'
  have hσ1 : σ<1 := by
    have h1 : γv<(1:unitInterval) := show cl a v/b₁<1 from (div_lt_one hb0').2 hvb
    have h : (SA γv:ℝ)<1 := by
      have := hSm h1
      rw [hS1] at this
      exact this
    exact (mul_lt_of_lt_one_right he0' h).trans_le he1
  obtain ⟨w,-,hwc,-⟩ := exists_alive_time_of_run hb hbW hb0
    (show 0<b.life by rw [hbTop]; exact ENNReal.zero_lt_top)
    (show σ∈Ico (0:ℝ) 1 from ⟨(hmem γv).1,hσ1⟩)
  have hqw : q<w := by
    by_contra! h
    have h' : cl b w≤cl b q := cl_mono b h
    rw [hwc] at h'
    exact (not_lt.2 h') hqσ
  have htrA : (a.path.part 0 (cl a v)).trace=pt '' a.track v := capacity_prefix_trace ha haW ha0 haTop haS _
  have htrB : (b.path.part 0 (cl b w)).trace=pt '' b.track w := capacity_prefix_trace hb hbW hb0 hbTop hbS _
  have hvU : pt '' a.track v⊆pt '' U := htrA ▸ (hsub _ hvI).trans hcU
  have hEndv : L (a.η v)=b.η w := by
    apply hptinj
    rw [hPv,←hwc,hrunB]
  have hImg : F '' (pt '' a.track v)=pt '' b.track w := by
    have h := congrArg Curve.trace hv
    rw [←hwc,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl
      (hFc.mono ((hsub _ hvI).trans hcU)),htrA,htrB] at h
    exact h
  refine ⟨v,w,hpv,hqw,?_,hEndv,?_⟩
  · intro z hz
    obtain ⟨y,hy,he⟩ := hvU ⟨z,hz,rfl⟩
    exact hptinj he ▸ hy
  · apply hptinj.image_injective
    rw [←hImg,image_image,image_image]
    exact image_congr fun z _=>(hFpt z).symm

/-- `launch_extends` in the half plane. -/
theorem half_launch_extends {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    {w₁ w₂ : Word} {h₁ h₂ : HField} {C : Set (Word × (Curve × HField))}
    (hEA : (w₁,(a.path,h₁))∈C) (hEB : (w₂,(b.path,h₂))∈C)
    (hOpen : openingWord w₁=openingWord w₂)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p∈C,p.1.ready)
    (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {K U : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0:ℂ)∈K)
    (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hU : IsOpen U) (hKU : K⊆U)
    {L : ℂ→ℂ} (hLd : DifferentiableOn ℂ L U) (hLi : InjOn L U)
    (hL0 : L 0=0) (hLp : 0<deriv L 0) (hLs : ∀ z∈U,L (conj z)=conj (L z))
    (hLH : MapsTo L (U∩H) H)
    {μ : ℂ→ℝ} (hLift : Lift (U∩H) L μ)
    (hm₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0)
    (hm₂ : ∀ y∈w₂.marks,(y:ℂ)∈L '' K → y=0)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ x : ℝ,(x:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (x:ℂ)) (𝓝 0))
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V L μ (chi k) h₂)
    {p q : ℝ≥0} (hAK : a.track p⊆K) (hBK : b.track q⊆L '' K)
    (hEnds : L (a.η p)=b.η q) :
    ∃ p' q' : ℝ≥0,p<p' ∧ q<q' ∧ a.track p'⊆U ∧ L (a.η p')=b.η q' ∧ L '' a.track p'=b.track q' := by
  obtain ⟨hTipA0,haN,-⟩ := stage_path_ends ha haW ha0 haTop
  obtain ⟨hTipB0,hbN,-⟩ := stage_path_ends hb hbW hb0 hbTop
  have haSimple : a.path.Simple := (N4_5I.path_good ha haS haTop).1
  have hbSimple : b.path.Simple := (N4_5I.path_good hb hbS hbTop).1
  have hAret : (a.path.part 0 (cl a p)).trace⊆pt '' K := by
    rw [capacity_prefix_trace ha haW ha0 haTop haS]
    exact image_mono hAK
  have hBret : (b.path.part 0 (cl b q)).trace⊆pt '' (L '' K) := by
    rw [capacity_prefix_trace hb hbW hb0 hbTop hbS]
    exact image_mono hBK
  have hcp1 : cl a p<1 := cl_lt_one ha haS
    (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))
    (by rw [haTop]; exact ENNReal.coe_lt_top)
  have hcq1 : cl b q<1 := cl_lt_one hb hbS
    (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))
    (by rw [hbTop]; exact ENNReal.coe_lt_top)
  obtain ⟨i,A,B,hAv,hBv,hSeg,-,-,hP,hAvoid₁,hAvoid₂⟩ :=
    buffered_common_launch hK hKc hK0 hKfull hKs hU hKU hLd hLi hL0 hLp hLs hLH hLift
      (hReady _ hEA) (hReady _ hEB) hm₁ hm₂ hGround hField hTipA0 hTipB0
      (N4_1.trace_path_subset ha) (N4_1.trace_path_subset hb) hOpen (hTest _ hEA) (hTest _ hEB) hCode
      ⟨(cl_mem a p).1,hcp1⟩ ⟨(cl_mem b q).1,hcq1⟩ hAret hBret
  exact half_agreement hAv hBv ha hb haW hbW ha0 hb0 haTop hbTop haS hbS hSeg hLd.continuousOn hLi hP
    hAvoid₁ hAvoid₂ hEnds

/-- `start_extends` in the half plane. -/
theorem half_start_extends {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    {w₁ w₂ : Word} {h₁ h₂ : HField} {C : Set (Word × (Curve × HField))}
    (hEA : (w₁,(a.path,h₁))∈C) (hEB : (w₂,(b.path,h₂))∈C)
    (hOpen : openingWord w₁=openingWord w₂)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p∈C,p.1.ready)
    (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0:ℂ)∈U)
    {L : ℂ→ℂ} (hLd : DifferentiableOn ℂ L U) (hLi : InjOn L U)
    (hL0 : L 0=0) (hLp : 0<deriv L 0) (hLs : ∀ z∈U,L (conj z)=conj (L z))
    (hLH : MapsTo L (U∩H) H)
    {μ : ℂ→ℝ} (hLift : Lift (U∩H) L μ)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ x : ℝ,(x:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (x:ℂ)) (𝓝 0))
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V L μ (chi k) h₂)
    : ∃ p' q' : ℝ≥0,0<p' ∧ 0<q' ∧ a.track p'⊆U ∧ L (a.η p')=b.η q' ∧ L '' a.track p'=b.track q' := by
  have hA00 : a.η 0=0 := ha.1.1
  have hB00 : b.η 0=0 := hb.1.1
  have htr (c : Stage) (hc : c.η 0=0) : c.track 0⊆{(0:ℂ)} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show x=0 from le_antisymm hx.2 hx.1,hc]
    rfl
  have h0H : (0:ℂ)∈U∩Hbar := ⟨h0U,by simp [Hbar]⟩
  have hKc : IsPreconnected ({(0:ℂ)}ᶜ) := by
    have : IsPathConnected ({(0:ℂ)}ᶜ) :=
      isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
    exact this.isConnected.isPreconnected
  refine half_launch_extends (k := k) (a := a) (b := b) ha hb haW hbW ha0 hb0 haTop hbTop haS hbS hEA hEB hOpen
    hReady hTest hCode (K := {(0:ℂ)}) (U := U) isCompact_singleton isPreconnected_singleton rfl hKc
    (by rintro z rfl; simp) hU (singleton_subset_iff.2 h0U) hLd hLi hL0 hLp hLs hLH hLift
    (fun y _ hy => ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    (fun y _ hy => by
      rw [image_singleton,hL0] at hy
      exact ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    hGround hField (p := 0) (q := 0) (htr a hA00) (by rw [image_singleton,hL0]; exact htr b hB00)
    ?_
  rw [hA00,hB00,hL0]

/-- `root_extend` in the half plane, in the coordinate of the restart. -/
theorem half_root_extend {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    {w₁ w₂ : Word} {h₁ h₂ : HField} {C : Set (Word × (Curve × HField))}
    (hCarrierA : (w₁,(a,h₁))∈restartCarrier k C) (hEB : (w₂,(b.path,h₂))∈C)
    {s : Side} {r : ℝ} {t : ℝ≥0} (hLand : a.landingEnd w₁ s r t) (ht0 : 0<t)
    (hOpen : openingWord (a.reword w₁ t)=openingWord w₂)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p∈C,p.1.ready)
    (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {U : Set ℂ} (hU : IsOpen U) (h0U : (0:ℂ)∈U)
    {L : ℂ→ℂ} (hLd : DifferentiableOn ℂ L U) (hLi : InjOn L U)
    (hL0 : L 0=0) (hLp : 0<deriv L 0) (hLs : ∀ z∈U,L (conj z)=conj (L z))
    (hLH : MapsTo L (U∩H) H)
    {μ : ℂ→ℝ} (hLift : Lift (U∩H) L μ)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ x : ℝ,(x:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (x:ℂ)) (𝓝 0))
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V (a.active k h₁ t)=coordField V L μ (chi k) h₂)
    : ∃ p' q' : ℝ≥0,0<p' ∧ 0<q' ∧ (futureStage a t).track p'⊆U ∧
      L ((futureStage a t).η p')=b.η q' ∧ L '' (futureStage a t).track p'=b.track q' ∧
      ∀ x : ℝ≥0,a.zipChart t (pt ((futureStage a t).η x))=pt (a.η (t+x)) := by
  obtain ⟨ha',haTop',haW',ha0',haS',hTipA,-,hEA⟩ := restart_geometry hCarrierA haTop haS hLand
  obtain ⟨p',q',h1,h2,h3,h4,h5⟩ := half_start_extends (k := k) (a := futureStage a t) (b := b) ha' hb haW' hbW
    ha0' hb0 haTop' hbTop haS' hbS hEA hEB hOpen hReady hTest hCode hU h0U hLd hLi hL0 hLp hLs hLH hLift hGround hField
  exact ⟨p',q',h1,h2,h3,h4,h5,hTipA⟩

/-- **`actual_stopped_arc_extend` in the half plane.**  Before the real point `a(x)` there is a time `t` from which the two
curves correspond under `T`, up to a time beyond `P`. -/
theorem half_stopped_arc_extend {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    {h₁ h₂ : HField} {C : Set (Word × (Curve × HField))}
    (hCarrierA : (w₁,(a,h₁))∈restartCarrier k C)
    (hCarrierB : (w₂,(b,h₂))∈restartCarrier k C)
    (hForceA : (w₁,a)∈forceCarrier) (hForceB : (w₂,b)∈forceCarrier)
    {O : Set ℂ} (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,(T z).im=0 ↔ z.im=0)
    (hOrd : StrictMonoOn (fun z : ℝ=>(T z).re) (ofReal ⁻¹' O))
    (hTside : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray → (T z).re∈s.ray)
    {θ : ℂ→ℝ} (hθ : Lift O T θ) (hθR : ∀ v : ℝ,(v:ℂ)∈O → θ v=0)
    (hField : let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V T θ (chi k) h₂)
    (hNoMark : ∀ z : ℝ,(z:ℂ)∈O → z≠0 → z∉w₁.marks ∧ (T z).re∉w₂.marks)
    (hCumulative : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray →
      w₁.cum s |z|=w₂.cum s |(T z).re|)
    (hLocal : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray →
      ∃ B : Set ℂ,IsOpen B ∧ (z:ℂ)∈B ∧ B⊆O ∧
        ∀ y : ℝ,(y:ℂ)∈B → y∈s.ray ∧ y∉w₁.marks ∧ w₁.cum s |y|=w₁.cum s |z|)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p∈C,p.1.ready)
    (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {P0 P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc P0 P)) (hφm : MapsTo φ (Icc P0 P) (Icc (φ P0) Q))
    (hφs : SurjOn φ (Icc P0 P) (Icc (φ P0) Q)) (hφP : φ P=Q)
    (hOutA : ∀ τ∈Icc 0 P0,a.η τ∉O)
    (hOutB : ∀ τ∈Icc 0 (φ P0),b.η τ∉T '' O)
    (hRet : ∀ τ∈Ioc P0 P,a.η τ∈O)
    (hMatch : ∀ τ∈Ioc P0 P,T (a.η τ)=b.η (φ τ))
    {x : ℝ≥0} (hx : x∈Ioc P0 P) (hxReal : (a.η x).im=0)
    (hxLast : ∀ τ∈Ioc x P,(a.η τ).im≠0) :
    ∃ t v w : ℝ≥0,t∈Ioc P0 P ∧ t≤x ∧ P<t+v ∧ Q<φ t+w ∧ T (a.η (t+v))=b.η (φ t+w) ∧
      T '' (a.η '' Icc t (t+v))=b.η '' Icc (φ t) (φ t+w) := by
  have hxL : (x:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hx0 : 0<x := lt_of_le_of_lt (by positivity) hx.1
  obtain ⟨s,hxRec⟩ := haS.2.1 x hx0 hxL hxReal
  have hxR : a.η x=((a.η x).re:ℂ) := Complex.ext rfl (by simp [hxReal])
  have hxO : ((a.η x).re:ℂ)∈O := hxR ▸ hRet x hx
  obtain ⟨B,hBo,hBx,hBO,hBank⟩ := hLocal _ hxO s hxRec.2.1
  obtain ⟨t,ht,d,R,hd,hR,htLand,hOld,hSpan,hRealBound,hClear,hRO⟩ :=
    exists_near_landing_ball ha haW ha0 haTop haS hx0 hx.2 hxReal hxLast hBo
      (hxR.symm ▸ hBx) hBO hBank
  have htO : a.η t∈O := hRO (by
    rw [mem_closedBall,dist_eq_norm]; exact hOld t ⟨le_rfl,ht.2⟩)
  have hP0t : P0<t := by
    by_contra! h
    exact hOutA t ⟨by positivity,h⟩ htO
  let u := φ t
  have htI : t∈Icc P0 P := ⟨hP0t.le,ht.2.trans hx.2⟩
  have htJ : t∈Ioc P0 P := ⟨hP0t,htI.2⟩
  have hP0I : P0∈Icc P0 P := ⟨le_rfl,hP0t.le.trans htI.2⟩
  have hP0u : φ P0<u := hφ hP0I htI hP0t
  have hu0 : 0<u := lt_of_le_of_lt (by positivity) hP0u
  have huL : (u:ℝ≥0∞)<b.life := by rw [hbTop]; exact ENNReal.coe_lt_top
  have htL : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hReal (τ : ℝ≥0) (hτ : τ∈Ioc P0 P) :
      (a.η τ).im=0 ↔ (b.η (φ τ)).im=0 := by rw [←hMatch τ hτ]; exact (hTR _ (hRet τ hτ)).symm
  have htReal := htLand.2.1.1
  have htR : a.η t=((a.η t).re:ℂ) := Complex.ext rfl (by simp [htReal])
  have htRO : ((a.η t).re:ℂ)∈O := htR ▸ htO
  have huReal := (hReal t htJ).mp htReal
  have hTip : T ((a.η t).re:ℂ)=((b.η u).re:ℂ) := by
    rw [←htR,hMatch t htJ]
    exact Complex.ext rfl (by simp [huReal])
  have huBank : (b.η u).re∈s.ray := by
    have hh := hTside _ htRO s htLand.2.1.2.1
    rwa [hTip,ofReal_re] at hh
  have htNe : (a.η t).re≠0 := by
    intro hz
    have h := htLand.2.1.2.1
    simp [Side.ray,hz] at h
  have huMark := (hNoMark _ htRO htNe).2
  rw [hTip,ofReal_re] at huMark
  have huCum := hCumulative _ htRO s htLand.2.1.2.1
  rw [hTip,ofReal_re,htLand.2.2.2.1] at huCum
  have huLand := matched_landing_local hbS hbTop hφ hφm hφs hReal htJ htLand huBank huMark huCum.symm
  let a' := futureStage a t
  let b' := futureStage b u
  obtain ⟨ha',haTop',haW',ha0',haS',hTipA,hFutureA,hEA⟩ := restart_geometry hCarrierA haTop haS htLand
  obtain ⟨hb',hbTop',hbW',hb0',hbS',hTipB,hFutureB,hEB⟩ := restart_geometry hCarrierB hbTop hbS huLand
  have hReadyA := hReady _ hEA
  have hReadyB := hReady _ hEB
  have hOpen := landing_opening_pair hw₁.1 hw₂.1 ha hb hForceA hForceB haTop hbTop htLand huLand
  let p' := P-t
  let q' := Q-u
  let x' := x-t
  have htx : t≤x := ht.2
  have hq₀ : x'≤p' := tsub_le_tsub_right hx.2 _
  have hShift (v : ℝ≥0) (hv : v≤p') : t+v≤P := by
    rw [add_comm]
    exact (le_tsub_iff_right htI.2).mp hv
  have hShiftX : t+x'=x := add_tsub_cancel_of_le htx
  have hOld' (v : ℝ≥0) (hv : v∈Icc 0 x') : ‖a.η (t+v)-a.η x‖≤R := by
    apply hOld
    refine ⟨le_add_of_nonneg_right hv.1,?_⟩
    rw [add_comm]
    exact (le_tsub_iff_right htx).mp hv.2
  have hSpan' (v : ℝ≥0) (hv : v∈Ioc 0 p') (hreal : (a.η (t+v)).im=0) :
      (a.η (t+v)).re∈s.ray ∧ s.sign*((a.η (t+v)).re-(a.η t).re)≤d :=
    hSpan (t+v) ⟨lt_add_of_pos_right _ hv.1,hShift v hv.2⟩ hreal
  have hAfter' (v : ℝ≥0) (hv : v∈Ioc x' p') : (a.η (t+v)).im≠0 :=
    hxLast (t+v) ⟨hShiftX ▸ add_lt_add_right hv.1 t,hShift v hv.2⟩
  obtain ⟨K,hK,hKc,hKfull,hKs,hK0,hKRet,hKO,hMarkA,hForward⟩ :=
    retained_restart_piece ha ha' haW ha0 haTop haTop' haS haS' hForceA hq₀ ht.1
      htLand.2.1 hTipA hReadyA.1 hd hSpan' hClear (by rw [hShiftX]; exact hxReal) hAfter'
      hOld' hRealBound hRO (fun v hv=>hRet _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩)
  have hTipA0 : a'.path.start=pt 0 := by
    have hL := clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top)
    have hc0 : cl a' 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change a'.path.run 0=pt 0
    rw [←hc0,run_cl_eq ha' hL,ha'.1.1]
  have hTipB0 : b'.path.start=pt 0 := by
    have hL := clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top)
    have hc0 : cl b' 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change b'.path.run 0=pt 0
    rw [←hc0,run_cl_eq hb' hL,hb'.1.1]
  have hAFin : a'.path.finish=pole := by rw [finish_eq_endpoint ha',Stage.endPoint,if_pos haTop']
  have hBFin : b'.path.finish=pole := by rw [finish_eq_endpoint hb',Stage.endPoint,if_pos hbTop']
  have ha'N : ¬a'.path.trace.Subsingleton := fun h=>
    OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ a'.path.trace from ⟨0,unitInterval.zero_mem,hTipA0⟩)
      (show pole ∈ a'.path.trace from ⟨1,unitInterval.one_mem,hAFin⟩))
  have hb'N : ¬b'.path.trace.Subsingleton := fun h=>
    OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ b'.path.trace from ⟨0,unitInterval.zero_mem,hTipB0⟩)
      (show pole ∈ b'.path.trace from ⟨1,unitInterval.one_mem,hBFin⟩))
  have ha'Simple : a'.path.Simple := (N4_5I.path_good ha' haS' haTop').1
  have hb'Simple : b'.path.Simple := (N4_5I.path_good hb' hbS' hbTop').1
  have hUp : ∀ τ∈Ioc P0 t,τ∈Ioc P0 P := fun τ hτ=>⟨hτ.1,hτ.2.trans htI.2⟩
  have hEqTrack : T '' (a.track t∩O)=b.track u∩T '' O := by
    ext z
    constructor
    · rintro ⟨_,⟨⟨τ,hτ,rfl⟩,hwO⟩,rfl⟩
      have h0 : P0<τ := by
        by_contra! h
        exact hOutA τ ⟨hτ.1,h⟩ hwO
      have hτP := hUp τ ⟨h0,hτ.2⟩
      refine ⟨⟨φ τ,⟨by positivity,?_⟩,(hMatch τ hτP).symm⟩,⟨_,hwO,rfl⟩⟩
      exact hφ.monotoneOn (Ioc_subset_Icc_self hτP) htI hτ.2
    · rintro ⟨⟨σ,hσ,rfl⟩,hzO⟩
      have h0 : φ P0<σ := by
        by_contra! h
        exact hOutB σ ⟨hσ.1,h⟩ hzO
      obtain ⟨τ,hτ,he⟩ := hφs ⟨h0.le,hσ.2.trans (hφm htI).2⟩
      have hτ0 : P0<τ := by
        refine lt_of_le_of_ne hτ.1 ?_
        rintro rfl
        exact absurd (he ▸ h0) (lt_irrefl _)
      have hτt : τ≤t := by
        by_contra! h
        exact hσ.2.not_gt (he ▸ hφ htI hτ h)
      refine ⟨a.η τ,⟨⟨τ,⟨by positivity,hτt⟩,rfl⟩,hRet τ ⟨hτ0,hτ.2⟩⟩,?_⟩
      rw [hMatch τ ⟨hτ0,hτ.2⟩,he]
  have hNear : ∀ᶠ z : ℝ in 𝓝[{z | s.sign*(a.η t).re<s.sign*z}] (a.η t).re,
      (z:ℂ)∈O ∧ s.sign*(b.η u).re<s.sign*(T z).re := by
    have hnear : ∀ᶠ z : ℝ in 𝓝 ((a.η t).re),(z:ℂ)∈O :=
      continuous_ofReal.continuousAt.tendsto (hO.mem_nhds htRO)
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with z hz hzO
    refine ⟨hzO,?_⟩
    rw [←show (T ((a.η t).re:ℂ)).re=(b.η u).re by rw [hTip,ofReal_re]]
    cases s
    · have h : z<(a.η t).re := by simpa [Side.sign] using hz
      simpa [Side.sign] using hOrd hzO htRO h
    · have h : (a.η t).re<z := by simpa [Side.sign] using hz
      simpa [Side.sign] using hOrd htRO hzO h
  obtain ⟨U,L,μ,hU,hUs,hKU,hLd,hLi,hL0,hLp,hLs,hLH,hLbar,hUZ,hClosed,hLift,hGround,hActive⟩ :=
    grounded_stopped_window_local ha hb haW ha0 hbW hb0 ht.1 hu0 htL huL
      htLand.2.1 huLand.2.1 hK hKc hK0 hKfull hKs hO hTd hTi hTH (fun z hz=>(hTR z hz).2)
      htO hEqTrack hKO hTip hNear hθ hθR hField
  let ψ := fun v : ℝ≥0=>φ (t+v)-u
  have htv (v : ℝ≥0) (hv : v≤p') : t+v∈Icc P0 P := ⟨hP0t.le.trans le_self_add,hShift v hv⟩
  have huψ (v : ℝ≥0) (hv : v≤p') : u≤φ (t+v) := hφ.monotoneOn htI (htv v hv) le_self_add
  have hψBack : ∀ v∈Icc 0 p',u+ψ v=φ (t+v) := fun v hv=>add_tsub_cancel_of_le (huψ v hv.2)
  have hψm : MapsTo ψ (Icc 0 p') (Icc 0 q') := fun v hv=>
    ⟨by positivity,tsub_le_tsub_right (hφm (htv v hv.2)).2 u⟩
  have hψs : SurjOn ψ (Icc 0 p') (Icc 0 q') := by
    intro w hw
    have huQ : u≤Q := (hφm htI).2
    have hwQ : u+w≤Q := by
      rw [add_comm]; exact (le_tsub_iff_right huQ).1 hw.2
    obtain ⟨τ,hτ,he⟩ := hφs (show u+w∈Icc (φ P0) Q from ⟨hP0u.le.trans le_self_add,hwQ⟩)
    have htτ : t≤τ := by
      by_contra! h
      exact (le_self_add : u≤u+w).not_gt (he ▸ hφ hτ htI h)
    refine ⟨τ-t,⟨by positivity,tsub_le_tsub_right hτ.2 _⟩,?_⟩
    change φ (t+(τ-t))-u=w
    rw [add_tsub_cancel_of_le htτ,he,add_tsub_cancel_left]
  have hψ0 : ψ 0=0 := by change φ (t+0)-u=0; rw [add_zero]; exact tsub_self _
  have hψPos : ∀ v∈Ioc 0 p',0<ψ v := fun v hv=>
    tsub_pos_of_lt (hφ htI (htv v hv.2) (lt_add_of_pos_right _ hv.1))
  have hMatch' (v : ℝ≥0) (hv : v∈Icc 0 p') : T (a.η (t+v))=b.η (u+ψ v) := by
    rw [hψBack v hv]
    exact hMatch _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩
  have hAhead (v : ℝ) (hvO : (v:ℂ)∈O) (hv : s.sign*(a.η t).re<s.sign*v) :
      s.sign*(b.η u).re<s.sign*(T v).re := by
    rw [←show (T ((a.η t).re:ℂ)).re=(b.η u).re by rw [hTip,ofReal_re]]
    cases s
    · have hh : v<(a.η t).re := by simpa [Side.sign] using hv
      simpa [Side.sign] using hOrd hvO htRO hh
    · have hh : (a.η t).re<v := by simpa [Side.sign] using hv
      simpa [Side.sign] using hOrd htRO hvO hh
  have hAlive (v : ℝ≥0) (hv : v∈Ioc 0 p') (hreal : (a'.η v).im=0) :
      (b.η (u+ψ v)).im=0 ∧
      ∃ f,QuantumZipper.IsForwardSol b.toDrive.realDriver (b.η (u+ψ v)) u f := by
    have hrealA := (restart_real_iff ha ha' haW ha0 haTop haS ht.1 hTipA haTop' hv.1).mp hreal
    obtain ⟨s',hRec⟩ := haS.2.1 (t+v) (hv.1.trans_le le_add_self) (by rw [haTop]; exact ENNReal.coe_lt_top) hrealA
    have hside := (hSpan' v hv hrealA).1
    have he : s'=s := by
      have hh := hRec.2.1
      cases s <;> cases s' <;> simp [Side.sign,Side.ray] at hh hside ⊢ <;> linarith
    subst s'
    have hrec := hRec.2.2 t (lt_add_of_pos_right _ hv.1) htReal
    have hAreal : a.η (t+v)=((a.η (t+v)).re:ℂ) := Complex.ext rfl (by simp [hrealA])
    have hAO : ((a.η (t+v)).re:ℂ)∈O := hAreal ▸ hRet _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩
    have hrealB : (b.η (u+ψ v)).im=0 := by
      rw [←hMatch' v ⟨hv.1.le,hv.2⟩,hAreal]
      exact (hTR _ hAO).2 (ofReal_im _)
    obtain ⟨f,hflim,hf⟩ := forward_access hb hbW hb0 hu0 huL huLand.2.1
    have hh := hAhead _ hAO hrec
    rw [←hAreal,hMatch' v ⟨hv.1.le,hv.2⟩] at hh
    have hrealB' : b.η (u+ψ v)=((b.η (u+ψ v)).re:ℂ) := Complex.ext rfl (by simp [hrealB])
    exact ⟨hrealB,hrealB'.symm ▸ (hf _ hh).2.2.1⟩
  obtain ⟨hEqTips,hRetB⟩ := restart_retained_pair ha hb ha' hb' haW ha0 hbW hb0
    haTop hbTop haTop' hbTop' haS hbS ht.1 hu0 hTipA hTipB hKU hL0 hLs hLH hClosed
    hψm hψs hψ0 hψPos hKRet hMatch' hAlive
  have hMarkB : ∀ y∈(b.reword w₂ u).marks,(y:ℂ)∈L '' K → y=0 := by
    apply stopped_image_marks_clear hb hbW hb0 hbTop hForceB hu0 huLand.2.1 hReadyB.1 hKU hUs hLi hL0 hLs hClosed
    intro y hy hy0
    obtain ⟨v,hv,he,hvPos⟩ := hForward y hy
    let z := (a.η t).re+s.sign*v
    have hzO : (z:ℂ)∈O := he ▸ hKO ⟨hy,by simp [Hbar]⟩
    have hzSide := (hClear v ⟨hvPos hy0,hv.2⟩).1
    have hzNe : z≠0 := fun h=>by simp [z,h,Side.ray] at hzSide
    have hsign : s.sign*z>s.sign*(a.η t).re := by
      dsimp [z]; rw [mul_add,←mul_assoc,show s.sign*s.sign=1 by cases s <;> norm_num [Side.sign],one_mul]
      linarith [hvPos hy0]
    have hyT : T z=((T z).re:ℂ) := Complex.ext rfl (by simp [(hTR _ hzO).2 (ofReal_im z)])
    refine ⟨(T z).re,?_,hAhead z hzO hsign,(hNoMark _ hzO hzNe).2⟩
    rw [he]
    exact hyT
  have hAret : (a'.path.part 0 (cl a' p')).trace⊆pt '' K := by
    rw [capacity_prefix_trace ha' haW' ha0' haTop' haS']
    exact image_mono hKRet
  have hBret : (b'.path.part 0 (cl b' q')).trace⊆pt '' (L '' K) := by
    rw [capacity_prefix_trace hb' hbW' hb0' hbTop' hbS']
    exact image_mono hRetB
  obtain ⟨i,A,B,hAv,hBv,hSeg,-,-,hP,hAvoid₁,hAvoid₂⟩ :=
    buffered_common_launch hK hKc hK0 hKfull hKs hU hKU hLd hLi hL0 hLp hLs hLH hLift
      hReadyA hReadyB hMarkA hMarkB hGround hActive hTipA0 hTipB0
      (N4_1.trace_path_subset ha') (N4_1.trace_path_subset hb') hOpen (hTest _ hEA) (hTest _ hEB) hCode
      ⟨(cl_mem a' p').1,cl_lt_one ha' haS' (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))
        (by rw [haTop']; exact ENNReal.coe_lt_top)⟩
      ⟨(cl_mem b' q').1,cl_lt_one hb' hbS' (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))
        (by rw [hbTop']; exact ENNReal.coe_lt_top)⟩ hAret hBret
  obtain ⟨v,w,hpv,hqw,hvU,hEndv,hImg⟩ := half_agreement hAv hBv ha' hb' haW' hbW' ha0' hb0' haTop' hbTop'
    haS' hbS' hSeg hLd.continuousOn hLi hP hAvoid₁ hAvoid₂ (p := p') (q := q') (by
      have htp : t+p'=P := add_tsub_cancel_of_le htI.2
      have huq : u+q'=Q := add_tsub_cancel_of_le (hφm htI).2
      have hPm : P∈Ioc P0 P := ⟨hP0t.trans_le htI.2,le_rfl⟩
      have h := hEqTips p' ⟨by positivity,le_rfl⟩
      have e : ψ p'=q' := by
        change φ (t+p')-u=Q-u
        rw [htp,hφP]
      rwa [e] at h)
  have htp : t+p'=P := add_tsub_cancel_of_le htI.2
  have huq : u+q'=Q := add_tsub_cancel_of_le (hφm htI).2
  have haZ := zipComplex_geom ha haW ha0 ht.1 htL
  have hbZ := zipComplex_geom hb hbW hb0 hu0 huL
  have hA (z : ℝ≥0) : zipComplex a t (a'.η z)=a.η (t+z) :=
    OnePoint.coe_injective ((haZ.2.1 _ (ha'.2.1 z (by rw [haTop']; exact le_top))).trans (hTipA z))
  have hB (z : ℝ≥0) : zipComplex b u (b'.η z)=b.η (u+z) :=
    OnePoint.coe_injective ((hbZ.2.1 _ (hb'.2.1 z (by rw [hbTop']; exact le_top))).trans (hTipB z))
  have hStep (z : ℝ≥0) (hz : z∈Icc 0 v) (σ : ℝ≥0) (hσ : b'.η σ=L (a'.η z)) : b.η (u+σ)=T (a.η (t+z)) := by
    have hzU : a'.η z∈U∩Hbar := ⟨hvU ⟨z,hz,rfl⟩,ha'.2.1 z (by rw [haTop']; exact le_top)⟩
    have h := hClosed hzU
    change zipComplex b u (L (a'.η z))=T (zipComplex a t (a'.η z)) at h
    rwa [←hσ,hB,hA] at h
  have hFor : ∀ z∈Icc 0 v,∃ σ∈Icc 0 w,b'.η σ=L (a'.η z) := by
    intro z hz
    have h : L (a'.η z)∈b'.track w := hImg ▸ mem_image_of_mem L (mem_image_of_mem _ hz)
    exact h
  refine ⟨t,v,w,⟨hP0t,htI.2⟩,ht.2,htp ▸ add_lt_add_right hpv t,huq ▸ add_lt_add_right hqw u,?_,?_⟩
  · have h := hEndv
    exact (hStep v ⟨by positivity,le_rfl⟩ w h.symm).symm
  · ext y
    constructor
    · rintro ⟨_,⟨τ,hτ,rfl⟩,rfl⟩
      have hz : τ-t∈Icc 0 v := ⟨by positivity,tsub_le_iff_left.2 hτ.2⟩
      have hτt : t+(τ-t)=τ := add_tsub_cancel_of_le hτ.1
      obtain ⟨σ,hσ,he⟩ := hFor _ hz
      exact ⟨u+σ,⟨le_self_add,add_le_add_right hσ.2 u⟩,by rw [hStep _ hz σ he,hτt]⟩
    · rintro ⟨τ,hτ,rfl⟩
      change u≤τ ∧ τ≤u+w at hτ
      have hz : τ-u∈Icc 0 w := ⟨by positivity,tsub_le_iff_left.2 hτ.2⟩
      have hτu : u+(τ-u)=τ := add_tsub_cancel_of_le hτ.1
      have h : b'.η (τ-u)∈L '' a'.track v := hImg.symm ▸ mem_image_of_mem _ hz
      obtain ⟨_,⟨z,hz',rfl⟩,he⟩ := h
      refine ⟨a.η (t+z),⟨t+z,⟨le_self_add,add_le_add_right hz'.2 t⟩,rfl⟩,?_⟩
      rw [←hStep z hz' _ he.symm,hτu]

end IGBlueprint.Lib.N79_1
