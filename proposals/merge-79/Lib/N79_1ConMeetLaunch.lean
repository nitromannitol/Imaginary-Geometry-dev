import IGBlueprint.Lib.N79_1ConMeetExt

/-!
# Node 79.1: two stopped samples at one launch go on together

The last step of `actual_stopped_arc_extend` as a statement of its own, and its form in which the first
sample is restarted at a landing end and the second one is at its root.
-/

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N79_1
open IGBlueprint.Lib.N62_4 InteractingSLE
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar fwdMap fwdHull)

/-- The start of a whole generated curve, and it is not one point. -/
theorem stage_path_ends {c : Stage} (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0=0)
    (hcTop : c.life=⊤) : c.path.start=pt 0 ∧ ¬c.path.trace.Subsingleton ∧ cl c 0=0 := by
  have hL := clock_raw_pos_alive hc hcW hc0 (show 0<c.life by rw [hcTop]; exact ENNReal.zero_lt_top)
  have h0 : cl c 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
  have hS : c.path.run 0=pt 0 := by rw [←h0,run_cl_eq hc hL,hc.1.1]
  have hF : c.path.finish=pole := by rw [finish_eq_endpoint hc,Stage.endPoint,if_pos hcTop]
  exact ⟨hS,fun h=>OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ c.path.trace from ⟨0,unitInterval.zero_mem,hS⟩)
    (show pole ∈ c.path.trace from ⟨1,unitInterval.one_mem,hF⟩)),h0⟩

/-- **Two samples with one launch go on together.**  The retained arcs `a[0,p]`, `b[0,q]` lie in a hull `K`
and its image under the transition map, and their ends have one physical point. -/
theorem launch_extends {k : ℝ} {a b : Stage}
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
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hA : a.path.trace⊆K₁) (hB : b.path.trace⊆K₂)
    (hFc : ContinuousOn F K₁) (hFi : InjOn F a.path.trace)
    (hGc : ContinuousOn G' K₂) (hGi : InjOn G' b.path.trace)
    (hPhysical : ∀ z∈U∩Hbar,pt z∈K₁ ∧ pt (L z)∈K₂ ∧ F (pt z)=G' (pt (L z)))
    (hEnds : F (pt (a.η p))=G' (pt (b.η q))) :
    ∃ p' q' : ℝ≥0,p<p' ∧ q<q' ∧ F (pt (a.η p'))=G' (pt (b.η q')) ∧
      (a.path.part 0 (cl a p')).map F=(b.path.part 0 (cl b q')).map G' := by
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
  have hCompA : ContinuousOn F a.path.trace := hFc.mono hA
  have hInjA : InjOn F a.path.trace := hFi
  have hCompB : ContinuousOn G' b.path.trace := hGc.mono hB
  have hInjB : InjOn G' b.path.trace := hGi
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
  have hAmap : MapsTo A.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₁ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he]
    exact (hPhysical v hv).1
  have hBmap : MapsTo B.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₂ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he']
    exact (hPhysical v hv).2.1
  have hEq : EqOn (F ∘ A.embed) (G' ∘ B.embed)
      (closure (onSphere (diskRadiiNest i).outer.inside)) := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    change F (A.embed z)=G' (B.embed z)
    rw [he,he']
    exact (hPhysical v hv).2.2
  obtain ⟨b₁,e₁,hb₁,hb1,he₁,he1,hCurve⟩ := launch_agreement_extends (diskRadiiNest_valid i) hAv hBv
    hTipA0 hTipB0 (N4_1.trace_path_subset ha) (N4_1.trace_path_subset hb) hSeg hcp1 hcq1
    hAvoid₁ hAvoid₂ hK₁ hK₂ hFc hGc hAmap hBmap hEq
  obtain ⟨hSm,-,-,hS0,-,hSrun,hSpart⟩ := N5_4.mapped_prefix_clock (c := a.path) (F := F)
    (N4_1.isCompact_trace _) subset_rfl hCompA hInjA haN
  obtain ⟨hTm,-,hTs,hT0,-,hTrun,hTpart⟩ := N5_4.mapped_prefix_clock (c := b.path) (F := G')
    (N4_1.isCompact_trace _) subset_rfl hCompB hInjB hbN
  have hXs := mapped_simple_on_trace haSimple hCompA hInjA
  have hYs := mapped_simple_on_trace hbSimple hCompB hInjB
  set X := a.path.map (F) with hX
  set Y := b.path.map (G') with hY
  generalize hSA : (N4_3Rep.Phi (N17_2Chart.comp (F) a.path.rep hCompA
    (fun u => N17_2Chart.rep_mem_trace a.path u))) = SA at *
  generalize hSB : (N4_3Rep.Phi (N17_2Chart.comp (G') b.path.rep hCompB
    (fun u => N17_2Chart.rep_mem_trace b.path u))) = SB at *
  have hcp0 : 0≤cl a p := (cl_mem a p).1
  obtain ⟨v,-,hvc,-⟩ := exists_alive_time_of_run ha haW ha0
    (show 0<a.life by rw [haTop]; exact ENNReal.zero_lt_top)
    (show (cl a p+b₁)/2∈Ico (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have hpv : p<v := by
    by_contra! h
    have := cl_mono a h
    linarith
  have hvb : cl a v<b₁ := by rw [hvc]; linarith
  have hpvc : cl a p<cl a v := by rw [hvc]; linarith
  let β : unitInterval := ⟨b₁,(hcp0.trans_lt hb₁).le,hb1⟩
  let ε : unitInterval := ⟨e₁,((cl_mem b q).1.trans_lt he₁).le,he1⟩
  let sv : unitInterval := ⟨cl a v,cl_mem a v⟩
  let sp : unitInterval := ⟨cl a p,cl_mem a p⟩
  let sq : unitInterval := ⟨cl b q,cl_mem b q⟩
  have hXY : X.part 0 (SA β)=Y.part 0 (SB ε) := by
    rw [←hSpart β,←hTpart ε]; exact hCurve
  have hα0 : (0:ℝ)<SA β := by
    have h := hSm (show (0:unitInterval)<β from hcp0.trans_lt hb₁)
    rw [hS0] at h; exact h
  have hcut (γ : unitInterval) (hγ : (γ:ℝ)≤SA β) :
      ∃ δ : unitInterval,(δ:ℝ)=SB ε*(γ/SA β) ∧ X.part 0 γ=Y.part 0 δ := by
    have hr : (γ:ℝ)/SA β∈unitInterval :=
      ⟨div_nonneg γ.2.1 hα0.le,(div_le_one hα0).2 hγ⟩
    refine ⟨⟨_,unitInterval.mul_mem (SB ε).2 hr⟩,rfl,?_⟩
    have h := congrArg (fun c : Curve=>c.part 0 ((γ:ℝ)/SA β)) hXY
    rw [N1_1.part_part X (SA β).2 hr,N1_1.part_part Y (SB ε).2 hr,
      mul_div_cancel₀ _ hα0.ne'] at h
    exact h
  have hsvβ : (SA sv:ℝ)≤SA β := hSm.monotone (show sv≤β from hvb.le)
  have hspsv : (SA sp:ℝ)<SA sv := hSm (show sp<sv from hpvc)
  obtain ⟨δ,hδ,hδc⟩ := hcut (SA sv) hsvβ
  obtain ⟨δ0,hδ0,hδ0c⟩ := hcut (SA sp) (hspsv.le.trans hsvβ)
  have hfin (γ δ : unitInterval) (h : X.part 0 γ=Y.part 0 δ) : X.run γ=Y.run δ := by
    have h' := congrArg Curve.finish h
    rwa [N1_1J.part_finish,N1_1J.part_finish] at h'
  have hrunA (x : ℝ≥0) : X.run (SA ⟨cl a x,cl_mem a x⟩)=F (pt (a.η x)) := by
    rw [hSrun]
    change F (a.path.run (cl a x))=_
    rw [run_cl_eq ha (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))]
  have hrunB (x : ℝ≥0) : Y.run (SB ⟨cl b x,cl_mem b x⟩)=G' (pt (b.η x)) := by
    rw [hTrun]
    change G' (b.path.run (cl b x))=_
    rw [run_cl_eq hb (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))]
  have hfin (γ δ : unitInterval) (h : X.part 0 γ=Y.part 0 δ) : X.run γ=Y.run δ := by
    have h' := congrArg Curve.finish h
    rwa [N1_1J.part_finish,N1_1J.part_finish] at h'
  have hrunA (x : ℝ≥0) : X.run (SA ⟨cl a x,cl_mem a x⟩)=F (pt (a.η x)) := by
    rw [hSrun]
    change F (a.path.run (cl a x))=_
    rw [run_cl_eq ha (clock_raw_pos_alive ha haW ha0 (by rw [haTop]; exact ENNReal.zero_lt_top))]
  have hrunB (x : ℝ≥0) : Y.run (SB ⟨cl b x,cl_mem b x⟩)=G' (pt (b.η x)) := by
    rw [hTrun]
    change G' (b.path.run (cl b x))=_
    rw [run_cl_eq hb (clock_raw_pos_alive hb hbW hb0 (by rw [hbTop]; exact ENNReal.zero_lt_top))]
  have hδ0q : δ0=SB sq := by
    apply Subtype.ext
    apply hYs δ0.2 (SB sq).2
    rw [←hfin _ _ hδ0c,hrunA,hrunB,hEnds]
  have hε0 : (0:ℝ)<SB ε := by
    have h := hTm (show (0:unitInterval)<ε from (cl_mem b q).1.trans_lt he₁)
    rw [hT0] at h; exact h
  have hqδ : (SB sq:ℝ)<δ := by
    rw [←hδ0q,hδ0,hδ]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hspsv hα0) hε0
  have hδε : (δ:ℝ)≤SB ε := by
    rw [hδ]
    exact mul_le_of_le_one_right hε0.le ((div_le_one hα0).2 hsvβ)
  obtain ⟨σ,hσ⟩ := hTs δ
  have hσq : sq<σ := hTm.lt_iff_lt.mp (show SB sq<SB σ by rw [hσ]; exact hqδ)
  have hσε : σ≤ε := hTm.le_iff_le.mp (show SB σ≤SB ε by rw [hσ]; exact hδε)
  obtain ⟨w,-,hwc,-⟩ := exists_alive_time_of_run hb hbW hb0
    (show 0<b.life by rw [hbTop]; exact ENNReal.zero_lt_top)
    (show (σ:ℝ)∈Ico (0:ℝ) 1 from ⟨σ.2.1,by
      refine lt_of_le_of_ne σ.2.2 fun h=>?_
      have hε1 : (ε:ℝ)=1 := le_antisymm ε.2.2 (h ▸ hσε)
      have hσ1 : σ=ε := Subtype.ext (h.trans hε1.symm)
      have hr1 : (SA sv:ℝ)/SA β<1 := by
        rw [div_lt_one hα0]
        exact hSm (show sv<β from hvb)
      have : (δ:ℝ)<SB ε := by
        rw [hδ]
        exact mul_lt_of_lt_one_right hε0 hr1
      rw [←hσ,hσ1] at this
      exact lt_irrefl _ this⟩)
  have hσw : σ=⟨cl b w,cl_mem b w⟩ := Subtype.ext hwc.symm
  have hqw : q<w := by
    by_contra! h
    have h' : cl b w≤cl b q := cl_mono b h
    rw [hwc] at h'
    exact (not_lt.2 h') hσq
  have hEnd : F (pt (a.η v))=G' (pt (b.η w)) := by
    rw [←hrunA,←hrunB,←hσw,hσ]
    exact hfin _ _ hδc
  have hArc : (a.path.part 0 (cl a v)).map F=(b.path.part 0 (cl b w)).map G' := by
    have h1 := hSpart sv
    have h2 := hTpart σ
    rw [hσ,←hwc] at h2
    exact h1.trans (hδc.trans h2.symm)
  exact ⟨v,w,hpv,hqw,hEnd,hArc⟩

/-- **Two samples at their roots, with one transition map near `0`, begin together** (the launch with `K={0}`). -/
theorem start_extends {k : ℝ} {a b : Stage}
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
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hA : a.path.trace⊆K₁) (hB : b.path.trace⊆K₂)
    (hFc : ContinuousOn F K₁) (hFi : InjOn F a.path.trace)
    (hGc : ContinuousOn G' K₂) (hGi : InjOn G' b.path.trace)
    (hPhysical : ∀ z∈U∩Hbar,pt z∈K₁ ∧ pt (L z)∈K₂ ∧ F (pt z)=G' (pt (L z))) :
    ∃ p' q' : ℝ≥0,0<p' ∧ 0<q' ∧ F (pt (a.η p'))=G' (pt (b.η q')) ∧
      (a.path.part 0 (cl a p')).map F=(b.path.part 0 (cl b q')).map G' := by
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
  refine launch_extends (k := k) (a := a) (b := b) ha hb haW hbW ha0 hb0 haTop hbTop haS hbS hEA hEB hOpen
    hReady hTest hCode (K := {(0:ℂ)}) (U := U) isCompact_singleton isPreconnected_singleton rfl hKc
    (by rintro z rfl; simp) hU (singleton_subset_iff.2 h0U) hLd hLi hL0 hLp hLs hLH hLift
    (fun y _ hy => ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    (fun y _ hy => by
      rw [image_singleton,hL0] at hy
      exact ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    hGround hField (p := 0) (q := 0) (htr a hA00) (by rw [image_singleton,hL0]; exact htr b hB00)
    hK₁ hK₂ hA hB hFc hFi hGc hGi hPhysical ?_
  have h := (hPhysical 0 h0H).2.2
  rw [hL0] at h
  rwa [hA00,hB00]

/-- **A sample restarted at a landing end goes on with a sample at its root.**  `L` is the transition map in
the coordinate of the restart. -/
theorem root_extend {k : ℝ} {a b : Stage}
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
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hA : a.path.trace⊆K₁) (hB : b.path.trace⊆K₂)
    (hFc : ContinuousOn F K₁) (hFi : InjOn F K₁)
    (hGc : ContinuousOn G' K₂) (hGi : InjOn G' K₂)
    (hPhysical : ∀ z∈U∩Hbar,pt (zipComplex a t z)∈K₁ ∧ pt (L z)∈K₂ ∧
      F (pt (zipComplex a t z))=G' (pt (L z))) :
    ∃ p' q' : ℝ≥0,0<p' ∧ 0<q' ∧ F (pt (a.η (t+p')))=G' (pt (b.η q')) ∧
      (a.path.part (cl a t) (cl a (t+p'))).map F=(b.path.part (cl b 0) (cl b q')).map G' := by
  have htL : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  obtain ⟨ha',haTop',haW',ha0',haS',hTipA,hFutureA,hEA⟩ := restart_geometry hCarrierA haTop haS hLand
  set a' := futureStage a t with ha'def
  have haSimple : a.path.Simple := (N4_5I.path_good ha haS haTop).1
  have hbSimple : b.path.Simple := (N4_5I.path_good hb hbS hbTop).1
  have ha'Simple : a'.path.Simple := (N4_5I.path_good ha' haS' haTop').1
  obtain ⟨-,haN,-⟩ := stage_path_ends ha haW ha0 haTop
  obtain ⟨s₁,-,-,-,hCompA,hInjA,-,hZMapA⟩ :=
    restart_suffix_map ha ha' haW haW' ha0 ha0' haTop haTop' haS haSimple ha'Simple ht0
      hTipA hFutureA hK₁ hA hFc hFi haN
  have haZ := zipComplex_geom ha haW ha0 ht0 htL
  have hZChart := (N4_6PostPhys.zipChart_geom ha haW ha0 ht0 htL)
  obtain ⟨hAcomp,hAcont⟩ := compact_composed_window hK₁ hFc hZChart.1
  have hA0 : ∀ z : ℂ,z=0 → a'.η 0=z := fun z hz => by rw [hz]; exact ha'.1.1
  have hA00 : a'.η 0=0 := hA0 0 rfl
  have hB00 : b.η 0=0 := hb.1.1
  have hTip0 : a.zipChart t (pt 0)=pt (a.η t) := by
    have h := hTipA 0
    rwa [hA00,add_zero] at h
  have h0H : (0:ℂ)∈U∩Hbar := ⟨h0U,by simp [Hbar]⟩
  have hStart : F (pt (a.η t))=G' (pt (b.η 0)) := by
    have h := (hPhysical 0 h0H).2.2
    rw [haZ.2.1 0 h0H.2,hTip0,hL0] at h
    rwa [hB00]
  have htr (c : Stage) (hc : c.η 0=0) : c.track 0⊆{(0:ℂ)} := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show x=0 from le_antisymm hx.2 hx.1,hc]
    rfl
  have hPhys' (z : ℂ) (hz : z∈U∩Hbar) :
      pt z∈closure half∩(a.zipChart t)⁻¹' K₁ ∧ pt (L z)∈K₂ ∧ (F ∘ a.zipChart t) (pt z)=G' (pt (L z)) := by
    have hp := hPhysical z hz
    refine ⟨⟨N1_1.pt_mem_cl hz.2,?_⟩,hp.2.1,?_⟩
    · change a.zipChart t (pt z)∈K₁
      rw [←haZ.2.1 _ hz.2]; exact hp.1
    · change F (a.zipChart t (pt z))=G' (pt (L z))
      rw [←haZ.2.1 _ hz.2]; exact hp.2.2
  obtain ⟨v,w,hv,hw,hEnd',hArc⟩ := launch_extends (k := k) (a := a') (b := b) ha' hb haW' hbW ha0' hb0
    haTop' hbTop haS' hbS hEA hEB hOpen hReady hTest hCode
    (K := {(0:ℂ)}) (U := U) isCompact_singleton isPreconnected_singleton rfl
    (by
      have : IsPathConnected ({(0:ℂ)}ᶜ) :=
        isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
      exact this.isConnected.isPreconnected)
    (by rintro z rfl; simp) hU (singleton_subset_iff.2 h0U) hLd hLi hL0 hLp hLs hLH hLift
    (fun y _ hy => ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    (fun y _ hy => by
      rw [image_singleton,hL0] at hy
      exact ofReal_eq_zero.1 (mem_singleton_iff.1 hy))
    hGround hField (p := 0) (q := 0) (htr a' hA00) (by rw [image_singleton,hL0]; exact htr b hB00)
    (F := F ∘ a.zipChart t) (G' := G') hAcomp hK₂
    (fun z hz=>⟨N4_1.trace_path_subset ha' hz,hZMapA hz⟩) hB hAcont hInjA
    hGc (hGi.mono hB) hPhys'
    (by
      change F (a.zipChart t (pt (a'.η 0)))=_
      rw [hA00,hTip0]
      exact hStart)
  have hEnd : F (pt (a.η (t+v)))=G' (pt (b.η w)) := by
    have h : F (a.zipChart t (pt (a'.η v)))=G' (pt (b.η w)) := hEnd'
    rwa [hTipA] at h
  have hImage (c : Stage) (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0=0)
      (hcTop : c.life=⊤) (hcS : N2_8.SimpleStage c) (z : ℝ≥0) (R : SphereMap)
      (hR : ContinuousOn R c.path.trace) :
      ((c.path.part 0 (cl c z)).map R).trace=R '' (pt '' c.track z) := by
    have hsub : (c.path.part 0 (cl c z)).trace⊆c.path.trace := by
      rw [N15_1.trace_part _ le_rfl (cl_mem c z).1 (cl_mem c z).2]
      exact image_mono (Icc_subset_Icc_right (cl_mem c z).2)
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hR.mono hsub),
      capacity_prefix_trace hc hcW hc0 hcTop hcS]
  have hSet : F '' (pt '' (a.η '' Icc t (t+v)))=G' '' (pt '' (b.η '' Icc 0 w)) := by
    have hshift : (F ∘ a.zipChart t) '' (pt '' a'.track v)=F '' (pt '' (a.η '' Icc t (t+v))) := by
      ext y
      constructor
      · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
        refine ⟨_,⟨_,⟨t+x,⟨le_self_add,add_le_add_right hx.2 t⟩,rfl⟩,rfl⟩,?_⟩
        change F _=F (a.zipChart t _)
        rw [hTipA]
      · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
        have hxt : t+(x-t)=x := add_tsub_cancel_of_le hx.1
        refine ⟨_,⟨_,⟨x-t,⟨by positivity,?_⟩,rfl⟩,rfl⟩,?_⟩
        · exact tsub_le_iff_left.2 hx.2
        · change F (a.zipChart t _)=F _
          rw [hTipA,hxt]
    have h := congrArg Curve.trace hArc
    rw [hImage a' ha' haW' ha0' haTop' haS' v _ hCompA,
      hImage b hb hbW hb0 hbTop hbS w _ (hGc.mono hB),hshift] at h
    exact h
  refine ⟨v,w,hv,hw,hEnd,?_⟩
  exact mapped_arc_eq ha hb haW hbW ha0 hb0 haTop hbTop haS hbS haSimple hbSimple
    (hFc.mono hA) (hFi.mono hA) (hGc.mono hB) (hGi.mono hB)
    (lt_add_of_pos_right _ hv) hw hSet hStart hEnd

end IGBlueprint.Lib.N79_1
