import IGBlueprint.Lib.N62_4ComparisonCarrier
import IGBlueprint.Lib.N62_4CenteredExterior
import IGBlueprint.Lib.N62_4ActualProbeCompare
import IGBlueprint.Lib.N62_4SelectedExteriorField
import IGBlueprint.Lib.N62_4ProbeCapacity
import IGBlueprint.Lib.N62_4TerminalFinish
import IGBlueprint.Lib.N62_4FarMatchedRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw
open QuantumZipper (H Hbar)

/-- The deterministic common terminal comparison for the two fixed
held samples, on the single uniform analytic chart carrier. -/
theorem shared_sector_of_held_samples {k : ℝ} (hk : flowing k)
    {A B : HeldStage} {C : Set (Word × (Curve × HField))}
    (ha : A.w.ready) (hb : B.w.ready)
    (haGood : A.X∈PathMeasurable.good) (hbGood : B.X∈PathMeasurable.good)
    (haS : A.X.path.Simple) (hbS : B.X.path.Simple)
    (haFar : FarProbeFamily k C A.w A.probes A.X A.h)
    (hbFar : FarProbeFamily k C B.w B.probes B.X B.h)
    (haTop : A.X.life=⊤) (hbTop : B.X.life=⊤)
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
    {s : Side} {g m r : ℝ} (hg : g∈Ioo (-2) (avoid k)) (hm : -2 < m)
    (hwtA : terminalWeights A s g m) (hwtB : terminalWeights B s g m)
    {F F' : EndChart} (hShared : sharedSector k r s A B F F') :
    commonTerminal r A B F F' := by
  obtain ⟨hF,hF',hField,hDense⟩ := hShared
  have hr := hF.1
  have htot (b : Side) : A.w.total b=B.w.total b := by
    cases s <;> cases b <;> first | exact hwtA.1.trans hwtB.1.symm | exact hwtA.2.trans hwtB.2.symm
  obtain ⟨δ,hδ,R,T,hRd,hRi,hRm,hTd,hTi,hTH,hTR,hTs,hOrd,hSign,hLift,hAnchor,hRead⟩ :=
    end_charts_exterior hF hF'
  have hFs (v : ℝ) (hv : v∈Ioo 0 r) : F.f (realPt (s.opp.sign*v))∈s.physicalRay := by
    have hh := hF.2.2.2.2.2.2.2.2 v hv
    cases s <;> simpa [Side.opp] using hh.1
  have hF's (v : ℝ) (hv : v∈Ioo 0 r) : F'.f (realPt (s.opp.sign*v))∈s.physicalRay := by
    have hh := hF'.2.2.2.2.2.2.2.2 v hv
    cases s <;> simpa [Side.opp] using hh.1
  have hDense' : Ioo 0 r⊆closure {v : ℝ | v∈Ioo 0 r ∧
      F.f (realPt (s.opp.sign*v))∈realPt '' range A.probes ∧
      F'.f (realPt (s.opp.sign*v))∈realPt '' range B.probes} := by
    apply hDense.trans
    apply closure_mono
    rintro v ⟨⟨hv,hvF⟩,-,hvG⟩
    exact ⟨hv,hvF,hvG⟩
  obtain ⟨j,hj,hMarksA,hMarksB,t,ht,i,l,hFx,hF'y,hxs,hys,hxFar,hyFar,hTestA,hTestB,hTraceA,hTraceB⟩ :=
    select_terminal_probes haFar hbFar haTop hbTop haGood hbGood
      (hwtA.1.symm ▸ hg) (hwtA.2.symm ▸ hm) (hwtB.1.symm ▸ hg) (hwtB.2.symm ▸ hm)
      hr hF.2.2.1 hF'.2.2.1 hF.2.1 hF'.2.1 hFs hF's hDense'
      hF.2.2.2.2.1 hF'.2.2.2.2.1 δ⁻¹ hr
  let x := A.probes i
  let y := B.probes l
  let a := probeStage k A.w x A.h
  let b := probeStage k B.w y B.h
  let wa := N42_1RootCode.root k A.w x
  let wb := N42_1RootCode.root k B.w y
  let ha' := probeField x A.h
  let hb' := probeField y B.h
  have hxExt : (x:ℂ)∈exterior δ := (exterior_real_iff hδ).mpr (hj.trans hxFar)
  have htr : t∈Ioo 0 r := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hTxy,hPhysicalField⟩ := selected_exterior_field hδ hF hF' hRd hRi hRm hTd hTi hTH
    hLift hAnchor hRead hxExt htr hFx hF'y hField
  obtain ⟨haGen,haTop',haS',haW,ha0,haSimple,hCapA⟩ := far_probe_capacity hTestA
  obtain ⟨hbGen,hbTop',hbS',hbW,hb0,hbSimple,hCapB⟩ := far_probe_capacity hTestB
  obtain ⟨-,-,-,hMapA⟩ := far_test_stage hTestA
  obtain ⟨-,-,-,hMapB⟩ := far_test_stage hTestB
  have hE₁ : (wa,(a.path,ha'))∈C := by
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated haGen)]
    exact hTestA.2.2.2.2.2.1
  have hE₂ : (wb,(b.path,hb'))∈C := by
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hbGen)]
    exact hTestB.2.2.2.2.2.1
  have hOpen' : openingWord wa=openingWord wb := far_opening_pair hk.1 ha.1 hb.1 hxs hys
    ((hMarksA _ hxFar).2 s) ((hMarksB _ hyFar).2 s) (hMarksA _ hxFar).1 (hMarksB _ hyFar).1 (htot s)
  let O₀ := (fun z : ℂ=>z+x)⁻¹' exterior δ
  let P := fun z : ℂ=>T (z+x)-y
  let μ := fun z : ℂ=>(arg ∘ deriv T) (z+x)
  obtain ⟨hO₀,hO₀0,hPd,hPi,hPH,hP0,hPR,hPs,hPOrd,hPSide,hμ⟩ :=
    centered_exterior_geometry hTd hTi hTH hTR hTs hOrd hLift hxExt hTxy
  let O₁ := O₀∩{z : ℂ | (j:ℝ)<‖z+x‖}
  let O := O₁∩{z : ℂ | (j:ℝ)<‖T (z+x)‖}
  have hO₁ : IsOpen O₁ := hO₀.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
  have hTcont : ContinuousOn (fun z : ℂ=>T (z+x)) O₁ :=
    hTd.continuousOn.comp (continuous_id.add continuous_const).continuousOn inter_subset_left
  have hO : IsOpen O := (continuous_norm.comp_continuousOn hTcont).isOpen_inter_preimage hO₁ isOpen_Ioi
  have hOO₀ : O⊆O₀ := fun z hz=>hz.1.1
  have hO0 : (0:ℂ)∈O := by
    refine ⟨⟨hO₀0,?_⟩,?_⟩
    · simpa [norm_real,Real.norm_eq_abs] using hxFar
    · simpa [hTxy,norm_real,Real.norm_eq_abs] using hyFar
  have hOs : MapsTo conj O O := by
    intro z hz
    have he : conj z+(x:ℂ)=conj (z+x) := by simp
    refine ⟨⟨?_,?_⟩,?_⟩
    · change conj z+(x:ℂ)∈exterior δ
      rw [he]
      exact ⟨fun h=>hz.1.1.1 (by simpa using congrArg conj h),
        by rw [←map_inv₀,←map_neg,mem_ball_zero_iff,norm_conj]; exact mem_ball_zero_iff.mp hz.1.1.2⟩
    · change (j:ℝ)<‖conj z+(x:ℂ)‖
      rw [he,norm_conj]; exact hz.1.2
    · change (j:ℝ)<‖T (conj z+(x:ℂ))‖
      rw [he,hTs _ hz.1.1,norm_conj]; exact hz.2
  have hPp : 0<deriv P 0 := by
    obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO₀ 0 hO₀0
    have hPH' : MapsTo P (O₀∩QuantumZipper.H) QuantumZipper.H := hPH
    obtain ⟨d,hd,hder⟩ := N4_6PositiveReal.reflected_deriv_positive (F:=P) (x:=0)
      hε (by rw [Complex.ofReal_zero]; exact hPd.mono hεO)
      (by rw [Complex.ofReal_zero]; exact fun z hz hr=> (hPR z (hεO hz)).2 hr)
      (by simpa only [Complex.ofReal_zero] using hPH'.mono_left (inter_subset_inter_left QuantumZipper.H hεO))
      (by simpa only [Complex.ofReal_zero] using hPi.mono (inter_subset_left.trans hεO : ball (0:ℂ) ε∩QuantumZipper.H⊆O₀))
    have hder0 : deriv P (0:ℂ)=(d:ℂ) := by simpa only [Complex.ofReal_zero] using hder
    rw [hder0,Complex.pos_iff]
    exact ⟨by simpa only [Complex.ofReal_re] using hd,by simp⟩
  let V : Window := ⟨exterior δ∩H,(exterior_open δ).inter QuantumZipper.isOpen_H⟩
  let W : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
  have hX : MapsTo (fun z : ℂ=>z+x) (points W) (points V) := fun z hz=>
    ⟨hz.1.1.1,by change 0<(z+(x:ℂ)).im; simpa using (show 0<z.im from hz.2)⟩
  have hCenteredField := probeField_common_shift (V:=V) (W:=W) (k:=k) (x:=x) (y:=y)
    inter_subset_right inter_subset_right (hTd.mono inter_subset_left) (hTi.mono inter_subset_left)
    hTH (hLift.1.mono inter_subset_left) hX hPhysicalField
  have hPOrd' : StrictMonoOn (fun z : ℝ=>(P z).re) (ofReal ⁻¹' O) := hPOrd.mono (preimage_mono hOO₀)
  have hPReal (v : ℝ) (hv : (v:ℂ)∈O) : P v=((P v).re:ℂ) :=
    Complex.ext rfl (by rw [ofReal_im]; exact (hPR v (hOO₀ hv)).2 (ofReal_im v))
  have hNoMark (v : ℝ) (hv : (v:ℂ)∈O) (hv0 : v≠0) : v∉wa.marks ∧ (P v).re∉wb.marks := by
    have h1 : (j:ℝ)< |v+x| := by simpa [←ofReal_add,norm_real,Real.norm_eq_abs] using hv.1.2
    have h2 : (j:ℝ)< |(P v).re+y| := by
      have he : T ((v:ℂ)+x)=(((P v).re+y:ℝ):ℂ) := by
        rw [Complex.ofReal_add,←hPReal v hv]
        dsimp [P]
        ring
      have h := hv.2
      change (j:ℝ)<‖T ((v:ℂ)+x)‖ at h
      rwa [he,norm_real,Real.norm_eq_abs] at h
    have hPv : (P v).re≠0 := by
      intro h
      have e0 : (P ((0:ℝ):ℂ)).re=0 := by
        rw [Complex.ofReal_zero]; exact (congrArg Complex.re hP0).trans Complex.zero_re
      rcases lt_or_gt_of_ne hv0 with hl|hr
      · have hh := hPOrd' hv (show ((0:ℝ):ℂ)∈O by simpa using hO0) hl
        change (P v).re<(P ((0:ℝ):ℂ)).re at hh
        rw [h,e0] at hh
        exact lt_irrefl _ hh
      · have hh := hPOrd' (show ((0:ℝ):ℂ)∈O by simpa using hO0) hv hr
        change (P ((0:ℝ):ℂ)).re<(P v).re at hh
        rw [h,e0] at hh
        exact lt_irrefl _ hh
    exact ⟨far_probe_unmarked ha.1 hv0 (hMarksA _ h1).1,
      far_probe_unmarked hb.1 hPv (hMarksB _ h2).1⟩
  have hPhysReal (v : ℝ) (hv : (v:ℂ)∈O) :
      (j:ℝ)< |v+x| ∧ (j:ℝ)< |(P v).re+y| ∧
      ∀ s : Side,v+x∈s.ray → (P v).re+y∈s.ray := by
    have h1 : (j:ℝ)< |v+x| := by simpa [←ofReal_add,norm_real,Real.norm_eq_abs] using hv.1.2
    have he : T ((v:ℂ)+x)=(((P v).re+y:ℝ):ℂ) := by
      rw [Complex.ofReal_add,←hPReal v hv]
      dsimp [P]
      ring
    have h2 : (j:ℝ)< |(P v).re+y| := by
      have h := hv.2
      change (j:ℝ)<‖T ((v:ℂ)+x)‖ at h
      rwa [he,norm_real,Real.norm_eq_abs] at h
    refine ⟨h1,h2,?_⟩
    intro s hs
    have hExtv : ((v+x:ℝ):ℂ)∈exterior δ := by
      have h := hv.1.1
      change (v:ℂ)+x∈exterior δ at h
      rwa [ofReal_add]
    have hh := hSign (v+x) hExtv s hs
    push_cast at hh
    rwa [he,ofReal_re] at hh
  have hCumulative (v : ℝ) (hv : (v:ℂ)∈O) (b : Side) (hbv : v∈b.ray) :
      wa.cum b |v|=wb.cum b |(P v).re| := by
    obtain ⟨hfar₁,hfar₂,hSide⟩ := hPhysReal v hv
    have hne : v+x≠0 := fun he=>by
      rw [he,abs_zero] at hfar₁
      exact absurd hfar₁ (not_lt.mpr (Nat.cast_nonneg j))
    obtain ⟨s,hs⟩ : ∃ s : Side,v+x∈s.ray := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
      · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩
    exact far_matched_cum hk.1 ha.1 hb.1 htot hbv (hPSide v (hOO₀ hv) b hbv) hs (hSide s hs)
      ((hMarksA _ hfar₁).2 s) ((hMarksB _ hfar₂).2 s) (hMarksA _ hfar₁).1 (hMarksB _ hfar₂).1
  have hLocal (z : ℝ) (hz : (z:ℂ)∈O) (b : Side) (hbz : z∈b.ray) :
      ∃ B₀ : Set ℂ,IsOpen B₀ ∧ (z:ℂ)∈B₀ ∧ B₀⊆O ∧
        ∀ v : ℝ,(v:ℂ)∈B₀ → v∈b.ray ∧ v∉wa.marks ∧ wa.cum b |v|=wa.cum b |z| := by
    have hfar := (hPhysReal z hz).1
    have hne : z+x≠0 := fun he=>by
      rw [he,abs_zero] at hfar
      exact absurd hfar (not_lt.mpr (Nat.cast_nonneg j))
    obtain ⟨s,hs⟩ : ∃ s : Side,z+x∈s.ray := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
      · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩
    let B₀ := (O∩{v : ℂ | 0<b.sign*v.re})∩{v : ℂ | 0<s.sign*(v.re+x)}
    refine ⟨B₀,(hO.inter (isOpen_lt continuous_const (continuous_const.mul continuous_re))).inter
      (isOpen_lt continuous_const (continuous_const.mul (continuous_re.add continuous_const))),
      ⟨⟨hz,by change 0<b.sign*((z:ℂ)).re; rw [ofReal_re]; exact hbz⟩,
        by change 0<s.sign*(((z:ℂ)).re+x); rw [ofReal_re]; exact hs⟩,fun v hv=>hv.1.1,?_⟩
    intro v hv
    have hvO : (v:ℂ)∈O := hv.1.1
    have hvb : v∈b.ray := show 0<b.sign*v by simpa using hv.1.2
    have hvs : v+x∈s.ray := show 0<s.sign*(v+x) by simpa using hv.2
    have hvNe : v≠0 := fun he=>by simp [Side.ray,he] at hvb
    have hfv := (hPhysReal v hvO).1
    have hvCum := far_probe_cum hk.1 ha.1 (r:=b) (le_of_lt hvb) hvs ((hMarksA _ hfv).2 s) (hMarksA _ hfv).1
    have hzCum := far_probe_cum hk.1 ha.1 (r:=b) (le_of_lt hbz) hs ((hMarksA _ hfar).2 s) (hMarksA _ hfar).1
    exact ⟨hvb,(hNoMark v hvO hvNe).1,hvCum.trans hzCum.symm⟩
  let K₁ := closure half∩(translate (x:ℂ))⁻¹' (F.f '' EndChart.base r)
  let K₂ := closure half∩(translate (y:ℂ))⁻¹' (F'.f '' EndChart.base r)
  let F₁ := F.inv r ∘ translate x
  let F₂ := F'.inv r ∘ translate y
  obtain ⟨hK₁,hF₁c⟩ := comparison_compact hF.2.2.1 hF.2.2.2.1
    (N5_2.continuous_translate (x:ℂ)).continuousOn
  obtain ⟨hK₂,hF₂c⟩ := comparison_compact hF'.2.2.1 hF'.2.2.2.1
    (N5_2.continuous_translate (y:ℂ)).continuousOn
  have hF₁i : InjOn F₁ K₁ := by
    intro z hz w hw he
    have h := congrArg F.f he
    change F.f (F.inv r (translate x z))=F.f (F.inv r (translate x w)) at h
    have h1 : F.f (F.inv r (translate x z))=translate x z :=
      (inv_spec (F:=F.f) (r:=r) (show translate x z∈F.f '' (pt '' closure (halfDisk r)) from hz.2)).2
    have h2 : F.f (F.inv r (translate x w))=translate x w :=
      (inv_spec (F:=F.f) (r:=r) (show translate x w∈F.f '' (pt '' closure (halfDisk r)) from hw.2)).2
    exact N5_2L.translate_injective _ (h1.symm.trans (h.trans h2))
  have hF₂i : InjOn F₂ K₂ := by
    intro z hz w hw he
    have h := congrArg F'.f he
    change F'.f (F'.inv r (translate y z))=F'.f (F'.inv r (translate y w)) at h
    have h1 : F'.f (F'.inv r (translate y z))=translate y z :=
      (inv_spec (F:=F'.f) (r:=r) (show translate y z∈F'.f '' (pt '' closure (halfDisk r)) from hz.2)).2
    have h2 : F'.f (F'.inv r (translate y w))=translate y w :=
      (inv_spec (F:=F'.f) (r:=r) (show translate y w∈F'.f '' (pt '' closure (halfDisk r)) from hw.2)).2
    exact N5_2L.translate_injective _ (h1.symm.trans (h.trans h2))
  have hA : a.path.trace⊆K₁ := by
    intro z hz
    refine ⟨N4_1.trace_path_subset haGen hz,?_⟩
    have h := mem_image_of_mem (translate x) hz
    rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn,←hMapA] at h
    exact hTraceA h
  have hB : b.path.trace⊆K₂ := by
    intro z hz
    refine ⟨N4_1.trace_path_subset hbGen hz,?_⟩
    have h := mem_image_of_mem (translate y) hz
    rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn,←hMapB] at h
    exact hTraceB h
  have hPhysical (z : ℂ) (hz : z∈O∩Hbar) : pt z∈K₁ ∧ pt (P z)∈K₂ ∧
      F₁ (pt z)=F₂ (pt (P z)) := by
    have hExt : z+x∈exterior δ∩Hbar := ⟨hz.1.1.1,by change 0≤(z+(x:ℂ)).im; simpa using (show 0≤z.im from hz.2)⟩
    obtain ⟨hR,hFz,hGz,hInvF,hInvG⟩ := hRead _ hExt
    have hPbar : P z∈Hbar := by
      rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with he|he
      · exact ((hPR z (hOO₀ hz.1)).2 he.symm).ge
      · exact QuantumZipper.H_subset_Hbar (hPH ⟨hOO₀ hz.1,he⟩)
    have he : P z+y=T (z+x) := by dsimp [P]; ring
    refine ⟨⟨N1_1.pt_mem_cl hz.2,⟨pt (R (z+x)),hR,hFz⟩⟩,
      ⟨N1_1.pt_mem_cl hPbar,⟨pt (R (z+x)),hR,?_⟩⟩,?_⟩
    · change F'.f (pt (R (z+x)))=pt (P z+y)
      rwa [he]
    · change F.inv r (pt (z+x))=F'.inv r (pt (P z+y))
      rw [he,hInvF,hInvG]
  have hTraceNormA (z : ℂ) (hz : pt z∈a.path.trace) : (j:ℝ)<‖z+x‖ := by
    have hh : pt (z+x)∈(physicalProbe k A.w x A.h).trace := by
      rw [hMapA,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
      exact ⟨pt z,hz,rfl⟩
    by_contra! hn
    exact disjoint_left.mp hTestA.2.2.1 hh ⟨z+x,mem_closedBall_zero_iff.mpr hn,rfl⟩
  have hTraceNormB (z : ℂ) (hz : pt z∈b.path.trace) : (j:ℝ)<‖z+y‖ := by
    have hh : pt (z+y)∈(physicalProbe k B.w y B.h).trace := by
      rw [hMapB,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
      exact ⟨pt z,hz,rfl⟩
    by_contra! hn
    exact disjoint_left.mp hTestB.2.2.1 hh ⟨z+y,mem_closedBall_zero_iff.mpr hn,rfl⟩
  have hPhysicalMatch (z w : ℂ) (hz : pt z∈a.path.trace) (hw : pt w∈b.path.trace)
      (he : F₁ (pt z)=F₂ (pt w)) : z∈O ∧ P z=w := by
    have hNz := hTraceNormA z hz
    have hNw := hTraceNormB w hw
    have hn : z+x≠0 := by
      intro h
      rw [h,norm_zero] at hNz
      exact absurd hNz (not_lt.mpr (Nat.cast_nonneg j))
    have hExt : z+x∈exterior δ := by
      refine ⟨hn,?_⟩
      rw [mem_ball_zero_iff,norm_neg,norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) hδ]
      exact hj.trans hNz
    have hzH : z∈Hbar := N1_1.mem_closure_half (N4_1.trace_path_subset haGen hz)
    obtain ⟨hR,hFz,hGz,hInvF,hInvG⟩ := hRead _ ⟨hExt,by change 0≤(z+(x:ℂ)).im; simpa using (show 0≤z.im from hzH)⟩
    change F.inv r (pt (z+x))=F'.inv r (pt (w+y)) at he
    rw [hInvF] at he
    have hh := congrArg F'.f he
    have hmem : pt (w+y)∈F'.f '' EndChart.base r := (hB hw).2
    have h3 : F'.f (F'.inv r (pt (w+y)))=pt (w+y) := (inv_spec (F:=F'.f) (r:=r) hmem).2
    rw [hGz,h3] at hh
    have he' := OnePoint.coe_injective hh
    exact ⟨⟨⟨hExt,hNz⟩,by change (j:ℝ)<‖T (z+x)‖; rw [he']; exact hNw⟩,
      sub_eq_iff_eq_add.mpr he'⟩
  have hfa : a.path.finish=pole := by rw [finish_eq_endpoint haGen,Stage.endPoint,if_pos haTop']
  have hfb : b.path.finish=pole := by rw [finish_eq_endpoint hbGen,Stage.endPoint,if_pos hbTop']
  have haN : ¬a.path.trace.Subsingleton := by
    intro h
    have hh := h (show a.path.run 0∈a.path.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
      (show a.path.run 1∈a.path.trace from ⟨1,unitInterval.one_mem,rfl⟩)
    exact zero_ne_one (haS' unitInterval.zero_mem unitInterval.one_mem hh)
  have hbN : ¬b.path.trace.Subsingleton := by
    intro h
    have hh := h (show b.path.run 0∈b.path.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
      (show b.path.run 1∈b.path.trace from ⟨1,unitInterval.one_mem,rfl⟩)
    exact zero_ne_one (hbS' unitInterval.zero_mem unitInterval.one_mem hh)
  have hFinish : F₁ pole=F₂ pole := by
    have hz : pt (0:ℂ)∈EndChart.base r :=
      ⟨0,N6_3Nest.cdisk_sub_closure hr ⟨by simp,by simpa using hr.le⟩,rfl⟩
    change F.inv r pole=F'.inv r pole
    calc
      F.inv r pole = pt 0 := by rw [←hF.2.1]; exact inv_left hF.2.2.2.1 hz
      _ = F'.inv r pole := by rw [←hF'.2.1]; exact (inv_left hF'.2.2.2.1 hz).symm
  have hEq := actual_probe_pair_agreement haGen hbGen haW hbW ha0 hb0 haTop' hbTop'
    haSimple hbSimple haS' hbS' (hReady _ hE₁) (hReady _ hE₂)
    hTestA.2.2.2.2.1 hTestB.2.2.2.2.1 hTestA.2.2.2.2.2.2.2 hTestB.2.2.2.2.2.2.2
    hO hO0 hOs (hPd.mono hOO₀) (hPi.mono hOO₀) hP0 hPp (fun z hz=>hPs z (hOO₀ hz))
    (hPH.mono_left (inter_subset_inter_left _ hOO₀)) (fun z hz=>hPR z (hOO₀ hz)) hPOrd'
    (fun z hz=>hPSide z (hOO₀ hz)) (⟨hμ.1.mono hOO₀,fun z hz=>hμ.2 z (hOO₀ hz)⟩)
    (fun z hz=>by
      change (arg ∘ deriv T) ((z:ℂ)+x)=0
      have h := hz.1.1
      change (z:ℂ)+x∈exterior δ at h
      rw [←ofReal_add] at h ⊢
      exact (hAnchor (z+x) h).2)
    hCenteredField hNoMark hCumulative hLocal hE₁ hE₂ hOpen' hReady hTest hCode
    hK₁ hK₂ hA hB hF₁c hF₁i hF₂c hF₂i hPhysical haN hbN hPhysicalMatch hFinish
  rw [centered_comparison_eq haGen hMapA hF.2.2.1 hF.2.2.2.1 hTraceA,
    centered_comparison_eq hbGen hMapB hF'.2.2.1 hF'.2.2.2.1 hTraceB] at hEq
  exact terminal_of_probe_agreement hF hF' haS hbS hTestA hTestB hTraceA hTraceB hEq

end IGBlueprint.Lib.N62_4
