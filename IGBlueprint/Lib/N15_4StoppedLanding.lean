import IGBlueprint.Lib.N15_4StoppedGeometry
import IGBlueprint.Lib.N15_4StoppedComparison
import IGBlueprint.Lib.N15_4SafeRegion
import IGBlueprint.Lib.N15_4ChartPrefixBuffer
import IGBlueprint.Lib.N15_4ConditionalRecords
import IGBlueprint.Lib.N15_4LocalLanding
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_6PostPhys

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 N4_1 N4_6Zip N5_2L InteractingSLE ConformalImage
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull logDerivFwd)

/-- Under the stopped conditional field law, the actual ambient graph
has a positive probability of a confined prefix meeting the successful
holder prefix, by the genuine 5.4 corridor law and the common launch
records. -/
theorem stopped_landing {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {k x r H₀ : ℝ} (hk : flowing k) (hr : 0<r) (hx : r<x) (hh : r<H₀)
    (h41 : ∀ q,flowing q → N4_6.Launch41 q)
    {D : Steps} (hD : D.valid) (hw₀ : (D.word k 0 0).ready)
    {a : Stage} {B : ℝ≥0→ℝ} (hg : a.generated) (hW : Continuous a.W)
    (hp : IsIntegratedSLEPath k (D.word k x 0).xL (D.word k x 0).xR (D.word k x 0).ρL (D.word k x 0).ρR a.W
      (a.toDrive.left (D.word k x 0)) (a.toDrive.right (D.word k x 0)) B a.life)
    (hi : InjOn a.η {s | (s:ℝ≥0∞)<a.life})
    {j : Fin (D.word k x 0).left.length} (hj : (D.word k x 0).xL j=0) (hj₀ : ∀ i,j ≤ i)
    {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life) {y : ℝ} (hy : 0<y) (hyη : a.η t=(y:ℂ))
    (htrack : a.track t⊆closedBall 0 r)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hFset : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    (G : (N : Fset)→Fld N.val.val.middle.inside→Curve)
    (hG : ∀ N : Fset,∀ A : Launch,A.valid N.val.val → (⟨D.word k 0 0,id,fun _=>0⟩ : Launch).matchesOn N.val.val k A →
      ∀ᵐ H ∂A.word.field k,G N (A.localField N.val.val k H)=A.segment N.val.val (graphPath k A.word H))
    {H : Ω→HField} {C : Ω→Curve}
    (hQ : let d := wordSteps k (a.reword (D.word k x 0) t)
      IsGFFWithBoundaryData Q (fun ω=>a.active k (pullAdd hWin (fun z=>z+x) (fun _=>0) (H ω)) t) d.value d.changes)
    (hAmbient : ∀ᵐ ω ∂Q,(C ω).Simple ∧ (C ω).start=pt 0 ∧ (C ω).trace⊆closure half ∧
      ∀ N : Fset,G N ((⟨D.word k 0 0,id,fun _=>0⟩ : Launch).localField N.val.val k (H ω))=
        (⟨D.word k 0 0,id,fun _=>0⟩ : Launch).segment N.val.val (C ω)) :
    0<Q {ω | ∃ s∈unitInterval,(C ω).run s∈pt '' ((fun z : ℂ=>z+x) '' a.track t) ∧
      (C ω).run '' Icc 0 s⊆pt '' {z : ℂ | z.im<H₀}} := by
  let W := a.toDrive.realDriver
  let F := extendFrom QuantumZipper.H (fwdMapInv W t)
  let d := wordSteps k (a.reword (D.word k x 0) t)
  let w := D.word k 0 0
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0' : W 0=0 := by simpa [W,Drive.realDriver] using hp.1
  obtain ⟨s,p₀,b,l,u,hrs,hsx,hpb,hbl,hlu,hu,hp₀,hp₀F,hbF,hFcF,hHull,hbank,hmono,hflank,hv,hJ,hmark,hcrit,hbase,
    c,hc,hc0,hc1,T,hTo,hTc,hTfin,hTheight⟩ := stopped_geometry hk hr hx hh hD hw₀ hg hW hp hi hj hj₀ ht htL hy hyη htrack
  change F p₀=(-x:ℝ) at hp₀F
  change F b=(-s:ℝ) at hbF
  change ∀ q ≤ b,∃ z≤ -s,F q=(z:ℂ) ∧ fwdMap W t z=(q:ℂ) at hbank
  change StrictMonoOn (fun q : ℝ=>(F q).re) (Iic b) at hmono
  change ∀ q∈Ioo l u,F q∈QuantumZipper.H ∧ F q∈a.track t at hflank
  let v := d.word k p₀ 0
  let J := Ioo (l-p₀) (u-p₀)
  let ε := (b-p₀)/4
  have hε : 0<ε := by dsimp [ε]; linarith
  have hεb : p₀+2*ε<b := by dsimp [ε]; linarith
  let U : Region := pt '' ball (0:ℂ) ε
  have hU : U∈𝓝 (pt 0) := (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0,mem_ball_self hε,rfl⟩
  have hpos := N5_4.n5_4_of_launch41 k v hk hv h41 .right J (-2) hJ hmark hcrit c hc hc0 hc1 T U hTo hTc hU
  have hFe : EqOn F (fwdMapInv W t) QuantumZipper.H := fun z hz=>extendFrom_H_eq (QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0' t.coe_nonneg).continuousOn hz
  have hclear (z : ℝ) (hz : z≤ -s) : (z:ℂ)∉closure (fwdHull W t) := by
    intro h
    have hh := hHull h
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)] at hh
    linarith
  let V : Set (closure half) := {z | ∃ u : ℂ,u-x∈(QuantumZipper.H\fwdHull W t)∪Complex.ofReal '' Iio (-s) ∧ z.val=pt u}
  have hVo : IsOpen V := safe_region_open hW' t.coe_nonneg hclear
  have hb : (fwdMap W t ((-s:ℝ):ℂ)).re=b := by
    obtain ⟨z,hz,he,hgz⟩ := hbank b le_rfl
    rw [hbF] at he
    have hz' := Complex.ofReal_injective he
    rw [hz',hgz,Complex.ofReal_re]
  obtain ⟨r',V',γ',hr',hV'c,hV'0,hγ',hV'e,-⟩ := exists_global_prefix hg hW hp.1 htL
  have hInv : fwdMapInv V' t=fwdMapInv W t := fwdMapInv_eq_of_eqOn t.coe_nonneg hr' hV'e
  have hZip := zipChart_of_global ht hγ' hV'c hV'0 hr' hV'e
  let Fchart : SphereMap := translate (x:ℂ) ∘ a.zipChart t ∘ translate (p₀:ℂ)
  let g₀ : ℂ→ℂ := fun z=>F (z+p₀)+x
  have hFchart : ContinuousOn Fchart (closure half) := (continuous_translate _).comp_continuousOn
    (hZip.1.comp (continuous_translate _).continuousOn (translate_closure (by simp)))
  have hFchartEq (z : ℂ) (hz : z∈Hbar) : Fchart (pt z)=pt (g₀ z) := by
    change translate (x:ℂ) (a.zipChart t (pt (z+p₀)))=pt (F (z+p₀)+x)
    have hz' : z+p₀∈Hbar := by simpa [Hbar] using hz
    rw [hZip.2 (N4_5.pt_mem_closure_half hz'),uzChart_coe_of_mem hz',hInv]
    rfl
  have hg0 : g₀ 0=0 := by simp [g₀,hp₀F]
  have hgc : ContinuousOn g₀ Hbar := (hFcF.comp (continuous_id.add continuous_const).continuousOn (fun z hz=>by simpa [Hbar] using hz)).add continuousOn_const
  have hgE (z : ℂ) (hz : z∈QuantumZipper.H) : g₀ z=fwdMapInv W t (z+p₀)+x := by rw [show g₀ z=F (z+p₀)+x from rfl,hFe (add_real_mem hz p₀)]
  have hgd : DifferentiableOn ℂ g₀ QuantumZipper.H := (((QuantumZipper.RS.differentiableOn_fwdMapInv hW' hW0' t.coe_nonneg).comp
    (differentiable_id.add_const _).differentiableOn (fun z hz=>add_real_mem hz p₀)).add_const _).congr hgE
  have hgi : InjOn g₀ QuantumZipper.H := by
    intro z hz z' hz' he
    rw [hgE z hz,hgE z' hz'] at he
    have h := congrArg (fwdMap W t) (add_right_cancel he)
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0' t.coe_nonneg (add_real_mem hz p₀),QuantumZipper.RS.fwdMap_fwdMapInv hW' hW0' t.coe_nonneg (add_real_mem hz' p₀)] at h
    exact add_right_cancel h
  have hgH : MapsTo g₀ QuantumZipper.H QuantumZipper.H := fun z hz=>by rw [hgE z hz]; exact add_real_mem (QuantumZipper.RS.fwdMapInv_mem_H hW' hW0' t.coe_nonneg (add_real_mem hz p₀)) x
  have hgReal (q : ℝ) (hq : q∈Ioo (-2*ε) (2*ε)) : (g₀ q).im=0 := by
    obtain ⟨z,hz,he,-⟩ := hbank (q+p₀) (by linarith [hq.2])
    change (F ((q:ℂ)+p₀)+x).im=0
    rw [←Complex.ofReal_add,he]
    simp
  have hgSafe (z : ℂ) (hz : 0<z.im ∨ z.im=0 ∧ z.re∈Ioo (-2*ε) (2*ε))
      (hz' : pt (g₀ z)∈closure half) : (⟨pt (g₀ z),hz'⟩ : closure half)∈V := by
    refine ⟨g₀ z,?_,rfl⟩
    rcases hz with hz|⟨him,hr⟩
    · rw [hgE z hz,add_sub_cancel_right]
      exact Or.inl (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW' hW0' t.coe_nonneg (add_real_mem hz p₀))
    · have hzreal : z=(z.re:ℂ) := Complex.ext rfl (by simp [him])
      have hqb : z.re+p₀<b := by linarith [hr.2]
      obtain ⟨y,hy,he,-⟩ := hbank (z.re+p₀) hqb.le
      have hmy := hmono (show z.re+p₀∈Iic b from hqb.le) (show b∈Iic b from (show b≤b from le_rfl)) hqb
      change (F ((z.re+p₀:ℝ):ℂ)).re<(F b).re at hmy
      rw [he,hbF,Complex.ofReal_re,Complex.ofReal_re] at hmy
      refine Or.inr ⟨y,hmy,?_⟩
      change (y:ℂ)=F (z+p₀)+x-x
      rw [add_sub_cancel_right,hzreal,←Complex.ofReal_add,he]
  let R := fun z=>reflectMapOut (fun z=>fwdMap W t z+(W t:ℂ)) z-(W t:ℂ)
  let A : Launch := ⟨v,atInfinity (fun z=>R (z-x)-p₀),fun z=>(logDerivFwd W t (z-x)).im⟩
  let safe (N : Fset) := outerRelative N.val.val⊆V
  let Hloc := fun ω=>pullAdd hWin (fun z : ℂ=>z+p₀) (fun _=>0) (a.active k (pullAdd hWin (fun z=>z+x) (fun _=>0) (H ω)) t)
  have hloc : HasLawOn Q Hloc (v.field k) := by
    simpa only [zero_mul] using law_recentered_field hk (wordSteps_valid k _) hQ p₀ 0
  have hcomp (N : Fset) (hsafe : safe N) : A.valid N.val.val ∧ (⟨w,id,fun _=>0⟩ : Launch).matchesOn N.val.val k A ∧
      (∀ ω,A.localField N.val.val k (Hloc ω)=(⟨w,id,fun _=>0⟩ : Launch).localField N.val.val k (H ω)) ∧
      ∀ z∈closure (onSphere N.val.val.outer.inside),Fchart (A.embed z)=z := by
    have hsafe' (z : ℂ) (hz : z∈closure (points N.val.val.outer.inside)) : z-x∈(QuantumZipper.H\fwdHull W t)∪Complex.ofReal '' Iio (-s) := by
      have hh : pt z∈closure (onSphere N.val.val.outer.inside) := (closed_cap_image N.val.property.2.2.1).symm ▸ mem_image_of_mem pt hz
      have hhalf : pt z∈closure half := closure_mono (fun p hp=>by obtain ⟨u,hu,rfl⟩ := hp; exact ⟨u,inside_le_hWin N.val.property.2.2.1 hu,rfl⟩) hh
      obtain ⟨u,hu,he⟩ := hsafe (show (⟨pt z,hhalf⟩ : closure half)∈outerRelative N.val.val from hh)
      exact (OnePoint.coe_injective he).symm ▸ hu
    obtain ⟨hA,hm,hfield,hinv⟩ := stopped_comparison hW hp.1 (hr.trans hrs) hsx hv (hN:=N.val.property) hp₀ hb hFcF hFe hclear hbase hFchartEq hsafe'
    exact ⟨hA,hm,fun ω=>hfield (H ω),hinv⟩
  obtain ⟨hL,hRec⟩ := conditional_records hk.1 hv hFc G hG hloc (hAmbient.mono fun ω hω=>hω.2.2.2)
    safe (fun _=>A) (fun _=>rfl) (fun N hs=>⟨(hcomp N hs).1,(hcomp N hs).2.1,(hcomp N hs).2.2.1⟩)
  let L := fun ω=>graphPath k v (Hloc ω)
  have hgeom : ∀ᵐ c ∂chordal k v,c.start=pt 0 ∧ c.trace⊆closure half := by
    filter_upwards [N4_3Start.ae_start hk.1 hv.1 (PathMeasurable.aemeasurable_path hk.1 hv.1),N3_2.ae_trace hk.1 hv.1] with c hstart htrace
    exact ⟨by simpa [realPt] using hstart,htrace⟩
  rw [←hL.2] at hgeom
  have hLC := ae_of_ae_map hL.1 hgeom
  apply local_landing_transfer hL hpos hFchart hw₀ (K:=pt '' ((fun z : ℂ=>z+x) '' a.track t)) (V:=pt '' {z : ℂ | z.im<H₀})
  · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    change Fchart (pt (q:ℂ))∈pt '' ((fun z : ℂ=>z+x) '' a.track t)
    rw [hFchartEq _ (by simp [Hbar])]
    refine ⟨g₀ q,⟨F (q+p₀),?_,rfl⟩,rfl⟩
    have hq' : q+p₀∈Ioo l u := ⟨by linarith [hq.1],by linarith [hq.2]⟩
    simpa only [Complex.ofReal_add] using (hflank (q+p₀) hq').2
  filter_upwards [hAmbient,hRec,hLC] with ω hamb hrec hl
  refine ⟨hamb.1,hamb.2.1,hamb.2.2.1,hl.1,hl.2,?_,?_⟩
  · rw [hl.1,hamb.2.1,hFchartEq _ (by simp [Hbar]) ,hg0]
  intro t' ht' htJ htT htU hdirect
  have hfinite (r' : ℝ) (hr' : r'∈Icc 0 t') : ∃ z : ℂ,pt z=(L ω).run r' := by
    obtain ⟨z,-,he⟩ := hTfin (htT ⟨r',hr',rfl⟩)
    exact ⟨z,he⟩
  have hHbar (z : ℂ) (hz : pt z∈(L ω).trace) : z∈Hbar := by
    have hcl : z∈closure QuantumZipper.H := by rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]; exact hl.2 hz
    rwa [InteractingSLE.closure_H] at hcl
  refine ⟨?_,?_⟩
  · intro r' hr'
    obtain ⟨z,hz⟩ := hfinite r' hr'
    have hzH := hHbar z (hz.symm ▸ N9_8.run_mem_trace _ _)
    rw [←hz,hFchartEq z hzH]
    refine ⟨g₀ z,?_,rfl⟩
    change (F (z+p₀)+x).im<H₀
    have hh' : (F (z+p₀)).im<H₀ := hTheight z hzH (hz.symm ▸ htT ⟨r',hr',rfl⟩)
    simpa using hh'
  · intro r' hr'
    let K := (L ω).run '' Icc 0 r'
    have hK : IsCompact K := isCompact_Icc.image (N17_2Window.continuous_run _)
    have hKH : K⊆closure half := by
      rintro _ ⟨z,hz,rfl⟩
      exact hl.2 (N9_8.run_mem_trace _ _)
    have hfin : pole∉K := by
      rintro ⟨u,hu,he⟩
      obtain ⟨z,hz⟩ := hfinite u ⟨hu.1,hu.2.trans hr'.2.le⟩
      exact OnePoint.coe_ne_infty z (hz.trans he)
    have hKb (z : ℂ) (hz : pt z∈K) (him : z.im=0) : z.re∈Ioo (-2*ε) (2*ε) := by
      obtain ⟨q,hq,he⟩ := hz
      rcases hq.1.eq_or_lt with hq0|hqpos
      · rw [←hq0,show (L ω).run 0=(L ω).start from rfl,hl.1] at he
        have hz0 := OnePoint.coe_injective he.symm
        rw [hz0,Complex.zero_re]
        constructor <;> linarith
      · have hqU := htU q ⟨hqpos,hq.2.trans_lt hr'.2⟩ (by rw [he]; rintro ⟨v,hv,hve⟩; have hvm:=OnePoint.coe_injective hve; rw [hvm] at hv; change 0<z.im at hv; rw [him] at hv; exact lt_irrefl _ hv)
        obtain ⟨v,hv,hve⟩ := hqU
        have he' := OnePoint.coe_injective (hve.trans he)
        rw [he'] at hv
        have hn : ‖z‖<ε := by simpa [mem_ball_zero_iff] using hv
        have ha := Complex.abs_re_le_norm z
        exact ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩
    obtain ⟨N,hN,hcover,hsafe⟩ := chart_prefix_buffer hFset hFchart hFchartEq hgd hgc hgi hgH hg0
      (by linarith) (by linarith) hgReal hVo hgSafe hK hKH hfin hKb
    let n : Fset := ⟨N,hN⟩
    have hN' := hcomp n hsafe
    refine ⟨N.val,N.property,A,hN'.1,hrec n hsafe,hN'.2.2.2,?_⟩
    intro q hq
    exact (hcover (mem_image_of_mem Fchart ⟨q,hq,rfl⟩)).2

end IGBlueprint.Lib.N15_4
