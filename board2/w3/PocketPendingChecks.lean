import IGBlueprint.Lib.N5_2PocketProfile
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N5_2PocketLanding
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N4_1ClosedCurveMap
import InteractingSLE.Spec.Supplement.G12Low
import IGBlueprint.Lib.N5_2PocketInverse
import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Spec.Exist.CanonicalMain
import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N5_2SegmentTransfer

section BaseReady

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

/-- Strict readings throughout a genuine base imply the initial seed
weights on both sides are ready, even with illegal remote weights. -/
theorem ready_of_strict_base {A : Curve} {p : Pocket} {u v : ℝ} {w : Word}
    (hw : w.ordered) (hp : p.ofChord A) (hx : realPt (v-u)∈p.base)
    (hstrict : ∀ s : Side,∀ z∈s.ray,realPt (z+v-u)∈p.base → -2<w.cum s |z|) : w.ready := by
  apply IGBlueprint.Lib.N61_1.ready_of hw
  intro s
  have hbase := N6_6.base_nhds hp hx
  let f := fun r : ℝ=>s.sign*r+v-u
  have hf : Continuous f := by fun_prop
  have hf0 : f 0=v-u := by simp [f]
  have hNear : ∀ᶠ r in 𝓝 (0:ℝ),realPt (f r)∈p.base := by
    have h := (hf.continuousAt (x := (0:ℝ))).tendsto
    rw [hf0] at h
    exact h hbase
  have hEv : ∀ᶠ r in 𝓝[>] (0:ℝ), w.cum s r=w.cum s 0 ∧ 0<r ∧ realPt (f r)∈p.base := by
    filter_upwards [eventually_cum w s 0,self_mem_nhdsWithin,nhdsWithin_le_nhds hNear] with r hr hr0 h
    exact ⟨hr,hr0,h⟩
  obtain ⟨r,he,hr,hfB⟩ := hEv.exists
  have hRay : s.sign*r∈s.ray := by cases s <;> simp_all [Side.sign,Side.ray]
  have hAbs : |s.sign*r|=r := by cases s <;> simp [Side.sign,abs_of_pos hr]
  have h := hstrict s (s.sign*r) hRay hfB
  rw [hAbs,he] at h
  exact h

end IGBlueprint.Lib.N5_2
end BaseReady


section FirstBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L

/-- The first hit of the closed opposite bank is attained. For a finite
local path avoiding the entry vertex, that first hit is on the open
path-facing bank and all earlier values remain in the genuine region. -/
theorem first_bank_hit {l : Curve} {s : Side} {x : ℝ} (hx : x∈s.ray)
    (h0 : l.start=pt 0) (hH : l.trace⊆closure half) (hp : pole∉l.trace)
    (hentry : realPt (-x)∉l.trace)
    (hfinish : translate (x:ℂ) l.finish∈s.opp.physicalRay) :
    ∃ t∈Ioc (0:ℝ) 1,translate (x:ℂ) (l.run t)∈s.opp.physicalRay ∧
      ∀ r∈Ico 0 t,translate (x:ℂ) (l.run r)∈half∪s.physicalRay := by
  let E := (translate (x:ℂ)) ⁻¹' closure s.opp.physicalRay
  let T := unitInterval ∩ l.run ⁻¹' E
  have hEc : IsClosed E := isClosed_closure.preimage (N5_2.continuous_translate _)
  have hT : IsCompact T := isCompact_Icc.inter_right (hEc.preimage (N17_2Window.continuous_run l))
  have hTne : T.Nonempty := ⟨1,⟨unitInterval.one_mem,subset_closure hfinish⟩⟩
  obtain ⟨t,ht,hmin⟩ := hT.exists_isMinOn hTne continuous_id.continuousOn
  have htpos : 0<t := by
    refine lt_of_le_of_ne ht.1.1 ?_
    intro he
    have hhit := ht.2
    change translate (x:ℂ) (l.run t)∈closure s.opp.physicalRay at hhit
    rw [←he,show l.run 0=l.start from rfl,h0] at hhit
    have he' : translate (x:ℂ) (pt 0)=realPt x := by
      change pt (0+(x:ℂ))=pt (x:ℂ)
      rw [zero_add]
    rw [he'] at hhit
    have hh := N14_1.closure_physicalRay s.opp hhit
    rcases hh with hp|⟨r,hr,he⟩
    · exact OnePoint.coe_ne_infty _ hp
    · have he := Complex.ofReal_injective (OnePoint.coe_injective he)
      subst r
      cases s <;> simp_all [Side.opp,Side.ray,Side.sign] <;> linarith
  have hnotPole (r : ℝ) (hr : r∈unitInterval) : translate (x:ℂ) (l.run r)≠pole :=
    fun he=>hp ⟨r,hr,translate_eq_pole he⟩
  have hnotEntry (r : ℝ) (hr : r∈unitInterval) : translate (x:ℂ) (l.run r)≠realPt 0 := by
    intro he
    apply hentry
    refine ⟨r,hr,translate_injective (x:ℂ) ?_⟩
    rw [he]
    change pt ((0:ℝ):ℂ)=pt (((-x:ℝ):ℂ)+x)
    rw [Complex.ofReal_zero,Complex.ofReal_neg]
    rw [neg_add_cancel]
  refine ⟨t,⟨htpos,ht.1.2⟩,?_,?_⟩
  · have hhit := N14_1.closure_physicalRay s.opp ht.2
    rcases hhit with he|⟨r,hr,he⟩
    · exact (hnotPole t ht.1 he).elim
    · refine ⟨r,?_,he⟩
      change 0<s.opp.sign*r
      refine lt_of_le_of_ne hr ?_
      intro hzero
      have hr0 : r=0 := by cases s <;> simp_all [Side.opp,Side.sign]
      exact hnotEntry t ht.1 (by rw [←he,hr0])
  · intro r hr
    have hrI : r∈unitInterval := ⟨hr.1,hr.2.le.trans ht.1.2⟩
    have hne : translate (x:ℂ) (l.run r)∉closure s.opp.physicalRay := by
      intro h
      exact hr.2.not_ge (isMinOn_iff.1 hmin r ⟨hrI,h⟩)
    have hcl := translate_closure (by simp : (x:ℂ).im=0) (hH ⟨r,hrI,rfl⟩)
    by_cases hH' : translate (x:ℂ) (l.run r)∈half
    · exact Or.inl hH'
    · obtain ⟨a,ha⟩ := N4_5B.frontier_real ⟨hcl,hH'⟩ (hnotPole r hrI)
      have ha0 : a≠0 := fun h=>hnotEntry r hrI (h ▸ ha)
      rcases N4_5H.ray_cases s ha0 with hs|hs
      · exact Or.inr ⟨a,hs,ha.symm⟩
      · exact (hne (ha.symm ▸ subset_closure ⟨a,hs,rfl⟩)).elim

end IGBlueprint.Lib.N5_2
end FirstBank


section EntryAvoid

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Every finite point of the generated curve is an available value
of its generating trace, including for killed stages. -/
theorem finite_point_of_stage_trace {a : Stage} (ha : a.generated) {z : ℂ} (hz : pt z∈a.path.trace) :
    ∃ t : ℝ≥0,(t:ℝ≥0∞) ≤ a.life ∧ a.η t=z := by
  obtain ⟨t,ht,he⟩ := N4_5ZE.exists_time ha hz (OnePoint.coe_ne_infty z)
  exact ⟨t,ht,OnePoint.coe_injective he⟩

/-- A covered positive mark whose weight exceeds the G12 threshold is
avoided by the chordal curve throughout the available lifetime. -/
theorem ae_chordal_avoid_right_mark {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hcover : ∃ j : Fin w.right.length,w.xR j<R)
    (hweight : crit q<w.cum .right R) :
    ∀ᵐ c ∂chordal q w,realPt R∉c.trace := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hq.1 hw
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hq.1 hw
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal q w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hq.1 hw) hXm.aemeasurable
  rw [he]
  apply (ae_map_iff hX (N15_3.measurableSet_mem_trace' (realPt R)).compl).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  letI : IsProbabilityMeasure e.law := hP
  have hS : q/2-4<∑ i ∈ univ.filter (fun i=>w.xR i ≤ R),w.ρR i := by
    change q/2-4<∑ i : Fin w.right.length,if |w.xR i| ≤ R then w.ρR i else 0 at hweight
    simp_rw [abs_of_nonneg (hw.2.2.2 _)] at hweight
    rw [Finset.sum_filter]; exact hweight
  have hae := Supp7.G12Low.ae_trace_ne_right_of_exists hq.1 hq.2 hw hE (hgen.mono fun _ h=>h.2.1) hR hcover hS
  filter_upwards [hae,hgen] with ω hh hg
  intro h
  obtain ⟨t,ht,he⟩ := finite_point_of_stage_trace hg.2 h
  exact hh t ht he

/-- Reflection gives avoidance of a corresponding covered left mark. -/
theorem ae_chordal_avoid_left_mark {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hcover : ∃ j : Fin w.left.length,-w.xL j<R)
    (hweight : crit q<w.cum .left R) :
    ∀ᵐ c ∂chordal q w,realPt (-R)∉c.trace := by
  obtain ⟨j,hj⟩ := hcover
  have hcover' : ∃ j : Fin w.swap.right.length,w.swap.xR j<R := by
    refine ⟨Fin.cast (N15_3.len_swap_right w).symm j,?_⟩
    rw [N15_3.xR_swap,Fin.cast_cast]
    exact hj
  have h := ae_chordal_avoid_right_mark hq (N15_3.ordered_swap hw) hR hcover'
    (by rw [N15_3.cum_swap_right]; exact hweight)
  rw [N15_3.chordal_swap hq.1 hw] at h
  have h' := ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h
  filter_upwards [h'] with c hc
  intro he
  apply hc
  obtain ⟨t,ht,he⟩ := he
  refine ⟨t,ht,?_⟩
  rw [N1_3.run_cmap,he,N5_4.mirror_realPt,neg_neg]

/-- A chordal curve can visit infinity only if it finishes there. -/
theorem ae_chordal_pole_only_finish {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal q w,pole∈c.trace → c.finish=pole := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hq hw
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hq hw
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal q w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hq hw) hXm.aemeasurable
  rw [he]
  have hM : MeasurableSet {c : Curve | pole∈c.trace → c.finish=pole} := by
    rw [show {c : Curve | pole∈c.trace → c.finish=pole}={c | pole∈c.trace}ᶜ∪{c | c.finish=pole} from by ext c; simp [imp_iff_not_or]]
    exact ((N15_3.measurableSet_mem_trace' pole).compl).union (measurableSet_eq_fun (N1_1.measurable_run 1) measurable_const)
  apply (ae_map_iff hX hM).2
  filter_upwards [hRun.2.2] with ω hg
  intro hp
  have ht := N4_5ZE.life_top_of_pole hg.2 hp
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg.2),N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos (PathMeasurable.good_of_generated hg.2)]
  change (X ω).fromTime 1=pole
  simp [Stage.fromTime,Stage.endPoint,ht]

end IGBlueprint.Lib.N5_2
end EntryAvoid


section PocketMatch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- The negative pocket inverse argument tends to zero at a genuine
interior point of the common physical base. -/
theorem inverse_arg_tendsto {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {D : Window} {y t r : ℝ} (hr : r∈p.side.ray)
    (h0 : p.chart (realPt r)=realPt (t+y))
    (hU : ∀ z∈points D,z+y∈points p.dom) :
    Tendsto (fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y)))
      (𝓝[points D] (t:ℂ)) (𝓝 0) := by
  let f := InverseOn p.chart (closure half)
  have hinv : f (realPt (t+y))=realPt r := by
    rw [←h0]
    exact N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half r)
  have hbase : realPt (t+y)∈closure (onSphere p.dom) :=
    N6_6Region.base_closure hp ⟨realPt r,⟨r,hr,rfl⟩,h0⟩
  have ht : Tendsto (fun z : ℂ=>pt (z+y)) (𝓝[points D] (t:ℂ))
      (𝓝[closure (onSphere p.dom)] (realPt (t+y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ=>pt (z+y)) := OnePoint.continuous_coe.comp (continuous_id.add continuous_const)
      have ht := (hc.continuousAt (x := (t:ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [realPt,Complex.ofReal_add] using ht
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure ⟨z+y,hU z hz,rfl⟩
  have hft : Tendsto (fun z : ℂ=>f (pt (z+y))) (𝓝[points D] (t:ℂ)) (𝓝 (realPt r)) := by
    rw [←hinv]
    exact ((N6_6Branch.inverse_continuous hp) _ hbase).tendsto.comp ht
  have hvt : Tendsto (fun z : ℂ=>localCoord f (z+y)) (𝓝[points D] (t:ℂ)) (𝓝[H] (r:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty (r:ℂ))).tendsto.comp hft
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (pocket_inverse_facts hp).1 (hU z hz)
  have h := (hp.2.2.2.2.2.2.2.2.2.2 r hr).comp hvt
  simpa only [neg_zero,Function.comp_def,f] using h.neg

/-- The actual pocket launch and the ambient identity launch match
throughout a physical comparison flat inside the genuine pocket base. -/
theorem pocket_launch_matches {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {N : Nest} {x : ℝ}
    (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hU : ∀ z∈points N.outer.inside,z+(v-u)∈points p.dom)
    (hbase : ∀ t∈N.outer.flat,realPt (t+v-u)∈p.base) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let A : Launch := ⟨b.word k v θ,id,fun _=>0⟩
    let B : Launch := ⟨d.word k x 0,embedAt (InverseOn p.chart (closure half)) (v-u) x,
      fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+(v-u)))⟩
    A.matchesOn N k B := by
  intro d A B t ht
  have htflat : t∈N.outer.flat := Ioo_subset_Icc_self ht
  have htb : realPt (t+(v-u))∈p.base := by
    rw [show t+(v-u)=t+v-u by ring]
    exact hbase t htflat
  let r := p.realInv (t+(v-u))
  obtain ⟨hreal,hm,hread⟩ := pocket_inverse_base hp
  have hr := (hread _ htb).1
  have hr' := (hread _ htb).2
  have hx0 : p.atReal x=v-u := by rw [Pocket.atReal,h0]; rfl
  have hchart : p.chart (realPt r)=realPt (t+(v-u)) := (N4_5ZE.base_pt hp hr).1.trans (congrArg realPt hr')
  have hwall : B.wall t=r-x := wall_embedAt hreal htb _ _
  have hA : A.wall t=t := rfl
  have hread' := pocket_word_base_read hk hb hp hr hx hx0
  have he : p.atReal r-(v-u)=t := by rw [hr']; ring
  rw [he] at hread'
  refine ⟨?_,?_,?_⟩
  · rw [hA,hwall]
    exact hread'.1.symm
  · exact ⟨0,tendsto_const_nhds,inverse_arg_tendsto hp hr hchart hU⟩
  · intro htM
    rw [hA,hwall] at htM ⊢
    exact (hread'.2 htM).symm

end IGBlueprint.Lib.N5_2
end PocketMatch


section CenterField

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_6FieldCompose IGBlueprint.Lib.N4_6FieldRead IGBlueprint.Lib.N5_2L
open InteractingSLE

/-- The frozen pullback by a horizontal translation gives exactly the
upstream translation-and-height coupling, on every test. -/
theorem translate_pullAdd (x a : ℝ) (H₀ : HField) :
    IsTranslateAddConst x a H₀ (pullAdd hWin (fun z : ℂ=>z+x) (fun _=>a) H₀) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ=>z+x) H := (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun z : ℂ=>z+x) H := fun _ _ _ _ h=>add_right_cancel h
  have hm : MapsTo (fun z : ℂ=>z+x) H H := fun _ hz=>add_real_mem hz x
  obtain ⟨T,hTs,hT,_,hder⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hd hi hm
    (continuousOn_const : ContinuousOn (fun _ : ℂ=>a) H)
  intro φ φ' hφ
  have he : T φ'=φ := by
    ext y
    by_cases hy : y∈H
    · have hz : y-(x:ℂ)∈H := by change 0<(y-(x:ℂ)).im; simpa using hy
      have hh := hder φ' (y-x) hz
      rw [deriv_add_const,deriv_id'',norm_one,one_pow,mul_one,sub_add_cancel,hφ,sub_add_cancel] at hh
      exact hh
    · rw [(T φ').zero_on_compl hy,φ.zero_on_compl hy]
  rw [hT,he,integral_const_mul]

/-- A translated field is uniquely the frozen pullback, including its
specified additive height. -/
theorem translate_eq_pullAdd {x a : ℝ} {H₀ H₁ : HField} (h : IsTranslateAddConst x a H₀ H₁) :
    H₁=pullAdd hWin (fun z : ℂ=>z+x) (fun _=>a) H₀ := by
  ext φ
  let ψ := InteractingSLE.Chart.pushTest (Exist.isConformal_shiftChart x) φ
  have hψ : ∀ z : ℂ,φ z=ψ (z+x) := by
    intro z
    change _=InteractingSLE.Chart.pushTest (Exist.isConformal_shiftChart x) φ (z+x)
    rw [Exist.pushTest_shiftChart_apply,add_sub_cancel_right]
  exact (h ψ φ hψ).trans ((translate_pullAdd x a H₀) ψ φ hψ).symm

/-- Horizontal recentering preserves the exact initial force-word field
law, with the field realized on its given probability space. -/
theorem law_recentered_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {H : Ω → HField}
    (hH : IsGFFWithBoundaryData P H b.value b.changes) (x θ : ℝ) :
    HasLawOn P (fun ω=>pullAdd hWin (fun z : ℂ=>z+x) (fun _=>θ*QuantumZipper.chiC k) (H ω))
      ((b.word k x θ).field k) := by
  obtain ⟨η,ζ,hη⟩ := Exist.exists_isFlowLine_of_thm12_thm13_only N2_3.theorem12 N2_3.theorem13
    hk.1 hk.2 hb (x := x) (θ := θ) hH
  obtain ⟨H',F,W,VL,VR,B,hT,hC,hgen⟩ := hη
  have hS := signed_flow hC hgen
  obtain ⟨-,hC',-⟩ := hS
  have hLaw : HasLawOn P H' ((b.word k x θ).field k) := by
    refine ⟨hC'.2.1.aemeasurable,?_⟩
    exact N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k _) ⟨inferInstance,hC'.2.1,hC'.2.2.1 _ (N4_1.mean_spec' k _)⟩
  have he : H'=fun ω=>pullAdd hWin (fun z : ℂ=>z+x) (fun _=>θ*QuantumZipper.chiC k) (H ω) :=
    funext fun ω=>translate_eq_pullAdd (hT ω)
  rwa [he] at hLaw

end IGBlueprint.Lib.N5_2
end CenterField


section FiniteSimple

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

/-- Positive finite stages have the same simple directed quotient as
their linear capacity parametrization, including the terminal value. -/
theorem finite_path_simple {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T)
    (hi : InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞) ≤ a.life}) : a.path.Simple := by
  let p := finiteStageRaw a hg T
  have hinj : Function.Injective p := by
    intro s t he
    have hbound (u : unitInterval) : ((((T:ℝ)*(u:ℝ)).toNNReal:ℝ≥0):ℝ≥0∞) ≤ a.life := by
      rw [hl,ENNReal.coe_le_coe]
      exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg u.2.2)
    have he' : a.η ((T:ℝ)*(s:ℝ)).toNNReal=a.η ((T:ℝ)*(t:ℝ)).toNNReal := OnePoint.coe_injective he
    have he'' := hi (hbound s) (hbound t) he'
    have he''' := congrArg (fun v : ℝ≥0=>(v:ℝ)) he''
    rw [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg s.2.1),Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg t.2.1)] at he'''
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 hT).ne' he''')
  rw [finite_stage_path_raw hg hT hl]
  exact N4_5B.simple_ofRaw hinj

/-- Almost every ready flowing chord is simple even if a remote
threshold kills it at finite capacity. -/
theorem ae_chordal_simple_ready {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w,c.Simple := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hXm := hRun.1
  have hInj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
  have hMap : chordal k w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hw.1) hXm.aemeasurable
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hw.1
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  rw [hMap]
  apply (ae_map_iff hX N4_5I.measurableSet_simple).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  filter_upwards [hInj,hgen,hE.2.2.2.2] with ω hi hg hp
  by_cases ht : (X ω).life=⊤
  · have hs := N2_8.simpleStage_of hg.2.1 hg.1.1 hp.isForcePath.w_zero hi
    exact (N4_5I.path_good hg.2 hs ht).1
  · have hpos : (X ω).life≠0 := fun he=>hw.2 (hp.isForcePath.threshold_of_eq_zero he)
    exact finite_path_simple hg.2 (ENNReal.toNNReal_pos hpos ht) (ENNReal.coe_toNNReal ht).symm hi

end IGBlueprint.Lib.N5_2
end FiniteSimple


section ConnectedPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A connected subset of a simple path that contains its start and
one later value contains the whole initial subarc to that value. -/
theorem prefix_subset_of_connected {b : Curve} (hb : b.Simple) {E : Set Sph}
    (hE : IsPreconnected E) (hsub : E⊆b.trace) (h0 : b.start∈E)
    {t : ℝ} (ht : t∈unitInterval) (htE : b.run t∈E) : b.run '' Icc 0 t⊆E := by
  let g : Sph → ℝ := fun z=>Classical.epsilon fun r=>r∈unitInterval ∧ b.run r=z
  have hg (z : Sph) (hz : z∈b.trace) : g z∈unitInterval ∧ b.run (g z)=z := Classical.epsilon_spec hz
  have hgb (r : ℝ) (hr : r∈unitInterval) : g (b.run r)=r := by
    have h := hg _ ⟨r,hr,rfl⟩
    exact hb h.1 hr h.2
  have hgc : ContinuousOn g b.trace := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨b.run '' (unitInterval∩C), (isCompact_Icc.inter_right hC).image (N17_2Window.continuous_run b) |>.isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz,hzt⟩
      exact ⟨⟨g z,⟨(hg z hzt).1,hz⟩,(hg z hzt).2⟩,hzt⟩
    · rintro ⟨⟨r,⟨hr,hC'⟩,rfl⟩,hz⟩
      refine ⟨?_,hz⟩
      rw [hgb r hr]
      exact hC'
  have hpre := hE.image g (hgc.mono hsub)
  have hG0 : 0∈g '' E := ⟨b.start,h0,hgb 0 unitInterval.zero_mem⟩
  have hGt : t∈g '' E := ⟨b.run t,htE,hgb t ht⟩
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨z,hz,he⟩ := hpre.ordConnected.out hG0 hGt hr
  rw [←he,(hg z (hsub hz)).2]
  exact hz

end IGBlueprint.Lib.N5_2
end ConnectedPrefix
