import IGBlueprint.Lib.N62_4FirstMerge
import IGBlueprint.Lib.N62_4ProbeLaw
import IGBlueprint.Lib.N5_2ContactInput
import IGBlueprint.Lib.N62_4FarCutoff

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 N7_1N
open InteractingSLE.PiecewiseConstantBoundaryData

/-- A fixed genuine far probe merges in every eligible pocket whose base
and late holder arc avoid the finite marked region. Its complete physical
trace lies in the common prescribed exterior region. -/
theorem ae_far_merge {k : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {w : Word} (hw : w.ready)
    {s : Side} {x R : ℝ} (hx : x∈s.ray) (hx0 : x≠0)
    (hX : ∀ r,x∈r.ray → Far w r x) (hxm : x∉w.marks)
    (hg : w.total s∈Ioo (-2) 0) (hm : -2<w.total s.opp)
    (hR : ∀ y : ℝ,R < |y| → y∉w.marks ∧ ∀ r,Far w r y) :
    ∀ᵐ z ∂paired k w,z.1.finish=pole → ∀ p : Pocket,
      p.ofChord z.1 → p.last<1 → realPt x∈p.base →
      (∀ y∈p.base,R < |(value y).re|) →
      (∀ r∈Ico p.first 1,R<‖value (z.1.run r)‖) →
      Disjoint (closure (onSphere p.dom)) (pt '' closedBall (0:ℂ) R) →
      let d := physicalProbe k w x z.2
      d.Simple ∧ d.finish=pole ∧ Disjoint d.trace (pt '' closedBall (0:ℂ) R) ∧ mergesAfter 0 z.1 d := by
  let P := paired k w
  let b := N7_1H.stepsOf k w
  haveI : IsProbabilityMeasure P := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have hb := N7_1H.stepsOf_valid k w
  have hh := gff_paired_steps hk.1 hw.1
  have hu : (b.word k 0 0).ready := by
    apply N61_1.ready_of (norm_word hk.1 hw.1).1
    intro r
    change -2<(fw k w).cum r 0
    rw [(norm_word hk.1 hw.1).2.1]
    have hn := hw.2
    rw [N15_1.threshold_iff_cum] at hn
    cases r
    · exact not_le.1 (fun h=>hn (Or.inl h))
    · exact not_le.1 (fun h=>hn (Or.inr h))
  have hv : (b.word k x 0).ready := far_probe_ready hk.1 hw.1 hx hx0 hX hxm hg hm
  obtain ⟨hA,hB⟩ := paired_boundaryLines hk hw.1 x
  let B := fun z : Curve × HField=>physicalProbe k w x z.2
  obtain ⟨hAm,η₁,ζ₁,h₁,hAe⟩ := hA
  obtain ⟨hBm,η₂,ζ₂,h₂,hBe⟩ := hB
  have hA : BoundaryLine k b 0 0 P Prod.snd Prod.fst := ⟨hAm,η₁,ζ₁,h₁,hAe⟩
  have hB : BoundaryLine k b x 0 P Prod.snd B := ⟨hBm,η₂,ζ₂,h₂,hBe⟩
  have hcontact := ae_ready_pocket_contact hk h41 (Ne.symm hx0) hb hh hu hv hA hB h₁ h₂ hAe hBe
  have hagree := ae_agree hk hb hh h₁ h₂
  have htop := ae_probe_top_after_safe_contact hk hb (η₁ := η₁) hv h₂
  have hCO₁ := ae_flow_completion hk hu h₁
  have hCO₂ := ae_flow_completion hk hv h₂
  filter_upwards [hcontact,hagree,htop,hCO₁,hCO₂,hAe,hBe,ae_start h₁,ae_start h₂,
    ae_continuousOn h₂,ae_transient hk.1 hv.1 h₂] with z hcontact hagree htop hCO₁ hCO₂ hAe hBe h0₁ h0₂ hc₂ htr₂
  intro hfin p hp hpl hbase hfarB hfarT hfarP
  simp only [Complex.ofReal_zero,sub_zero] at hCO₁
  obtain ⟨hr₁,hi₁,hpos₁,-,hs₁,-,-,-,-⟩ := hCO₁
  obtain ⟨hr₂',hi₂',hpos₂,hzero₂,hs₂',hstart₂',hhalf₂',-,-⟩ := hCO₂
  have hTop₁ : ζ₁ z=⊤ := by
    by_contra hne
    rw [hAe,completedTrace_eq] at hfin
    change (Curve.ofRaw (rawOf (ctFun (η₁ z) (ζ₁ z)))).finish=pole at hfin
    have hraw := N1_2.ofFun_spec (continuousOn_ctFun hr₁)
    rw [N4_3Rep.finish_ofRaw] at hfin
    have heRaw : rawOf (ctFun (η₁ z) (ζ₁ z)) 1=ctFun (η₁ z) (ζ₁ z) 1 := hraw 1
    rw [heRaw] at hfin
    change ctFun (η₁ z) (ζ₁ z) 1=pole at hfin
    simp [ctFun,hne] at hfin
    exact OnePoint.coe_ne_infty _ hfin
  rw [N7_1L.map_translate_zero] at hcontact
  have hstrict (r : Side) (y : ℝ) (hy : y∈r.ray) (hyB : realPt (y+x-0)∈p.base) : -2<(b.word k x 0).cum r |y| := by
    have hfar : R < |y+x| := by simpa [realPt,N4_1.value_pt] using hfarB _ hyB
    have hRead := hR _ hfar
    exact far_probe_strict_read hk.1 hw.1 hx hy (fun hn=>hRead.1 (hn ▸ (Or.inl rfl : (0:ℝ)∈w.marks)))
      (fun r _=>hRead.2 r) hRead.1 hg hm
  obtain ⟨u,v,hfc,huv,hvv,hH,hbank⟩ := hcontact p hp (Or.inl hpl) (by simpa using hbase) hstrict
  simp only [Complex.ofReal_zero,sub_zero] at hbank
  have hag := hagree u v huv.le hvv.le hfc.2.2.1
  rw [hTop₁] at hr₁ hi₁ hag hfc hAe
  have hClock := contact_clock_in_pocket hr₁ (fun a b h=>hi₁ (show (a:ℝ≥0∞)≤⊤ from le_top) (show (b:ℝ≥0∞)≤⊤ from le_top) h) (hAe ▸ hp) hbank
  have hSafe (t : ℝ≥0) (ht : u≤t) (y : ℝ) (hy : η₁ z t=(y:ℂ)) :
      (y≤x → leftLim b.value y<lam k) ∧ (x≤y → -lam k<rightLim b.value y) := by
    let r := capacityClock (η₁ z) ⊤ t
    have hr : (r:ℝ)<1 := (capacityClock_lt_one hr₁ hi₁ ENNReal.zero_lt_top (t:=t) le_top).2 ENNReal.coe_lt_top
    have hr' : p.first≤(r:ℝ) := hClock.1.le.trans (capacityClock_mono _ _ ht)
    have hrEq := capacityClock_run hr₁ (clock_pos hr₁) (t:=t) le_top
    rw [hy] at hrEq
    have hfar : R < |y| := by
      have he := hfarT r ⟨hr',hr⟩
      rw [hAe,hrEq] at he
      simpa [realPt,N4_1.value_pt,Complex.norm_real,Real.norm_eq_abs] using he
    have hRead := hR _ hfar
    exact far_probe_safe hk.1 hw.1 hx (fun hn : y=0=>hRead.1 (hn.symm ▸ (Or.inl rfl : (0:ℝ)∈w.marks)))
      (fun r _=>hRead.2 r) hRead.1 hg hm
  have hTop₂ := htop u v hag hSafe
  rw [hTop₂] at hag hfc hBe hc₂ htr₂ hr₂' hi₂' hhalf₂' hstart₂'
  have hr₂ : Regular (η₂ z) ⊤ := ⟨hc₂,htr₂⟩
  have hi₂ : Function.Injective (η₂ z) := fun a b he=>hi₂' (show (a:ℝ≥0∞)≤⊤ from le_top) (show (b:ℝ≥0∞)≤⊤ from le_top) (by change η₂ z a-(x:ℂ)=η₂ z b-(x:ℂ); rw [he])
  have hBmap : B z=(completedTrace (fun t=>η₂ z t-x) ⊤).map (translate x) := by
    have e := map_translate_ct hr₂' (-x)
    have e2 : (fun t=>(η₂ z t-(x:ℂ))-((-x:ℝ):ℂ))=η₂ z := by
      funext t; push_cast; ring
    have e3 : (-((-x:ℝ):ℂ))=(x:ℂ) := by push_cast; ring
    rw [e2,e3] at e
    exact hBe.trans e.symm
  have htrace₂ : (B z).trace⊆closure half := by
    rw [hBmap,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
    rintro _ ⟨y,hy,rfl⟩
    exact N5_2L.translate_closure (by simp) (hhalf₂' hy)
  have hstart₂ : (B z).start=realPt x := by
    rw [hBmap,(N59_2.map_endpoints (N5_2.continuous_translate _).continuousOn).1,hstart₂']
    change pt (0+(x:ℂ))=pt (x:ℂ)
    rw [zero_add]
  let K : Set Sph := (pt '' closedBall (0:ℂ) R)ᶜ
  have hP : closure (onSphere p.dom)⊆K := fun y hy hbad=>disjoint_left.1 hfarP hy hbad
  have hTail : (completedTrace (η₁ z) ⊤).run '' Icc p.first 1⊆K := by
    rintro _ ⟨r,hr,rfl⟩ ⟨y,hy,he⟩
    rcases hr.2.lt_or_eq with hlt|heq
    · have h := hfarT r ⟨hr.1,hlt⟩
      rw [hAe,←he] at h
      exact h.not_ge (by simpa [mem_closedBall,dist_zero_right,N4_1.value_pt] using hy)
    · rw [heq,ct_run_one hr₁] at he
      exact OnePoint.coe_ne_infty y he
  have h := first_merge_far hr₁ hr₂ h0₁ h0₂ (fun a b h=>hi₁ (show (a:ℝ≥0∞)≤⊤ from le_top) (show (b:ℝ≥0∞)≤⊤ from le_top) h) hi₂ hfc hH hag
    (hAe ▸ hp) hbank (hBe ▸ htrace₂) (hBe ▸ (hstart₂.symm ▸ hbase)) hP hTail
  rw [←hAe,←hBe] at h
  exact ⟨h.1,h.2.1,disjoint_left.2 fun y hy hnot=>h.2.2.1 hy hnot,h.2.2.2⟩

end IGBlueprint.Lib.N62_4
