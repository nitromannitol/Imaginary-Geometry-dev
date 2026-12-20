import IGBlueprint.Lib.N5_2ContactInput
import IGBlueprint.Lib.N5_2S

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE

/-- An unready word has zero available lifetime, so its completed curve
cannot have a nondegenerate pocket. -/
theorem ae_no_pocket_unready {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u θ : ℝ} {b : Steps} (hu : ¬(b.word k u θ).ready) {h : Ω → HField}
    {A : Ω → Curve} (hA : BoundaryLine k b u θ P h A) :
    ∀ᵐ ω ∂P,∀ p : Pocket, ¬p.ofChord ((A ω).map (translate (-u))) := by
  obtain ⟨-,η,ζ,hF,hAe⟩ := hA
  obtain ⟨h',F,W,VL,VR,B,-,hC,hgen⟩ := hF
  have hE := evolves_flow hC.1
  filter_upwards [hAe,hE.2.2.2.2.2] with ω hAe hp
  have hz : ζ ω=0 := by
    by_contra hn
    have h0 : (0:ℝ≥0∞)<ζ ω := pos_iff_ne_zero.2 hn
    have h := hp.isForcePath.not_threshold (show ((0:ℝ≥0):ℝ≥0∞)<(flowDrive W VL VR ζ ω).life by simpa [flowDrive] using h0)
    rw [hp.isForcePath.w_zero,funext hp.isForcePath.vL_zero,funext hp.isForcePath.vR_zero] at h
    exact hu ⟨word_ordered b k u θ,h⟩
  have hc : A ω=Curve.ofFun (fun _=>pt (η ω 0)) := by
    rw [hAe,completedTrace,hz]
    congr 1
    funext r
    by_cases hr : r<1 <;> simp [hr]
  have hM : ((A ω).map (translate (-u))).trace={translate (-u) (pt (η ω 0))} := by
    rw [hc,map_ofFun continuousOn_const (continuous_translate _)]
    change (Curve.ofFun (fun _=>translate (-u) (pt (η ω 0)))).trace=_
    rw [N4_1.trace_ofFun_closed continuousOn_const]
    exact (show (unitInterval : Set ℝ).Nonempty from ⟨0,unitInterval.zero_mem⟩).image_const _
  intro p hp
  have hsub : (p.arc ((A ω).map (translate (-u)))).trace⊆((A ω).map (translate (-u))).trace := by
    rw [Pocket.arc,N15_1.trace_part _ hp.1 hp.2.1.le hp.2.2.1]
    exact fun z hz=>by obtain ⟨t,ht,rfl⟩ := hz; exact N9_8.run_mem_trace _ _
  have hsimple := hp.2.2.2.2.2.2.2.2.1
  have h0 := hsub (N9_8.run_mem_trace (p.arc ((A ω).map (translate (-u)))) 0)
  have h1 := hsub (N9_8.run_mem_trace (p.arc ((A ω).map (translate (-u)))) 1)
  rw [hM,mem_singleton_iff] at h0 h1
  exact zero_ne_one (hsimple unitInterval.zero_mem unitInterval.one_mem (h0.trans h1.symm))

/-- Node 5.2 from the actual equivalent-launch construction. -/
theorem n5_2_of_launch41 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k u v θ : ℝ) (hk : flowing k) (h41 : N4_6.Launch41 k) (huv : u≠v) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ((b.word k u θ).legal → (b.word k v θ).legal →
      ∀ᵐ ω ∂P,NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω)) ∧
    (∀ᵐ ω ∂P,∀ p : Pocket,StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p) := by
  letI := hP
  obtain ⟨hAm,η₁,ζ₁,h₁,hAe⟩ := hA
  obtain ⟨hBm,η₂,ζ₂,h₂,hBe⟩ := hB
  have hA : BoundaryLine k b u θ P h A := ⟨hAm,η₁,ζ₁,h₁,hAe⟩
  have hB : BoundaryLine k b v θ P h B := ⟨hBm,η₂,ζ₂,h₂,hBe⟩
  constructor
  · intro hu hv
    have hu' := ready_of_legal hu
    have hv' := ready_of_legal hv
    filter_upwards [hAe,hBe,ae_life_top hk.1 hu h₁,ae_life_top hk.1 hv h₂,
      ae_continuousOn h₁,ae_continuousOn h₂,ae_transient hk.1 hu.1 h₁,ae_transient hk.1 hv.1 h₂,
      ae_flow_completion hk hu' h₁,ae_avoid_other_seed hk huv hb hh h₁ h₂,
      ae_start h₁,ae_start h₂,ae_agree hk hb hh h₁ h₂,
      ae_ready_pocket_contact hk h41 huv hb hh hu' hv' hA hB h₁ h₂ hAe hBe]
      with ω hAe hBe htop₁ htop₂ hco₁ hco₂ htr₁ htr₂ hcomp hmiss hstart₁ hstart₂ hag hcontact
    have hr₁ : Regular (η₁ ω) (ζ₁ ω) := ⟨hco₁,htr₁⟩
    have hr₂ : Regular (η₂ ω) (ζ₂ ω) := ⟨hco₂,htr₂⟩
    have eA : (A ω).map (translate (-u))=completedTrace (fun q=>η₁ ω q-u) (ζ₁ ω) := by
      rw [hAe,map_translate_ct hr₁]
    obtain ⟨hreg,hinj,hpos,hzero,hS,hs,hhalf,_,_⟩ := hcomp
    let c := completedTrace (fun q=>η₁ ω q-u) (ζ₁ ω)
    have hf : c.finish=pole := by
      change (completedTrace (fun q=>η₁ ω q-u) (ζ₁ ω)).finish=pole
      rw [completedTrace_eq]
      change (Curve.ofRaw (rawOf (ctFun (fun q=>η₁ ω q-u) (ζ₁ ω)))).finish=pole
      have hraw (r : unitInterval) : rawOf (ctFun (fun q=>η₁ ω q-u) (ζ₁ ω)) r=ctFun (fun q=>η₁ ω q-u) (ζ₁ ω) r := N1_2.ofFun_spec (continuousOn_ctFun hreg) r
      rw [N4_3Rep.finish_ofRaw,hraw]
      change ctFun (fun q=>η₁ ω q-u) (ζ₁ ω) 1=pole
      simp [ctFun,htop₁]
    have hOff : realPt (v-u)∉c.trace := by
      intro he
      obtain ⟨t,ht,he'⟩ := capacity_of_finiteTrace hreg (show pt (↑(v-u):ℂ)∈c.trace from he)
      apply hmiss (by rw [htop₂]; exact ENNReal.zero_lt_top) t ht
      push_cast at he'
      linear_combination he'
    obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec hS hs hf hhalf hOff
    have hstrict (s : Side) (z : ℝ) (hz : z∈s.ray) (hm : realPt (z+v-u)∈p.base) :
        -2<(b.word k v θ).cum s |z| := hv.2 s _ (abs_nonneg z)
    obtain ⟨s,t,hfc,hs',ht',hH,_⟩ := hcontact p (eA.symm ▸ hp.1) (Or.inr hu) hp.2.1 hstrict
    right
    rw [hAe,hBe,htop₁,htop₂]
    have hag' := hag s t hs'.le ht'.le hfc.2.2.1
    rw [htop₁,htop₂] at hfc hag'
    rw [htop₁] at hr₁
    rw [htop₂] at hr₂
    exact firstJoin_of hr₁ hr₂ hstart₁ hstart₂ hfc hH hag'
  · by_cases hu : (b.word k u θ).ready
    · by_cases hv : (b.word k v θ).ready
      · have hcontact := ae_ready_pocket_contact hk h41 huv hb hh hu hv hA hB h₁ h₂ hAe hBe
        apply clause2_of_input hk hb hh (fun x η ζ hF=>ae_transient hk.1 (word_ordered b k x θ) hF)
          h₁ h₂ hAe hBe (Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 h₁)
        filter_upwards [hcontact] with ω hω p hp
        obtain ⟨s,t,hfc,hs,ht,hH,hbank⟩ := hω p hp.1 (Or.inl hp.2.1) hp.2.2.1 hp.2.2.2
        exact ⟨s,t,hs,ht,hfc.2.2.1,hH,hbank⟩
      · exact Eventually.of_forall fun ω p hp=> (hv (ready_of_strict_base (word_ordered b k v θ) hp.1 hp.2.2.1 hp.2.2.2)).elim
    · filter_upwards [ae_no_pocket_unready hu hA] with ω hω p hp
      exact (hω p hp.1).elim

end IGBlueprint.Lib.N5_2
