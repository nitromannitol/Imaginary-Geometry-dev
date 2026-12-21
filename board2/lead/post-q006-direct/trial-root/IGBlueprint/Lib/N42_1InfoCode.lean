import IGBlueprint.Lib.N42_1RecordAgreement
import IGBlueprint.Lib.N21_1DiskJointStop

/-! The closed chart, record code and literal outward information are
mutually Borel readings on the actual continuous history. This permits
conditional laws under the standard Borel code to be stated with exactly
the frozen information sigma field. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1InfoCode

open N42_1OutwardCode N42_1ChartRead N42_1RecordAgreement
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Info := WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)

/-- The continuous restriction to the disclosed closed half-plane can
be recovered even from a total arbitrary pointwise sphere map. -/
theorem exists_maskedChart : ∃ F : SphereMap → C(K,Sph),Measurable F ∧
    ∀ f : SphereMap,ContinuousOn f (closure half) → ∀ z : K,F f z=f z := by
  obtain ⟨F,hF,he⟩ := N4_6ChartCode.exists_continuous_code
    (F:=fun (f : SphereMap) (z : K)=>f z) (fun z=>measurable_pi_apply (z:Sph))
  exact ⟨F,hF,fun f hf z=>he f (continuousOn_iff_continuous_restrict.1 hf) z⟩

def maskedChart : SphereMap → C(K,Sph) := Classical.choose exists_maskedChart

theorem measurable_maskedChart : Measurable maskedChart := (Classical.choose_spec exists_maskedChart).1

/-- The inverse Borel reading of the original outward information. -/
def encodeInfo (a : Info) : RecordCode :=
  (encodeLog a.1,a.2.1,a.2.2.1,a.2.2.2.1,encodeWord a.2.2.2.2.1,a.2.2.2.2.2.1,
    maskedChart a.2.2.2.2.2.2)

theorem measurable_encodeInfo : Measurable encodeInfo :=
  (measurable_encodeLog.comp measurable_fst).prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.fst.prodMk
      ((measurable_encodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk
        (measurable_snd.snd.snd.snd.snd.fst.prodMk
          (measurable_maskedChart.comp measurable_snd.snd.snd.snd.snd.snd))))))

/-- On the actual cursor, this Borel reader reproduces the exact code. -/
theorem encodeInfo_eq {r : RecordCode} {c : Outward} (hr : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) : encodeInfo c.info = r := by
  obtain ⟨hlog,hi,hθ,hp,hw,hd,hF⟩ := hr
  let f : SphereMap := fun z=>if z∈closure half then c.state.chart z else pole
  have hf : ContinuousOn f (closure half) := hc.congr fun z hz=>by simp [f,hz]
  have he : maskedChart f = r.2.2.2.2.2.2 := by
    ext z
    change (Classical.choose exists_maskedChart f) z = _
    rw [(Classical.choose_spec exists_maskedChart).2 f hf z,hF z]
    simp [f,z.2]
  change (encodeLog c.log,c.index,c.state.last,c.state.past,encodeWord c.state.w,c.state.done,maskedChart f)=r
  rw [he,←hlog,←hi,←hθ,←hp,←hw,←hd]

/-- A measurable transformation of a record only reduces the completed
observation sigma field, without requiring a measurable literal record. -/
theorem readSigma_comp_le {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) (F : Ω→X) {g : X→Y} (hg : Measurable g) :
    readSigma P (g∘F) ≤ readSigma P F := by
  apply MeasurableSpace.generateFrom_le
  rintro S ⟨hS,B,hB,hSB⟩
  obtain ⟨T,hT,rfl⟩ := hB
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨hS,F ⁻¹' (g ⁻¹' T),⟨g ⁻¹' T,hg hT,rfl⟩,hSB⟩

/-- The actual full information and its Borel code induce precisely the
same completed observation at every almost-sure continuous stage. -/
theorem readSigma_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→RecordCode} {c : Ω→Outward}
    (hm : ∀ᵐ ω ∂P,Matches (R ω) (c ω) ∧ ContinuousOn (c ω).state.chart (closure half) ∧
      ∀ e∈(c ω).log,continuousEvent e) :
    readSigma P R = readSigma P (Outward.info∘c) := by
  have h1 : decodeInfo∘R=ᵐ[P] Outward.info∘c := hm.mono fun ω h=>info_eq h.1 h.2.2
  have h2 : encodeInfo∘(Outward.info∘c)=ᵐ[P] R := hm.mono fun ω h=>encodeInfo_eq h.1 h.2.1
  apply le_antisymm
  · rw [←N21_1Pair.disk_readSigma_congr h2]
    exact readSigma_comp_le P _ measurable_encodeInfo
  · rw [←N21_1Pair.disk_readSigma_congr h1]
    exact readSigma_comp_le P _ measurable_decodeInfo

/-- The safe/unsafe option observation transports through the exact
literal-information reader, retaining the same unsafe outcome. -/
theorem recover_safe_info {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {x : Ω→X} {R : Ω→RecordCode} {c : Ω→Outward} {S : Ω→Prop}
    (h : Recovers P x (fun ω=>if S ω then some (R ω) else none))
    (hm : ∀ᵐ ω ∂P,Matches (R ω) (c ω) ∧ ∀ e∈(c ω).log,continuousEvent e) :
    Recovers P x (fun ω=>if S ω then some ((c ω).info) else none) := by
  let F : Option RecordCode → Option Info := Option.map decodeInfo
  have hF : Measurable F := by
    let r0 : RecordCode := (encodeLog [],0,0,Curve.const pole,encodeWord ⟨[],[]⟩,false,ContinuousMap.const K pole)
    have he : F = fun o=>if o.isSome then some (decodeInfo (o.getD r0)) else none := by
      funext o
      cases o <;> rfl
    rw [he]
    exact Measurable.ite (measurable_isSome (measurableSet_singleton true))
      (N21_3.measurable_some_comp (measurable_decodeInfo.comp (N21_1Pair.measurable_option_getD r0))) measurable_const
  obtain ⟨hx,f,hf,he⟩ := h
  refine ⟨hx,F∘f,hF.comp hf,?_⟩
  filter_upwards [he,hm] with ω hEq hM
  change F (f (x ω)) = _
  rw [hEq]
  by_cases hs : S ω <;> simp [F,hs,info_eq hM.1 hM.2]

end IGBlueprint.Lib.N42_1InfoCode

#print axioms IGBlueprint.Lib.N42_1InfoCode.encodeInfo_eq
#print axioms IGBlueprint.Lib.N42_1InfoCode.readSigma_eq
#print axioms IGBlueprint.Lib.N42_1InfoCode.recover_safe_info
