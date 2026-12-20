import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N5_2X
import IGBlueprint.Lib.N5_2Y

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The Borel path read from the lifetime and the driving history.
The auxiliary stage stores only the observations needed by the
measurable curve constructor. -/
def historyTraceStage (p : ℝ≥0∞ × (ℝ≥0 → ℝ)) : Stage :=
  ⟨⟨fun _=>0,fun _ _ _=>0,p.1⟩,StageLaw.creg (LP.drivingTrace p).2⟩

theorem measurable_historyTraceStage : Measurable historyTraceStage := by
  have hη : Measurable (fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => StageLaw.creg (LP.drivingTrace p).2) :=
    StageLaw.measurable_creg fun t=>(measurable_pi_apply t).comp (measurable_snd.comp LP.measurable_drivingTrace)
  have hd : Measurable (fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => (historyTraceStage p).toDrive) := by
    apply StageLaw.measurable_of_comap
    refine measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk ?_))
    have he : (fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => decide (Continuous (historyTraceStage p).W ∧ ∀ s i,Continuous ((historyTraceStage p).V s i)))=fun _=>true :=
      funext fun p=>decide_eq_true ⟨continuous_const,fun _ _=>continuous_const⟩
    rw [he]
    exact measurable_const
  apply StageLaw.measurable_of_comap
  refine hd.prodMk (hη.prodMk ?_)
  have he : (fun p : ℝ≥0∞ × (ℝ≥0 → ℝ)=>decide (Continuous (historyTraceStage p).η))=fun _=>true :=
    funext fun p=>decide_eq_true (StageLaw.continuous_creg _)
  rw [he]
  exact measurable_const

def historyCurve (p : ℝ≥0∞ × (ℝ≥0 → ℝ)) := Curve.ofRaw (PathMeasurable.raw (historyTraceStage p))

theorem measurable_historyCurve : Measurable historyCurve :=
  PathMeasurable.measurable_path'.comp measurable_historyTraceStage

/-- The curve of any regular available generating trace is determined
by the driver restricted to the strict preterminal interval, including
its terminal point when the lifetime is finite. -/
theorem historyCurve_eq_completed {W W' : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace W ζ η) (hw : ContinuousOn W {t | (t:ℝ≥0∞)<ζ})
    (h0 : W 0=0) (hr : Regular η ζ)
    (he : ∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ → W' t=W t) :
    historyCurve (ζ,W')=completedTrace η ζ := by
  let a := historyTraceStage (ζ,W')
  have hl : a.life=ζ := rfl
  have hdt := congrArg Prod.snd (LP.drivingTrace_eq hη hw h0 he)
  have hcap : a.η=fun t : ℝ≥0=>η (min (t:ℝ≥0∞) ζ).toNNReal := by
    change StageLaw.creg (LP.drivingTrace (ζ,W')).2=_
    rw [hdt,StageLaw.creg_eq (Exist.continuous_trace_min hr.1)]
  have hcont : Continuous a.η := StageLaw.continuous_creg _
  have hend : Tendsto (fun t=>pt (a.η t)) atTop (𝓝 a.endPoint) := by
    unfold Stage.endPoint
    rw [hl]
    split_ifs with ht
    · simpa only [hcap,ht,min_eq_left le_top,ENNReal.toNNReal_coe,Function.comp_def] using hr.2 ht
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ζ.toNNReal] with t ht'
      have hz : ζ≤(t:ℝ≥0∞) := by rw [←ENNReal.coe_toNNReal ht]; exact ENNReal.coe_le_coe.2 ht'
      rw [hcap]
      change pt (η (min (ζ.toNNReal:ℝ≥0∞) ζ).toNNReal)=pt (η (min (t:ℝ≥0∞) ζ).toNNReal)
      rw [min_eq_right hz,min_eq_left ENNReal.coe_toNNReal_le_self,ENNReal.toNNReal_coe]
  have hgood : a∈PathMeasurable.good := by
    refine ⟨hcont,fun m=>?_⟩
    rw [←PathMeasurable.endPt_eq hcont,Metric.tendsto_atTop] at hend
    obtain ⟨N0,hN0⟩ := hend (1/((m:ℝ)+1)) (by positivity)
    refine ⟨⌈(N0:ℝ)⌉₊,fun q hq=>(hN0 _ ?_).le⟩
    have hq0 : (0:ℝ)≤q := le_trans (Nat.cast_nonneg _) hq
    rw [ge_iff_le,Real.le_toNNReal_iff_coe_le hq0]
    exact (Nat.le_ceil _).trans hq
  change Curve.ofRaw (PathMeasurable.raw a)=_
  rw [←PathMeasurable.path_eq_raw hgood]
  unfold Stage.path completedTrace
  congr 1
  funext t
  by_cases ht : t<1
  · simp only [Stage.fromTime,ht,if_pos,hcap]
    rw [min_comm]
  · simp only [Stage.fromTime,ht,if_neg,Stage.endPoint,hl]
    by_cases hζ : ζ=⊤
    · simp [hζ]
    · simp [hζ,hcap,ENNReal.coe_toNNReal hζ]

/-- A boundary line with any lifetime, moved to its own root, and its
actual moved field have the paired law. This uses the common Borel
history graph of the two couplings. -/
theorem pathOf_boundary_all {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0<k) {b : Steps}
    {x θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {A : Ω → Curve}
    (hA : BoundaryLine k b x θ P h A) :
    ∃ h' : Ω → HField,
      (∀ ω,IsTranslateAddConst x (θ*QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      PathOf k (b.word k x θ) P h' (fun ω=>(A ω).map (translate (-x))) := by
  obtain ⟨-,η,ζ,hF,hAe⟩ := hA
  let w := b.word k x θ
  have hw := word_ordered b k x θ
  have htr := ae_transient hk hw hF
  have hco := ae_continuousOn hF
  obtain ⟨h',F,W,VL,VR,B,hT,hC,hgen⟩ := hF
  have hS := signed_flow hC hgen
  obtain ⟨-,hC',-⟩ := hS
  obtain ⟨e,X,h₂,F₂,B₂,hP₂,hXm,hC₂,hr₂,hLaw⟩ := N2_3.isCoupledLaw_data (N4_1.coupled_spec hk hw)
  letI := hP₂
  have hdet : LP.HasFieldDeterminedHistories.{0} k w.xL w.xR w.ρL w.ρR :=
    Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hk hw
  obtain ⟨Ψ,hΨ,g₁,g₂⟩ := Determination.exists_common_graph hdet hC' hC₂
  let G : HField → Curve × HField := fun f=>(historyCurve ((Ψ f).1,(Ψ f).2.1),f)
  have hG : Measurable G :=
    (measurable_historyCurve.comp ((measurable_fst.comp hΨ).prodMk
      (measurable_fst.comp (measurable_snd.comp hΨ)))).prodMk measurable_id
  have he₁ : (fun ω=>((A ω).map (translate (-x)),h' ω)) =ᵐ[P] G ∘ h' := by
    filter_upwards [hAe,hco,htr,g₁,hC.1.2.2.2.2,hgen] with ω hAω hc ht hg hp hη
    apply Prod.ext
    · change (A ω).map (translate (-x)) = historyCurve ((Ψ (h' ω)).1,(Ψ (h' ω)).2.1)
      rw [hAω,map_translate_ct ⟨hc,ht⟩ x,hg.1]
      symm
      exact historyCurve_eq_completed hη hp.2.2.2.1 hp.1 (regular_sub_any ⟨hc,ht⟩ x) (fun t ht=>(hg.2 t ht).1)
    · rfl
  have he₂ : (fun ω=>((X ω).path,h₂ ω)) =ᵐ[e.law] G ∘ h₂ := by
    filter_upwards [g₂,hr₂] with ω hg hreg
    apply Prod.ext
    · change (X ω).path=historyCurve ((Ψ (h₂ ω)).1,(Ψ (h₂ ω)).2.1)
      rw [hg.1]
      have ha := hreg.2.1
      have he : (X ω).path=completedTrace (X ω).η (X ω).life := by
        unfold Stage.path completedTrace
        congr 1
        funext t
        by_cases ht : t<1
        · simp only [Stage.fromTime,ht,if_pos]
          rw [min_comm,N2_3.eta_min ha]
        · simp [Stage.fromTime,ht,Stage.endPoint]
      rw [he]
      exact (historyCurve_eq_completed ha.1 hreg.1.1.continuousOn hreg.2.2.1
        ⟨ha.1.2.1,ha.2.2.2⟩ (fun t ht=>(hg.2 t ht).1)).symm
    · rfl
  refine ⟨h',hT,⟨(hG.comp hC'.2.1).aemeasurable.congr he₁.symm,?_⟩⟩
  unfold paired
  rw [hLaw,AEMeasurable.map_map_of_aemeasurable,Measure.map_congr he₁]
  · change P.map (G ∘ h')=e.law.map (fun ω=>((X ω).path,h₂ ω))
    rw [Measure.map_congr he₂,←Measure.map_map hG hC'.2.1,←Measure.map_map hG hC₂.2.1,Determination.map_field_eq hC' hC₂]
  · refine ⟨fun a => (Curve.ofRaw (PathMeasurable.raw a.1),a.2),
      PathMeasurable.measurable_path'.comp measurable_fst |>.prodMk measurable_snd,?_⟩
    have hg : ∀ᵐ a ∂e.law.map (fun ω => (X ω,h₂ ω)),a∈N4_1.Good2 :=
      (ae_map_iff (hXm.prodMk hC₂.2.1).aemeasurable N4_1.measurableSet_Good2).2
        (hr₂.mono fun ω hω=>N4_1.good2_of_generated hω.2.1 (h₂ ω))
    filter_upwards [hg] with a ha
    rw [PathMeasurable.path_eq_raw ha.1]
  · exact (hXm.prodMk hC₂.2.1).aemeasurable

end IGBlueprint.Lib.N5_2
