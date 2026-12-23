import IGBlueprint.Lib.N47_2FinLawOne
import IGBlueprint.Lib.N47_2FinLawOut
import IGBlueprint.Lib.N17_1FinSplit
import IGBlueprint.Lib.N27_5FinLRImg

/-!
# Node 47.2, step `LawStep`: the cells given the two walks

`GoodAt.mix`: the good laws are closed under mixtures. `fixStep`: **the cells for fixed step data.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (tipPlan tipSteps)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq measurable_mapOn)

variable {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {c : Cod}

theorem Cod.ar_cont (c : Cod) : ContinuousOn c.ar H := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact c.2.1.2.continuous.congr fun z => (N29_8Plane.ext0_eq _ z.2).symm

/-- The field of a code depends measurably on the field. -/
theorem Rel.meas_act (hc : Rel K p L R n c) : Measurable (c.act K) := by
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := hWin) (V := hWin) (fun _ => c.f) (fun _ z => -chi (dual K) * c.ar z)
    (fun _ => hc.hol) (fun _ => hc.geom.ginj.mono subset_closure) (fun _ => hc.up) (fun _ _ => measurable_const)
    (fun _ => continuousOn_const.mul c.ar_cont) fun _ _ => measurable_const
  have h2 : Measurable (signedIn (dual K)) := by
    rw [funext (N42_3Fin.signedIn_eq (dual K))]
    exact InteractingSLE.Sec7.StripSysField.measurable_returnField _ _
  exact h2.comp (h1.comp (measurable_id.prodMk (measurable_const (a := ()))))

section
attribute [-instance] IGBlueprint.curveTopology
theorem meas_half : MeasurableSet {c : Curve | c.trace ⊆ closure half} := (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
end

theorem meas_joint (w : Word) : Measurable fun g : HField => jointGraph ((K, w), g) :=
  N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk measurable_id)

/-- The graph of a field with the law of a word lies in the closed half-plane. -/
theorem graph_half (hK : 0 < K) {w : Word} (hw : w.legal) : ∀ᵐ g ∂w.field K, (jointGraph ((K, w), g)).trace ⊆ closure half := by
  have h1 := (N47_2Fin.Wal.jointGraph_spec.2 K w hK hw.1).2
  have h2 : ∀ᵐ q ∂paired K w, q.1.trace ⊆ closure half := by
    have h3 : ∀ᵐ c ∂chordal K w, c.trace ⊆ closure half := by
      filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h1 h2
      obtain ⟨a, ha, rfl⟩ := h2 h1
      exact N4_1.trace_path_subset ha.1
    rw [← N6_3.paired_fst hK hw.1] at h3
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  have hS := meas_half
  rw [← N37_3.paired_snd hK hw.1]
  refine (ae_map_iff measurable_snd.aemeasurable (hS.preimage (meas_joint w))).2 ?_
  filter_upwards [h1, h2] with q h3 h4
  exact h3 ▸ h4

theorem meas_out (K : ℝ) (p : Word × ℝ) : Measurable (out K p) := by
  have h2 : Measurable (signedIn (dual K)) := by
    rw [funext (N42_3Fin.signedIn_eq (dual K))]
    exact InteractingSLE.Sec7.StripSysField.measurable_returnField _ _
  exact (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp ((meas_joint _).comp h2)

/-- The relation of the piece and the field with a measurable map of curves. -/
def Drm (K : ℝ) (p : Word × ℝ) (c : Cod) (h : HField) : Prop :=
  c.cham.piece (out K p h) = mapOn (c.sp ∘ exchange) (closure half) (jointGraph ((K, c.v), c.act K h))

theorem Rel.meas_drm (hc : Rel K p L R n c) : MeasurableSet {h | Drm K p c h} :=
  measurableSet_eq_fun ((N17_1Fin.measurable_piece _).comp (meas_out K p))
    ((measurable_mapOn isClosed_closure.isCompact ((sp_cont c).comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange)).comp
      ((meas_joint _).comp hc.meas_act))

theorem Rel.drm_iff (hK : 0 < K) (hc : Rel K p L R n c) {ν : Measure HField} (h : HasLawOn ν (c.act K) (c.v.field K)) :
    ∀ᵐ g ∂ν, (Drm K p c g ↔ Drn K p c g) := by
  have h1 := graph_half hK hc.leg
  rw [← h.2] at h1
  filter_upwards [ae_of_ae_map h.1 h1] with g h2
  unfold Drm Drn
  rw [mapOn_eq h2]

/-- **The good laws are closed under mixtures.** -/
theorem GoodAt.mix (hK : 0 < K) {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] (θ : Kernel Ω HField) [IsMarkovKernel θ]
    (h : ∀ᵐ ω ∂ρ, GoodAt K p L R (θ ω)) : GoodAt K p L R (θ ∘ₘ ρ) := by
  have hb : ∀ S : Set HField, MeasurableSet S → (θ ∘ₘ ρ) S = ∫⁻ ω, θ ω S ∂ρ := fun S hS =>
    Measure.bind_apply hS (Kernel.measurable _).aemeasurable
  have h1 : ∀ n, Btw L R n → ∀ c, Rel K p L R n c → ∀ B : Set HField, MeasurableSet B → (θ ∘ₘ ρ) (c.act K ⁻¹' B) = c.v.field K B := by
    intro n hn c hc B hB
    rw [hb _ (hc.meas_act hB), show c.v.field K B = ∫⁻ _, c.v.field K B ∂ρ by simp]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [← (hω.law n hn c hc).1.2, Measure.map_apply hc.meas_act hB]
  have hlaw : ∀ n, Btw L R n → ∀ c, Rel K p L R n c → HasLawOn (θ ∘ₘ ρ) (c.act K) (c.v.field K) := fun n hn c hc =>
    ⟨hc.meas_act.aemeasurable, by ext B hB; rw [Measure.map_apply hc.meas_act hB, h1 n hn c hc B hB]⟩
  refine ⟨?_, fun n hn c hc => ⟨hlaw n hn c hc, ?_⟩, fun S hS c hc => ?_⟩
  · obtain ⟨ω, hω⟩ := h.exists
    exact hω.ex
  · have h2 : ∀ᵐ g ∂(θ ∘ₘ ρ), Drm K p c g := by
      rw [ae_iff]
      have h3 : MeasurableSet {g | ¬ Drm K p c g} := hc.meas_drm.compl
      rw [hb _ h3]
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      filter_upwards [h] with ω hω
      obtain ⟨h4, h5⟩ := hω.law n hn c hc
      have h6 : ∀ᵐ g ∂θ ω, Drm K p c g := by
        filter_upwards [hc.drm_iff hK h4, h5] with g h7 h8 using h7.2 h8
      exact ae_iff.1 h6
    filter_upwards [h2, hc.drm_iff hK (hlaw n hn c hc)] with g h3 h4 using h4.1 h3
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hsets
    have hm : ∀ i : S, Measurable ((c i).act K) := fun i => (hc i i.2).meas_act
    rw [hb _ (Finset.measurableSet_biInter _ fun i hi => hm i (hsets i hi)),
      Finset.prod_congr rfl fun (i : S) hi => h1 i (hS i i.2) (c i) (hc i i.2) (sets i) (hsets i hi),
      show ∏ i ∈ T, (c i).v.field K (sets i) = ∫⁻ _, ∏ i ∈ T, (c i).v.field K (sets i) ∂ρ by simp]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.1 (hω.ind S hS c hc)) T hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← (hω.law i (hS i i.2) _ (hc i i.2)).1.2, Measure.map_apply (hm i) (hsets i hi)]

/-- **The cells for fixed step data.** -/
theorem fixStep : FixStep := by
  intro K p hK ha θ hθ hθe
  have hK0 : 0 < K := by linarith
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hb : (tipB K p).valid := N47_2Fin.tipSteps_valid _ _
  have hP1 : IsProbabilityMeasure (tipB K p).law := (N47_2Fin.gff_of_law hb).1
  obtain ⟨X, E, S, hP, hlaw⟩ := exists_setting hK hb ha
  have hgood := knl_good hK p ha S hP hlaw
  have hE : IGHistories (dual K) (tipB K p) (tipB K p).law (fun ω => ω) E := fun s hs => ⟨S.hist s hs, S.reg s hs⟩
  have hF := aem_wks hK hb ha
  set P := (tipB K p).law with hPd
  set F := hF.mk (wks K (tipB K p)) with hFd
  have eF : wks K (tipB K p) =ᵐ[P] F := hF.ae_eq_mk
  -- the walks are fixed by their histories
  have hfix : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂N17_1Fin.walkKer (dual K) (tipB K p) P E ω₀, F ω = F ω₀ := by
    filter_upwards [hP, N15_1.fixed_walks hE, CondKernelAe.ae_ae_condExpKernel (m := N15_1.walksPast (dual K) (tipB K p) E) hP,
      CondKernelAe.ae_ae_condExpKernel (m := N15_1.walksPast (dual K) (tipB K p) E) eF, eF] with ω₀ h0 h1 h2 h3 h4
    rw [N17_1Fin.walkKer_apply]
    filter_upwards [h1, h2, h3] with ω h5 h6 h7
    rw [← h7, ← h4]
    have h8 := h6.tri
    have h9 := h0.tri
    refine Prod.ext ?_ ?_
    · refine N17_1Fin.chord_ext h8.sL h9.sL h8.hL h9.hL ?_
      rw [h6.lft, h0.lft]
      have := h5.2
      rw [N15_1.walk_left, N15_1.walk_left] at this
      exact this
    · refine N17_1Fin.chord_ext h8.sR h9.sR h8.hR h9.hR ?_
      rw [h6.rgt, h0.rgt]
      have := h5.1
      rw [N15_1.walk_right, N15_1.walk_right] at this
      exact this
  have hη : N17_1Fin.walkKer (dual K) (tipB K p) P E ∘ₘ P = P := by
    ext B hB
    rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,
      ← CondKernelAe.lintegral_condExpKernel (m := N15_1.walksPast (dual K) (tipB K p) E) hB]
    exact lintegral_congr fun ω => by rw [N17_1Fin.walkKer_apply]
  have hmk : IsMarkovKernel (N17_1Fin.walkKer (dual K) (tipB K p) P E) := by unfold N17_1Fin.walkKer; infer_instance
  obtain ⟨θ', h1, h2, h3⟩ := N17_1Fin.kernel_fine (P := P) hF.measurable_mk measurable_id (N17_1Fin.walkKer (dual K) (tipB K p) P E) hη hfix
    (R := fun x ν => GoodAt K p x.1 x.2 ν)
    (fun x ρ hρ h => by
      have : IsMarkovKernel ((N17_1Fin.walkKer (dual K) (tipB K p) P E).map id) := Kernel.IsMarkovKernel.map _ measurable_id
      exact GoodAt.mix hK0 _ h) (by
      filter_upwards [hgood, eF] with ω h1 h2
      have h2' : (hF.mk (wks K (tipB K p))) ω = wks K (tipB K p) ω := h2.symm
      rw [Kernel.map_id, N17_1Fin.walkKer_apply, h2']
      exact h1)
  have eM : P.map (wks K (tipB K p)) = P.map F := Measure.map_congr eF
  have eM2 : P.map (fun h => (wks K (tipB K p) h, h)) = P.map (fun h => (F h, id h)) := Measure.map_congr (eF.mono fun ω h => by
    show (wks K (tipB K p) ω, ω) = (F ω, ω)
    rw [h])
  have hFm : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.measurable_mk.aemeasurable).2 inferInstance
  have h4 : P.map F ⊗ₘ θ = P.map F ⊗ₘ θ' := by rw [← h2, ← eM2, hθe, eM]
  have h5 := Kernel.ae_eq_of_compProd_eq h4
  have h6 : ∀ᵐ x ∂P.map F, GoodAt K p x.1 x.2 (θ x) := by
    filter_upwards [h3, h5] with x h7 h8
    rw [h8]; exact h7
  filter_upwards [ae_of_ae_map hF.measurable_mk.aemeasurable h6, eF] with ω h7 h8
  rw [h8]
  exact h7

end IGBlueprint.Lib.N47_2FinLaw
