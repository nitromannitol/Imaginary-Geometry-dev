import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N27_3ShoreWordMeas
import IGBlueprint.Lib.N27_4_PocketLaw
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-! The measurable tests behind the curve of the incoming line in the chart: the
curve is read from the chart field, and on each nest a measurable condition on
the record and the field says that the reference graph reads its segment. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_3

open InteractingSLE LocalExt

/-- A property which holds under the conditional law of the transformed field,
whenever that law carries it, holds for the actual field. -/
theorem ae_of_ae_condDistrib {α β γ : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [IsFiniteMeasure μ]
    {R : α → β} (hR : Measurable R) {Φ : β × α → γ} (hΦ : Measurable Φ) {P : β × γ → Prop}
    (hP : MeasurableSet {p | P p}) :
    ∀ᵐ h ∂μ, (∀ᵐ f ∂(condDistrib (id : α → α) R μ (R h)).map (fun h' => Φ (R h, h')),
      P (R h, f)) → P (R h, Φ (R h, h)) := by
  set κ := condDistrib (id : α → α) R μ with hκ
  have hΦs : ∀ r : β, Measurable fun h' => Φ (r, h') := fun r =>
    hΦ.comp measurable_prodMk_left
  have hm : ∀ r, (∀ᵐ f ∂(κ r).map (fun h' => Φ (r, h')), P (r, f)) ↔
      ∀ᵐ h' ∂κ r, P (r, Φ (r, h')) := fun r =>
    ae_map_iff (hΦs r).aemeasurable (measurable_prodMk_left hP)
  have hbad : MeasurableSet {p : β × α | ¬ P (p.1, Φ p)} :=
    ((measurable_fst.prodMk hΦ) hP).compl
  have hG : MeasurableSet {r : β | κ r (Prod.mk r ⁻¹' {p : β × α | ¬ P (p.1, Φ p)}) = 0} :=
    (Kernel.measurable_kernel_prodMk_left hbad) (measurableSet_singleton 0)
  set S : Set (β × α) := {r : β | κ r (Prod.mk r ⁻¹' {p : β × α | ¬ P (p.1, Φ p)}) = 0}ᶜ ×ˢ univ ∪
    {p : β × α | ¬ P (p.1, Φ p)}ᶜ with hSdef
  have hS : MeasurableSet S := (hG.compl.prod MeasurableSet.univ).union hbad.compl
  have hsec : ∀ r, ∀ᵐ h' ∂κ r, (r, h') ∈ S := by
    intro r
    by_cases h : κ r (Prod.mk r ⁻¹' {p : β × α | ¬ P (p.1, Φ p)}) = 0
    · have h0 : ∀ᵐ h' ∂κ r, P (r, Φ (r, h')) := by rw [ae_iff]; exact h
      filter_upwards [h0] with h' hh'
      exact Or.inr (not_not.2 hh')
    · exact Eventually.of_forall fun h' => Or.inl ⟨h, mem_univ _⟩
  have h1 : ∀ᵐ p ∂(μ.map R) ⊗ₘ κ, p ∈ S :=
    Measure.ae_compProd_of_ae_ae hS (Eventually.of_forall hsec)
  rw [hκ, compProd_map_condDistrib hR.aemeasurable aemeasurable_id] at h1
  have h2 := ae_of_ae_map (hR.aemeasurable.prodMk aemeasurable_id) h1
  filter_upwards [h2] with h hh hG'
  have h3 := (hm (R h)).1 hG'
  rw [ae_iff] at h3
  rcases hh with hh | hh
  · exact absurd h3 hh.1
  · exact not_not.1 hh

/-- The curve read from a field by the uniform stage graph of a word. -/
def readPath (k : ℝ) (w : Word) (f : HField) : Curve :=
  Curve.ofRaw (PathMeasurable.raw (N62_4.uniformStageGraph ((k, w), f)))

theorem measurable_readPath {β : Type*} [MeasurableSpace β] (k : ℝ) {w : β → Word}
    (hw : Measurable w) : Measurable fun p : β × HField => readPath k (w p.1) p.2 :=
  PathMeasurable.measurable_path'.comp (N62_4.measurable_uniformStageGraph.comp
    ((measurable_const.prodMk (hw.comp measurable_fst)).prodMk measurable_snd))

theorem readPath_ae {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ f ∂w.field k, readPath k w f = graphPath k w f := by
  have h1 : ∀ᵐ p ∂coupled k w, p.1 ∈ PathMeasurable.good := by
    obtain ⟨e, X, h, ⟨-, -, hae⟩, hXa, hlaw⟩ := N4_1.coupled_spec hk hw
    rw [← hlaw, ae_map_iff (p := fun p : Stage × HField => p.1 ∈ PathMeasurable.good) hXa
      (measurable_fst PathMeasurable.measurableSet_good)]
    filter_upwards [hae] with ω hω
    exact PathMeasurable.good_of_generated hω.2
  have hl := N62_4.uniformStageGraph_law hk hw
  rw [← hl.2] at h1
  have h2 := ae_of_ae_map hl.1 h1
  filter_upwards [h2, N27_4.ae_uniformStageGraph_path hk hw] with f hf hp
  rw [readPath, ← PathMeasurable.path_eq_raw hf]
  exact hp

/-- On the field of a launch word, the reference graph reads the segment of the
read curve. -/
theorem refG_read_ae {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {B : Launch}
    (hB : B.valid N) (hm : (N4_6.idLaunch Word.bare).matchesOn N k B) :
    ∀ᵐ f ∂B.word.field k,
      (readPath k B.word f).start = pt 0 ∧ (readPath k B.word f).trace ⊆ closure half ∧
        refG k N (B.localField N k f) = B.segment N (readPath k B.word f) := by
  have hw : B.word.ordered := hB.1.1
  have h1 := (refG_ae hk hN hB hm).2
  have h2 := N4_1.ae_paired_geom hk hw
  rw [paired_eq_map_graph hk hw] at h1 h2
  have ha : AEMeasurable (fun f => (graphPath k B.word f, f)) (B.word.field k) :=
    ((N5_4.fieldGraph_graphPath hk hw).1.prodMk measurable_id).aemeasurable
  filter_upwards [readPath_ae hk hw, ae_of_ae_map ha h1, ae_of_ae_map ha h2] with f e h3 h4
  rw [e]
  exact ⟨h4.1, h4.2, h3⟩

theorem measurableSet_curveGeom {α : Type*} [MeasurableSpace α] {c : α → Curve}
    (hc : Measurable c) :
    MeasurableSet {a | (c a).start = pt 0 ∧ (c a).trace ⊆ closure half} :=
  (hc (N4_3Start.measurableSet_start (pt 0))).inter
    (hc (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)

section Chart

variable {k : ℝ} {g : GatePair}

theorem measurable_flow_keyDec {α : Type*} [MeasurableSpace α] {r : α → BankCode}
    (hr : Measurable r) {τ : α → ℝ} (hτ : Measurable τ) (hτ0 : ∀ a, 0 ≤ τ a) {y : α → ℂ}
    (hy : Measurable y) :
    Measurable fun a => QuantumZipper.fwdMap (keyDrv (keyDec k g (r a))) (τ a) (y a) := by
  have hK : Measurable fun a => keyDec k g (r a) := (measurable_keyDec k g).comp hr
  refine (InteractingSLE.Exist.StagedLaw.measurable_fwdMap_param (W := fun a => keyDrv (keyDec k g (r a)))
    (fun a => ?_) (fun t => ?_) (fun a => ?_) hτ hτ0 hy).1
  · exact (continuous_histDrv _).comp continuous_real_toNNReal
  · exact (measurable_histDrv_apply t.toNNReal).comp (measurable_fst.comp hK)
  · show histDrv _ (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact histDrv_zero _

theorem measurable_keyTime_dec {α : Type*} [MeasurableSpace α] {r : α → BankCode}
    (hr : Measurable r) : Measurable fun a => (keyTime (keyDec k g (r a)) : ℝ) :=
  measurable_coe_nnreal_real.comp
    (measurable_histTime.comp (measurable_fst.comp ((measurable_keyDec k g).comp hr)))

theorem measurable_keyF_dec :
    Measurable fun p : BankCode × ℂ => keyF (keyDec k g p.1) (p.2 + (g.y : ℂ)) := by
  have h1 := measurable_flow_keyDec (k := k) (g := g) (r := Prod.fst)
    (τ := fun p : BankCode × ℂ => (keyTime (keyDec k g p.1) : ℝ))
    (y := fun p : BankCode × ℂ => p.2 + (g.y : ℂ) - (g.x : ℂ)) measurable_fst
    (measurable_keyTime_dec measurable_fst) (fun _ => NNReal.coe_nonneg _)
    ((measurable_snd.add_const _).sub_const _)
  have h2 : Measurable fun p : BankCode × ℂ => (keyShift (keyDec k g p.1) : ℂ) :=
    Complex.measurable_ofReal.comp
      (keyShift_measurable.comp ((measurable_keyDec k g).comp measurable_fst))
  exact h1.sub h2

theorem measurable_keyArg_dec :
    Measurable fun p : BankCode × ℂ =>
      (QuantumZipper.logDerivFwd (keyDrv (keyDec k g p.1)) (keyTime (keyDec k g p.1))
        (p.2 + ((g.y - g.x : ℝ) : ℂ))).im := by
  set T : BankCode × ℂ → ℝ := fun p => (keyTime (keyDec k g p.1) : ℝ) with hT
  set F : (BankCode × ℂ) × ℝ → ℂ := fun q =>
    2 / (QuantumZipper.fwdMap (keyDrv (keyDec k g q.1.1)) (max q.2 0)
      (q.1.2 + ((g.y - g.x : ℝ) : ℂ))) ^ 2 with hF
  have hTm : Measurable T := measurable_keyTime_dec measurable_fst
  have hFm : Measurable F := by
    have h := measurable_flow_keyDec (k := k) (g := g)
      (r := fun q : (BankCode × ℂ) × ℝ => q.1.1) (τ := fun q => max q.2 0)
      (y := fun q => q.1.2 + ((g.y - g.x : ℝ) : ℂ)) (measurable_fst.comp measurable_fst)
      (measurable_snd.max measurable_const) (fun _ => le_max_right _ _)
      ((measurable_snd.comp measurable_fst).add_const _)
    exact measurable_const.div (h.pow_const 2)
  have hset : MeasurableSet {q : (BankCode × ℂ) × ℝ | q.2 ∈ Ioc 0 (T q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hTm.comp measurable_fst))
  have hint := StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    ((hFm.indicator hset).stronglyMeasurable)
  have e : (fun p : BankCode × ℂ =>
      QuantumZipper.logDerivFwd (keyDrv (keyDec k g p.1)) (keyTime (keyDec k g p.1))
        (p.2 + ((g.y - g.x : ℝ) : ℂ))) =
      fun p => -∫ s, {q : (BankCode × ℂ) × ℝ | q.2 ∈ Ioc 0 (T q.1)}.indicator F (p, s) := by
    funext p
    unfold QuantumZipper.logDerivFwd
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator
      measurableSet_Ioc]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioc 0 (T p)
    · dsimp only
      rw [indicator_of_mem hs, indicator_of_mem (show (p, s) ∈ {q | q.2 ∈ Ioc 0 (T q.1)} from hs)]
      show _ = F (p, s)
      simp only [hF, max_eq_left hs.1.le]
    · dsimp only
      rw [indicator_of_notMem hs,
        indicator_of_notMem (show (p, s) ∉ {q | q.2 ∈ Ioc 0 (T q.1)} from hs)]
  exact Complex.measurable_im.comp (e ▸ hint.measurable.neg)

/-- One measurable test on a valid nest for the chart launches of the records. -/
theorem exists_chart_test (hk : 0 < k) {M : Nest} (hM : M.valid) :
    ∃ Good : Set (BankCode × HField), MeasurableSet Good ∧ ∀ r : BankCode,
      (∀ z ∈ closure (onSphere M.outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun w => pt (keyF (keyDec k g r) (w + (g.y : ℂ))))
          (𝓝[IGBlueprint.H] (value z)) (𝓝 ((chartLaunch (keyDec k g r)).embed z))) →
      (chartLaunch (keyDec k g r)).valid M →
      (N4_6.idLaunch Word.bare).matchesOn M k (chartLaunch (keyDec k g r)) →
      (∀ᵐ f ∂(chartWord (keyDec k g r)).field k, (r, f) ∈ Good) ∧
        ∀ f, (r, f) ∈ Good →
          refG k M ((chartLaunch (keyDec k g r)).localField M k f) =
            (chartLaunch (keyDec k g r)).segment M
              (readPath k (chartWord (keyDec k g r)) f) := by
  obtain ⟨S, E, hS, hE, hSE⟩ := N4_6ReceivingCode.exists_receiving_code hM k
    (F := fun (r : BankCode) (z : ℂ) => keyF (keyDec k g r) (z + (g.y : ℂ)))
    (arg := fun (r : BankCode) (z : ℂ) =>
      (QuantumZipper.logDerivFwd (keyDrv (keyDec k g r)) (keyTime (keyDec k g r))
        (z + ((g.y - g.x : ℝ) : ℂ))).im)
    measurable_keyF_dec measurable_keyArg_dec
  have hw : Measurable fun r : BankCode => chartWord (keyDec k g r) :=
    measurable_chartWord.comp (measurable_keyDec k g)
  have hc := measurable_readPath k hw
  have hR : Measurable (refG k M) :=
    (refG_ae hk hM (N4_6.idLaunch_valid hM N4_6.ready_bare)
      (N4_6.idLaunch_matches M k Word.bare)).1
  refine ⟨{p | ((readPath k (chartWord (keyDec k g p.1)) p.2).start = pt 0 ∧
      (readPath k (chartWord (keyDec k g p.1)) p.2).trace ⊆ closure half) ∧
      refG k M (E p) = S (p.1, readPath k (chartWord (keyDec k g p.1)) p.2)},
    (measurableSet_curveGeom hc).inter (measurableSet_eq_fun (hR.comp hE)
      (hS.comp (measurable_fst.prodMk hc))), ?_⟩
  intro r hlim hB hm
  have heq : EqOn (fun z => keyF (keyDec k g r) (z + (g.y : ℂ)))
      (localCoord (chartLaunch (keyDec k g r)).embed) (points M.middle.inside) := by
    intro z hz
    have hzH : z ∈ QuantumZipper.H := N4_1.inside_le_hWin hM.2.1 hz
    have hmem : pt z ∈ closure (onSphere M.outer.inside) :=
      subset_closure (hM.2.2.2.2.2.2.1 (mem_image_of_mem pt hz))
    have ht := (hlim (pt z) hmem).2
    rw [N4_1.value_pt] at ht
    have hp := tendsto_nhds_unique (ht.mono_left (pure_le_nhdsWithin hzH))
      (tendsto_pure_nhds (fun w => pt (keyF (keyDec k g r) (w + (g.y : ℂ)))) z)
    exact (congrArg value hp).symm
  have hcode := hSE r (chartLaunch (keyDec k g r)) hB heq (fun _ _ => rfl) hlim
  refine ⟨?_, fun f hf => ?_⟩
  · have h5 := refG_read_ae hk hM hB hm
    have e : (chartLaunch (keyDec k g r)).word = chartWord (keyDec k g r) := rfl
    rw [e] at h5
    filter_upwards [h5] with f h
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    rw [hcode.2 f, hcode.1 _ h.1 h.2.1]
    exact h.2.2
  · rw [← hcode.2 f, ← hcode.1 _ hf.1.1 hf.1.2]
    exact hf.2

/-- One measurable test on a valid nest for the identity charts of the chart word. -/
theorem exists_plain_test (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ Good : Set (BankCode × HField), MeasurableSet Good ∧ ∀ r : BankCode,
      (N4_6.idLaunch (chartWord (keyDec k g r))).valid N →
      (N4_6.idLaunch Word.bare).matchesOn N k (N4_6.idLaunch (chartWord (keyDec k g r))) →
      (∀ᵐ f ∂(chartWord (keyDec k g r)).field k, (r, f) ∈ Good) ∧
        ∀ f, (r, f) ∈ Good →
          refG k N (restrictField N.middle.inside f) =
            idSeg N (readPath k (chartWord (keyDec k g r)) f) := by
  obtain ⟨S, E, hS, hE, hSE⟩ := N4_6ReceivingCode.exists_receiving_code hN k
    (Ω := Unit) (F := fun _ z => z) (arg := fun _ _ => 0) measurable_snd measurable_const
  have hbare := N4_6.idLaunch_valid hN N4_6.ready_bare
  have hcode := hSE () (N4_6.idLaunch Word.bare) hbare (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z hz => ?_)
  · have hw : Measurable fun r : BankCode => chartWord (keyDec k g r) :=
      measurable_chartWord.comp (measurable_keyDec k g)
    have hc := measurable_readPath k hw
    have hR : Measurable (refG k N) :=
      (refG_ae hk hN hbare (N4_6.idLaunch_matches N k Word.bare)).1
    have hE' : Measurable fun p : BankCode × HField => restrictField N.middle.inside p.2 := by
      have h : Measurable fun p : BankCode × HField => E ((), p.2) :=
        hE.comp (measurable_const.prodMk measurable_snd)
      have he : (fun p : BankCode × HField => E ((), p.2)) =
          fun p => restrictField N.middle.inside p.2 := by
        funext p
        rw [hcode.2, idLaunch_localField hN]
      exact he ▸ h
    have hS' : Measurable fun p : BankCode × HField =>
        S ((), readPath k (chartWord (keyDec k g p.1)) p.2) :=
      hS.comp (measurable_const.prodMk hc)
    refine ⟨{p | ((readPath k (chartWord (keyDec k g p.1)) p.2).start = pt 0 ∧
        (readPath k (chartWord (keyDec k g p.1)) p.2).trace ⊆ closure half) ∧
        refG k N (restrictField N.middle.inside p.2) =
          S ((), readPath k (chartWord (keyDec k g p.1)) p.2)},
      (measurableSet_curveGeom hc).inter (measurableSet_eq_fun (hR.comp hE') hS'), ?_⟩
    intro r hB hm
    refine ⟨?_, fun f hf => hf.2.trans (hcode.1 _ hf.1.1 hf.1.2)⟩
    have h5 := refG_read_ae hk hN hB hm
    have e : (N4_6.idLaunch (chartWord (keyDec k g r))).word = chartWord (keyDec k g r) := rfl
    rw [e] at h5
    filter_upwards [h5] with f h
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    have h3 := h.2.2
    rw [idLaunch_localField hN, idLaunch_segment] at h3
    exact h3.trans (hcode.1 _ h.1 h.2.1).symm
  · induction z using OnePoint.rec with
    | infty => exact absurd hz hN.2.2.1.2.2.2.2.2.2.2
    | coe w =>
      have hw : w ∈ closure (points N.outer.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact hz
      refine ⟨closure_minimal (t := QuantumZipper.Hbar) (fun y hy => ?_)
        (isClosed_le continuous_const Complex.continuous_im) hw,
        (OnePoint.continuous_coe.tendsto w).mono_left nhdsWithin_le_nhds⟩
      have h : (0 : ℝ) < y.im := N4_1.inside_le_hWin hN.2.2.1 hy
      exact h.le

end Chart

end IGBlueprint.Lib.N27_3
