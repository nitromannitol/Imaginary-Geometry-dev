import IGBlueprint.Lib.N9_3FinCount
import IGBlueprint.Lib.N8_1FinChn
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 9.3: one pass near an outside point

`pass_bound`: the arc of a pass with fresh fields, read in an outer chart that depends on earlier
observations, is unlikely to come close to a real point which the outer rim of that chart avoids. The
ratio of the two distances depends only on the bound of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (St st ch chain_of_fresh given_lint lintegral_rdr rdr rdr_spec fill_bk
  emb_congr)
open IGBlueprint.Lib.PathMeasurable (raw path_eq_raw measurable_path' measurableSet_good good_of_generated)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The image of a curve of the closed half-plane. -/
def img (x : BankMap × Curve) : Curve :=
  if x.2.trace ⊆ closure half then x.2.map (fillChart x.1) else default

theorem img_trace {f : BankMap} {c : Curve} (h : c.trace ⊆ closure half) :
    (img (f, c)).trace = fillChart f '' c.trace := by
  unfold img
  rw [ite_eq_left h]
  exact (map_facts h (fill_cont f)).2.2

theorem measurable_img : Measurable img := by
  let E := {x : BankMap × Curve | x.2.trace ⊆ closure half}
  have hm : MeasurableSet E :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd
  refine measurable_of_restrict_of_restrict_compl hm ?_ ?_
  · let r := fun x : E => N17_2Chart.comp _ x.val.2.rep (fill_cont x.val.1)
      (fun u => x.2 (N17_2Chart.rep_mem_trace x.val.2 u))
    have he : E.domRestrict img = Curve.ofRaw ∘ r := by
      funext x
      change img x.val = _
      rw [img, ite_eq_left (show x.val.2.trace ⊆ closure half from x.2),
        N17_2Chart.map_eq isClosed_closure.isCompact x.2 (fill_cont _)]
      rfl
    rw [he]
    apply CurveBorel.continuous_ofRaw.measurable.comp
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    let z : E → BankDomain := fun x => ⟨x.val.2.rep t, x.2 (N17_2Chart.rep_mem_trace _ _)⟩
    have hz : Measurable z := Measurable.subtype_mk
      (((continuous_eval_const t).measurable.comp CurveRepMeasurable.measurable_rep).comp
        measurable_subtype_coe.snd)
    have h : (fun x : E => r x t) = (fun x : E => x.val.1 (z x)) :=
      funext fun x => fill_at _ (z x).2
    rw [h]
    exact (show Continuous (fun w : BankMap × BankDomain => w.1 w.2) by fun_prop).measurable.comp
      (measurable_subtype_coe.fst.prodMk hz)
  · have he : Eᶜ.domRestrict img = fun _ => default := funext fun x => ite_eq_right x.2
    rw [he]
    exact measurable_const

/-- The curves whose image in the outer chart comes near. -/
def Near' (f g : BankMap) (C : Set Sph) (c : Curve) : Prop :=
  c.trace ⊆ closure half ∧ ¬ Disjoint (img (f, img (g, c))).trace C

theorem near_iff {f g : BankMap} {C : Set Sph} {c : Curve}
    (hg : MapsTo (fillChart g) (closure half) (closure half)) :
    Near' f g C c ↔ c.trace ⊆ closure half ∧ ∃ p ∈ c.trace, fillChart f (fillChart g p) ∈ C := by
  refine and_congr_right fun h => ?_
  have h1 : (img (g, c)).trace ⊆ closure half := by
    rw [img_trace h]
    exact fun _ ⟨q, hq, e⟩ => e ▸ hg (h hq)
  rw [img_trace h1, img_trace h, not_disjoint_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hC⟩
    exact ⟨p, hp, hC⟩
  · rintro ⟨p, hp, hC⟩
    exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hC⟩

theorem measurableSet_near {T : Type} [MeasurableSpace T] {f g : T → BankMap} {c : T → Curve}
    (hf : Measurable f) (hg : Measurable g) (hc : Measurable c) {C : Set Sph} (hC : IsCompact C) :
    MeasurableSet {t | Near' (f t) (g t) C (c t)} := by
  have h1 : Measurable fun t => img (f t, img (g t, c t)) :=
    measurable_img.comp (hf.prodMk (measurable_img.comp (hg.prodMk hc)))
  exact ((N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet.preimage hc).inter
    ((N4_1.measurableSet_disjoint_trace hC).preimage h1).compl

theorem isCompact_near (x v : ℝ) : IsCompact (pt '' closedBall (x : ℂ) v) :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

theorem lint_ind {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    ∫⁻ y, S.indicator (1 : β → ℝ≥0∞) (f y) ∂μ = μ {y | f y ∈ S} :=
  lintegral_indicator_one (hf hS)

/-- The law of the path sampled from the free field. -/
theorem sampled_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {H : Set Curve}
    (hH : MeasurableSet H) :
    w.field k {y | sampleStage (k, w, y) ∈ PathMeasurable.good ∧
      Curve.ofRaw (raw (sampleStage (k, w, y))) ∈ H} ≤ chordal k w H := by
  have hS := N42_1Fin.sampler
  have hsm : Measurable fun y : HField => sampleStage (k, w, y) :=
    hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  set G : Set Stage := {a | a ∈ PathMeasurable.good ∧ Curve.ofRaw (raw a) ∈ H} with hG
  have hGm : MeasurableSet G := measurableSet_good.inter (measurable_path' hH)
  have h1 := (lintegral_rdr hS hk hw (Λ := G.indicator 1)
    ((measurable_one.indicator hGm).comp hsm).aemeasurable).2
  rw [lint_ind hsm hGm] at h1
  refine (le_of_eq h1).trans ?_
  rw [← lintegral_indicator_one hH]
  refine lintegral_mono_ae ?_
  filter_upwards [(rdr_spec hk hw).2.2.1] with c hc
  by_cases hm : rdr k w c ∈ G
  · have h2 : c ∈ H := by
      rw [← hc.1, path_eq_raw hm.1]
      exact hm.2
    rw [indicator_of_mem hm, indicator_of_mem h2]
    rfl
  · rw [indicator_of_notMem hm]
    exact bot_le

variable {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- **One pass near an outside point.** -/
theorem pass_bound {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {A : Set Z}, MeasurableSet A → ∀ {n : ℕ} {x r : ℝ}, 0 < r →
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (F ω).data.steps.length + 2 ≤ n ∧
        (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        (e (prior ω) ∈ A → Cht (fillChart (φ (e (prior ω)))) ∧
          ∀ p ∈ Rim s, fillChart (φ (e (prior ω))) p ∉ pt '' ball (x : ℂ) r)) →
      P {ω | e (prior ω) ∈ A ∧ ∃ p ∈ (F ω).arc.trace,
        fillChart (φ (e (prior ω))) p ∈ pt '' closedBall (x : ℂ) (η * r)} ≤
          n * ENNReal.ofReal ε := by
  obtain ⟨η, h0, h1, hpiece⟩ := piece_bound hk hB hε
  refine ⟨η, h0, h1, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ A hA n x r hr hae
  have hS := N42_1Fin.sampler
  have hchain := chain_of_fresh hk hS hF hFk hFs he
  set C := pt '' closedBall (x : ℂ) (η * r) with hC
  have hCc : IsCompact C := isCompact_near x _
  have hsb : C ⊆ pt '' ball (x : ℂ) r := image_mono (closedBall_subset_ball (by nlinarith))
  let U : Set ((Z × St) × HField) := {z | z.1.1 ∈ A ∧ z.1.2.2.1.ready ∧
    sampleStage (k, z.1.2.2.1, z.2) ∈ PathMeasurable.good ∧
    Near' (φ z.1.1) z.1.2.2.2 C (Curve.ofRaw (raw (sampleStage (k, z.1.2.2.1, z.2))))}
  have hsam : Measurable fun z : (Z × St) × HField => sampleStage (k, z.1.2.2.1, z.2) :=
    hS.1.comp (measurable_const.prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
        measurable_snd))
  have hU : MeasurableSet U := by
    refine ((measurable_fst.comp measurable_fst) hA).inter ((?_ : MeasurableSet
      {z : (Z × St) × HField | z.1.2.2.1.ready}).inter ((hsam measurableSet_good).inter ?_))
    · exact N42_1Fin.measurableSet_ready
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    · exact measurableSet_near (hφ.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        (measurable_path'.comp hsam) hCc
  have hst : ∀ ω m, (st ((F ω).cursor m)).2.1 = ((F ω).cursor m).w := fun _ _ => rfl
  let V : ℕ → Set Ω := fun m => {ω | ¬ ((F ω).cursor m).done = true ∧
    ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ U}
  have hV : ∀ m, P (V m) ≤ ENNReal.ofReal ε := by
    intro m
    have hg := hchain.gv m
    set D : Set Ω := {ω | ¬ ((F ω).cursor m).done = true} with hD
    have hDm : NullMeasurableSet D P := (hchain.dm m).compl
    have hΛ : AEMeasurable (fun ω => U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h)) (P.restrict D) :=
      (measurable_one.indicator hU).comp_aemeasurable (hg.1.prodMk hg.2.1)
    have h2 := (given_lint hg hΛ).2.2
    have h3 : P (V m) = ∫⁻ ω, U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∂P.restrict D := by
      have hnull : NullMeasurableSet {ω | ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ U}
          (P.restrict D) := (hg.1.prodMk hg.2.1).nullMeasurableSet_preimage hU
      have h4 : ∫⁻ ω, U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
          ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∂P.restrict D =
          (P.restrict D) {ω | ((e (prior ω), st ((F ω).cursor m)), ((F ω).cursor m).h) ∈ U} :=
        lintegral_indicator_one₀ hnull
      rw [h4, Measure.restrict_apply₀' hDm]
      congr 1
      ext ω
      exact and_comm
    rw [h3, ← h2]
    have h5 : ∀ᵐ ω ∂P.restrict D, ∫⁻ y, U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
        ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) ≤
          ENNReal.ofReal ε := by
      rw [ae_restrict_iff'₀ hDm]
      filter_upwards [hae] with ω ⟨a1, a2, a3, a4, a5⟩ hd
      have hd' : ((F ω).cursor m).done = false := Bool.eq_false_iff.2 hd
      have hmk : Measurable fun y : HField => ((e (prior ω), st ((F ω).cursor m)), y) :=
        measurable_prodMk_left
      have e1 : ∫⁻ y, U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
          ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) =
          ((F ω).cursor m).w.field k {y | ((e (prior ω), st ((F ω).cursor m)), y) ∈ U} :=
        lint_ind hmk hU
      rw [e1]
      by_cases hz : e (prior ω) ∈ A ∧ ((F ω).cursor m).w.ready
      · obtain ⟨hz1, hz2⟩ := hz
        obtain ⟨b1, b2⟩ := a5 hz1
        obtain ⟨c1, c2, c3, c4⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 hd'
        rw [hFs] at c1 c2 c4
        rw [hFk] at c2
        have hfe : EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart
            (closure half) := fill_bk c3.cont
        have c5 : Emb (fillChart (st ((F ω).cursor m)).2.2) := emb_congr c3 hfe
        have hHm : MeasurableSet {c : Curve | Near' (φ (e (prior ω)))
            (st ((F ω).cursor m)).2.2 C c} :=
          measurableSet_near measurable_const measurable_const measurable_id hCc
        refine le_trans (measure_mono ?_) ((sampled_path hk hz2 hHm).trans ?_)
        · rintro y ⟨-, -, h6, h7⟩
          exact ⟨h6, h7⟩
        · refine (measure_mono fun c hc => ?_).trans (hpiece (Φ := fillChart (φ (e (prior ω))) ∘
            fillChart (st ((F ω).cursor m)).2.2) (x := x) hz2 c1 c2 (b1.comp c5.cht) hr
            fun p hp hp' => ?_)
          · exact ((near_iff c5.maps).1 hc).2
          · show fillChart (φ (e (prior ω))) (fillChart (st ((F ω).cursor m)).2.2 p) ∉ _
            rw [hfe hp]
            exact b2 _ (c4 hp')
      · have h8 : {y | ((e (prior ω), st ((F ω).cursor m)), y) ∈ U} = ∅ :=
          eq_empty_of_forall_notMem fun y hy => hz ⟨hy.1, hy.2.1⟩
        rw [h8, measure_empty]
        exact bot_le
    calc ∫⁻ ω, ∫⁻ y, U.indicator (1 : (Z × St) × HField → ℝ≥0∞)
          ((e (prior ω), st ((F ω).cursor m)), y) ∂(((F ω).cursor m).w.field k) ∂P.restrict D
        ≤ ∫⁻ _, ENNReal.ofReal ε ∂P.restrict D := lintegral_mono_ae h5
      _ = ENNReal.ofReal ε * P D := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal ε * 1 := mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal ε := mul_one _
  have hcov : P {ω | e (prior ω) ∈ A ∧ ∃ p ∈ (F ω).arc.trace,
      fillChart (φ (e (prior ω))) p ∈ C} ≤ P (⋃ m ∈ Finset.range n, V m) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω ⟨a1, a2, a3, a4, a5⟩ hω
    obtain ⟨hz1, p, hp, hpC⟩ := hω
    obtain ⟨b1, b2⟩ := a5 hz1
    rcases arc_cover (by rw [hFk]; exact hk) a2 a1 a3 hp with h2 | ⟨m, hm, h3, h4, y, hy, rfl⟩
    · rw [hFs] at h2
      exact (b2 p h2 (hsb hpC)).elim
    · refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, by rw [h3]; exact Bool.false_ne_true, hz1, h4, ?_⟩
      have hfit := a1 m h3 h4
      obtain ⟨-, -, c3, -⟩ := cursor_facts (by rw [hFk]; exact hk) a2 a1 hB a4 h3
      have hfe : EqOn (fillChart (st ((F ω).cursor m)).2.2) ((F ω).cursor m).chart
          (closure half) := fill_bk c3.cont
      rw [hFk] at hfit hy
      have hgood := good_of_generated hfit.gen
      refine ⟨hgood, (near_iff (emb_congr c3 hfe).maps).2 ?_⟩
      have he : Curve.ofRaw (raw (sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h))) =
          (sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h)).path := (path_eq_raw hgood).symm
      show (Curve.ofRaw (raw (sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h)))).trace ⊆ _ ∧
        ∃ p ∈ (Curve.ofRaw (raw (sampleStage (k, ((F ω).cursor m).w, ((F ω).cursor m).h)))).trace, _
      rw [he]
      exact ⟨hfit.walk.sub, y, hy, by rw [hfe (hfit.walk.sub hy)]; exact hpC⟩
  calc _ ≤ _ := hcov
    _ ≤ ∑ m ∈ Finset.range n, P (V m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.range n, ENNReal.ofReal ε := Finset.sum_le_sum fun m _ => hV m
    _ = n * ENNReal.ofReal ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end IGBlueprint.Lib.N9_3Fin
