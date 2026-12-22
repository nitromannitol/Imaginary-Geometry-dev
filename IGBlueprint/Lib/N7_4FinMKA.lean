import IGBlueprint.Lib.N7_4FinMK
import IGBlueprint.Lib.N7_4FinPCB
import IGBlueprint.Lib.N7_4FinW
import IGBlueprint.Lib.N7_4FinYCH

/-!
# Node 7.4: the law of the two rests and the exit time, measurably in the state

`jw_meas`: means over `Jw k s v e` are almost everywhere measurable in the word and the launch point.
`hT_eq`: the exit time of a set read through a chart is a measurable function of the chart and of the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4FinMK

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4Fin IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (measurable_fillChart smp measurable_smp pth measurable_pth pth_eq WK WK_eq)
open IGBlueprint.Lib.N8_1Fin (rdr bk fill_bk measurable_bk imgB measurable_imgB)
open IGBlueprint.Lib.N3_2 (BankMap BankDomain fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.StrongMarkov

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {s : Side}

/-! ### Translations -/

theorem measurable_aff : Measurable fun p : Sph × ℝ => aff 1 p.2 p.1 := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun (z : Sph) (x : ℝ) => aff 1 x z)
    (fun x => N17_2Chart.continuous_aff one_pos x) fun z => ?_
  have h2 : (fun x : ℝ => aff 1 x z) = fun x : ℝ => translate (x : ℂ) z :=
    funext fun x => (congrFun (N7_3Fin.translate_eq x) z).symm
  rw [h2]
  exact N7_3Fin.measurable_translate z

theorem measurable_bkaff : Measurable fun x : ℝ => bk (aff 1 x) :=
  measurable_bk.comp (Measurable.of_eval fun _ => measurable_aff.comp (measurable_const.prodMk measurable_id))

theorem measurable_shf : Measurable fun p : HField × ℝ => shiftField p.2 p.1 := by
  have h1 : Measurable fun p : HField × ℝ => pullAdd hWin (fun z => z + (p.2 : ℂ)) (fun _ => (0 : ℝ)) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun (y : ℝ) (z : ℂ) => z + (y : ℂ))
      (fun _ _ => 0) (fun y => (shift_diff y).differentiableOn) (fun y => shift_injOn y)
      (fun y => shift_mapsTo y) (fun z _ => by fun_prop) (fun _ => continuousOn_const)
      (fun _ _ => measurable_const)
  convert h1 using 2 with p
  unfold shiftField coordField
  simp

/-! ### The word of the second line -/

/-- The word of the second line is measurable in the word and in the launch point. -/
theorem exists_ow (hk : 0 < k) (s : Side) : ∃ g : Word × ℝ → Word, Measurable g ∧
    ∀ v e, g (v, e) = oword k s v e := by
  have hH : Measurable fun q : Word × ℝ => q.1.heights k q.2 + hh k s :=
    (N42_1Fin.measurable_heights measurable_fst k measurable_snd).add_const _
  obtain ⟨g, hg, h1⟩ := exists_word hk hH
  exact ⟨g, hg, fun v e => (h1 v e ((stp_heights k v).add _)).trans (oword_eq v e).symm⟩

/-! ### The law of the two rests -/

theorem ae_pth (hk : ordinary k) {v : Word} (hr : v.ready) :
    ∀ᵐ h ∂v.field k, pth (smp k (v, h)) = graphPath k v h ∧ Line (graphPath k v h) := by
  have h1 := N8_1Fin.sampler_paired N42_1Fin.sampler hk hr
  have h2 : ∀ᵐ c ∂chordal k v, (rdr k v c).path = c ∧ rdr k v c ∈ N8_1Fin.Reg := by
    have h3 := N8_1Fin.ae_reg hk hr
    rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h3
    filter_upwards [(N8_1Fin.rdr_spec hk hr).2.2.1, ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h3]
      with c h4 h5 using ⟨h4.1, h5⟩
  rw [← chordal_map hk.1 hr.1] at h2
  rw [← graph_pair hk.1 hr.1] at h1
  have hgm := meas_graph hk.1 hr.1
  filter_upwards [ae_of_ae_map (hgm.prodMk measurable_id).aemeasurable h1,
    ae_of_ae_map hgm.aemeasurable h2, ae_line hk hr] with h h3 h4 h5
  have h6 : smp k (v, h) = rdr k v (graphPath k v h) := (ite_eq_left hr).trans h3
  exact ⟨by rw [h6, pth_eq h4.2, h4.1], h5⟩

theorem ae_jw (hk : ordinary k) {v : Word} {e : ℝ} (hr : v.ready) (hr' : (oword k s v e).ready) :
    ∀ᵐ h ∂v.field k, (graphPath k v h, lin2 k s v e h) = (pth (smp k (v, h)), imgB (bk (aff 1 e),
      pth (smp k (oword k s v e, shiftField e (shift h (hh k s)))))) ∧ Line (graphPath k v h) ∧
        (lin2 k s v e h).trace ⊆ closure half := by
  have h1 := ae_pth hk hr'
  rw [← oword_law hk.1 s v e] at h1
  have hc := (N17_2Chart.continuous_aff one_pos e).continuousOn (s := closure half)
  filter_upwards [ae_pth hk hr, ae_of_ae_map (measurable_up _ _).aemeasurable h1] with h h2 h3
  refine ⟨?_, h2.2, ?_⟩
  · rw [h2.1, h3.1, imgB_bk hc h3.2.sub]; rfl
  · unfold lin2
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact h3.2.sub hc]
    rintro _ ⟨p, hp, rfl⟩
    exact N17_2Chart.mapsTo_aff one_pos _ (h3.2.sub hp)

theorem lintegral_jw (hk : 0 < k) {v : Word} (hv : v.ordered) (e : ℝ) {Φ : Curve × Curve → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ z, Φ z ∂Jw k s v e =
      ∫⁻ h, (Prod.fst ⁻¹' Gd s).indicator Φ (graphPath k v h, lin2 k s v e h) ∂v.field k := by
  have hG : MeasurableSet (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) := measurable_fst (measurableSet_gd s)
  unfold Jw
  rw [← lintegral_indicator hG, lintegral_map (hΦ.indicator hG) ((meas_graph hk hv).prodMk (meas_lin2 hk v e))]

/-- **Means over the law of the two rests are measurable in the state.** -/
theorem jw_meas (hk : ordinary k) {Q : Measure Ω} {U : Ω → Word} {E : Ω → ℝ} (hU : AEMeasurable U Q)
    (hE : AEMeasurable E Q) (hr : ∀ᵐ ω ∂Q, (U ω).ready ∧ (oword k s (U ω) (E ω)).ready)
    {Φ : Ω × (Curve × Curve) → ℝ≥0∞} (hΦ : Measurable Φ) :
    AEMeasurable (fun ω => ∫⁻ z, Φ (ω, z) ∂Jw k s (U ω) (E ω)) Q := by
  obtain ⟨g, hg, hgo⟩ := exists_ow hk.1 s
  let U' := hU.mk U
  let E' := hE.mk E
  have mU : Measurable U' := hU.measurable_mk
  have mE : Measurable E' := hE.measurable_mk
  let c : Ω × HField → Curve × Curve := fun p => (pth (smp k (U' p.1, p.2)), imgB (bk (aff 1 (E' p.1)),
    pth (smp k (g (U' p.1, E' p.1), shiftField (E' p.1) (shift p.2 (hh k s))))))
  have mc : Measurable c := by
    have h1 : Measurable fun p : Ω × HField => U' p.1 := mU.comp measurable_fst
    have h2 : Measurable fun p : Ω × HField => E' p.1 := mE.comp measurable_fst
    have h3 : Measurable fun p : Ω × HField => shift p.2 (hh k s) := (measurable_shift _).comp measurable_snd
    exact (measurable_pth.comp ((measurable_smp k).comp (h1.prodMk measurable_snd))).prodMk
      (measurable_imgB.comp ((measurable_bkaff.comp h2).prodMk (measurable_pth.comp ((measurable_smp k).comp
        ((hg.comp (h1.prodMk h2)).prodMk (measurable_shf.comp (h3.prodMk h2)))))))
  have hG : MeasurableSet (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) := measurable_fst (measurableSet_gd s)
  let f : Ω × HField → ℝ≥0∞ := fun p => (Prod.snd ⁻¹' (Prod.fst ⁻¹' Gd s) : Set (Ω × (Curve × Curve))).indicator
    Φ (p.1, c p)
  have mf : Measurable f := (hΦ.indicator (measurable_snd hG)).comp (measurable_fst.prodMk mc)
  refine ⟨fun ω => ∫⁻ h, f (ω, h) ∂((WK k).comap U' mU) ω, mf.lintegral_kernel_prod_right', ?_⟩
  filter_upwards [hU.ae_eq_mk, hE.ae_eq_mk, hr] with ω h1 h2 h3
  refine (lintegral_jw hk.1 h3.1.1 _ (hΦ.comp measurable_prodMk_left)).trans ?_
  rw [Kernel.comap_apply, show U' ω = U ω from h1.symm,
    WK_eq hk h3.1.1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_jw hk h3.1 h3.2] with h h4
  have h5 : c (ω, h) = (graphPath k (U ω) h, lin2 k s (U ω) (E ω) h) := by
    show (pth (smp k (U' ω, h)), imgB (bk (aff 1 (E' ω)),
      pth (smp k (g (U' ω, E' ω), shiftField (E' ω) (shift h (hh k s)))))) = _
    rw [show U' ω = U ω from h1.symm, show E' ω = E ω from h2.symm, hgo]
    exact h4.1.symm
  show _ = (Prod.snd ⁻¹' (Prod.fst ⁻¹' Gd s) : Set (Ω × (Curve × Curve))).indicator Φ (ω, c (ω, h))
  rw [h5]
  rfl

/-- Almost every pair of rests stays in the closed half-plane. -/
theorem ae_jw_sub (hk : ordinary k) {v : Word} {e : ℝ} (hr : v.ready) (hr' : (oword k s v e).ready) :
    ∀ᵐ z ∂Jw k s v e, z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half := by
  have hm := (meas_graph hk.1 hr.1).prodMk (meas_lin2 (s := s) hk.1 v e)
  have hS : MeasurableSet {z : Curve × Curve | z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half} :=
    (measurable_fst meas_sub).inter (measurable_snd meas_sub)
  refine ae_restrict_of_ae ((ae_map_iff hm.aemeasurable hS).2 ?_)
  filter_upwards [ae_jw hk hr hr'] with h h1 using ⟨h1.2.1.sub, h1.2.2⟩

theorem jw_le (hk : 0 < k) {v : Word} (hv : v.ordered) (e : ℝ) {Φ : Curve × Curve → ℝ≥0∞} (h : ∀ z, Φ z ≤ 1) :
    ∫⁻ z, Φ z ∂Jw k s v e ≤ 1 := by
  have : IsProbabilityMeasure (v.field k) := N7_1F.isProb_word k v
  have hm := (meas_graph hk hv).prodMk (meas_lin2 (s := s) hk v e)
  refine (lintegral_mono h).trans ?_
  rw [lintegral_one]
  unfold Jw
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.map_apply hm MeasurableSet.univ]
  exact prob_le_one

/-! ### The exit time read through a chart -/

/-- The first alive time at which the image of the path visits `Z`. -/
def hT (Z : Set Sph) (p : BankMap × Stage) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // 0 < q}, if (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < p.2.life ∧
    imgB (p.1, dseg (q : ℝ).toNNReal (N6_3.kpath p.2)) ∈ (N4_6ClosedHit.closedHit Z).hits then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

theorem measurable_hT {Z : Set Sph} (hZ : IsClosed Z) : Measurable (hT Z) := by
  refine Measurable.iInf fun q => Measurable.ite (MeasurableSet.inter ?_ ?_) measurable_const measurable_const
  · exact measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)
  · exact (measurable_imgB.comp (measurable_fst.prodMk ((measurable_dseg _).comp measurable_snd)))
      (N4_6ClosedHit.closedHit_valid hZ).1

/-- **The exit time is a measurable function of the chart and of the stage.** -/
theorem hT_eq {Z : Set Sph} {b : Stage} (hb : N8_2Fin.Pre b) {g : SphereMap} (hg : ContinuousOn g (closure half)) :
    cT (closure half ∩ g ⁻¹' Z) b = (hT Z (bk g, b)).toNNReal := by
  have hS : ∀ q : {q : ℚ // 0 < q}, (b ∈ aliveHit (N4_6ClosedHit.closedHit (closure half ∩ g ⁻¹' Z)) (q : ℝ).toNNReal ↔
      (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < b.life ∧
        imgB (bk g, dseg (q : ℝ).toNNReal (N6_3.kpath b)) ∈ (N4_6ClosedHit.closedHit Z).hits) := fun q => by
    rw [mem_aliveHit hb.gen hb.cont hb.zero]
    refine and_congr_right fun hq => ?_
    have hq0 : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast q.2)
    have hsub : (b.segment (q : ℝ).toNNReal).trace ⊆ closure half := fun p hp => by
      obtain ⟨u, hu, rfl⟩ := (N10_7Fin.mem_seg hb.gen).1 hp
      exact N4_1.pt_mem_closure_half (hb.gen.2.1 u ((ENNReal.coe_le_coe.2 hu).trans hq.le))
    rw [N4_6PrefixRead.dseg_eq_before hb.gen hb.cont hb.zero hq0 hq, imgB_bk hg hsub]
    show ¬ Disjoint _ _ ↔ ¬ Disjoint _ _
    rw [N6_4Fin.trace_map_on isClosed_closure.isCompact hsub hg, not_disjoint_iff, not_disjoint_iff]
    constructor
    · rintro ⟨p, h1, h2⟩; exact ⟨_, ⟨p, h1, rfl⟩, h2.2⟩
    · rintro ⟨_, ⟨p, h1, rfl⟩, h2⟩; exact ⟨p, h1, hsub h1, h2⟩
  show (aliveHitE _ b).toNNReal = _
  congr 1
  unfold aliveHitE hT
  refine iInf_congr fun q => ?_
  by_cases h : b ∈ aliveHit (N4_6ClosedHit.closedHit (closure half ∩ g ⁻¹' Z)) (q : ℝ).toNNReal
  · rw [ite_eq_left h, ite_eq_left ((hS q).1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hS q).2 h')]

end IGBlueprint.Lib.N7_4FinMK
