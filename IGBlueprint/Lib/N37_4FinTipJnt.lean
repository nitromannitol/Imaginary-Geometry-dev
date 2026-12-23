import IGBlueprint.Lib.N37_4FinTipRes
import IGBlueprint.Lib.N42_1FinMO
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N50_2FinSpl
import IGBlueprint.Lib.N8_1FinWeak
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N27_3FinEx
import IGBlueprint.Lib.N40_4FinTlt
import IGBlueprint.Lib.N2_3Code

/-!
# Node 37.4: a reference chord which starts afresh at a stop that depends on a record

`reachS 𝓗 c φ`: the curves `b` such that `c`, continued by the image of `b` under the chart `φ`, lies in `𝓗`. `Fresh G V A p`: at the first
time at which the segment of the chord `p.1` lies in `A`, the rest of its path is read by `G` from the active field, which lies in `V`.
`joint_fresh`: for almost every record `ρ` and almost every chord this holds for `A = reachS 𝓗 (j ρ) (Φ ρ)`, on one measurable set of pairs.
`ref_fresh`: hence a field which is, given the record, absolutely continuous to the field of the chord in a window, has a fresh reference chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N8_1Fin (fold continuous_fold fold_mem fold_eq)
open IGBlueprint.Lib.N22_1Fin (StdAe)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The curves which bring `c`, in the chart `φ`, into `𝓗`. -/
def reachS (𝓗 : Set Curve) (c : Curve) (φ : SphereMap) : Set Curve := {b | c.join (b.map (φ ∘ fold)) ∈ 𝓗}

theorem measurable_reachS {𝓗 : Set Curve} (h : MeasurableSet 𝓗) (c : Curve) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) :
    MeasurableSet (reachS 𝓗 c φ) := by
  have h1 : Continuous (φ ∘ fold) := hφ.comp_continuous continuous_fold fold_mem
  exact (CurveMeas.measurable_join.comp (measurable_const.prodMk (N26_3Fin.measurable_mapCurve h1))) h

/-- At the first time in `A` the rest of the path is read by `G` from the active field, which lies in `V`. -/
def Fresh (k : ℝ) (G : HField → Curve) (V : Set HField) (A : Set Curve) (p : Stage × HField) : Prop :=
  ∀ t : ℝ≥0, 0 < t → hset A p.1 = t →
    p.1.path = (p.1.segment t).join ((G (p.1.active k p.2 t)).map (p.1.zipChart t)) ∧ p.1.active k p.2 t ∈ V

theorem legal_bare : Word.bare.legal := ⟨N1_3.ordered_bare, fun s r _ => by
  have h : Word.bare.cum s r = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [h]; norm_num⟩

/-- Regular chords. -/
def Rgl (k : ℝ) (a : Stage) : Prop := StrandOK k Word.bare a ∧ a ∈ GoodSt

theorem ae_rgl {k : ℝ} (hk : flowing k) : ∀ᵐ p ∂coupled k Word.bare, Rgl k p.1 := by
  have hl : Word.bare.legal := legal_bare
  have hr : Word.bare.ready := N5_2.ready_of_legal hl
  have hS : ∀ᵐ a ∂stageLaw k Word.bare, Rgl k a :=
    (ae_strand hk hr fun e x hx => by
      have := hl.2 e _ (abs_nonneg x)
      unfold crit; linarith [hk.2]).and (N6_5Fin.ae_goodSt_legal hk.1 hl)
  rw [← N15_6.coupled_fst hk.1 hr.1] at hS
  exact ae_of_ae_map measurable_fst.aemeasurable hS

section Joint

variable {R : Type} [MeasurableSpace R] {l : Measure R} {j : R → Curve} {Φ : R → SphereMap} {𝓗 : Set Curve} {k : ℝ}
  {G : HField → Curve} {V : Set HField}

/-- The first time as a function of the record and the chord. -/
theorem aem_hset (hk : flowing k) (hj : AEMeasurable j l) (hc : ∀ᵐ r ∂l, ContinuousOn (Φ r) (closure half))
    (hm : ∀ p ∈ closure half, AEMeasurable (fun r => Φ r p) l) (hH : MeasurableSet 𝓗) :
    AEMeasurable (fun w : R × (Stage × HField) => hset (reachS 𝓗 (j w.1) (Φ w.1)) w.2.1) (l.prod (coupled k Word.bare)) := by
  have hP := N4_1.isProbabilityMeasure_coupled hk.1 N1_3.ordered_bare
  have h1 : ∀ᵐ w ∂l.prod (coupled k Word.bare), ContinuousOn (Φ w.1) (closure half) :=
    Measure.quasiMeasurePreserving_fst.ae hc
  have h2 : ∀ᵐ w : R × (Stage × HField) ∂l.prod (coupled k Word.bare), Rgl k w.2.1 := Measure.quasiMeasurePreserving_snd.ae (ae_rgl hk)
  have key : ∀ q : ℝ≥0, AEMeasurable (fun w : R × (Stage × HField) => (j w.1).join ((w.2.1.segment q).map (Φ w.1 ∘ fold)))
      (l.prod (coupled k Word.bare)) := fun q => by
    refine aem_join (hj.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) (aemeasurable_mapCurve ?_ ?_ ?_ ?_)
    · exact h1.mono fun w hw => (hw.comp_continuous continuous_fold fold_mem).continuousOn
    · exact fun p _ => (hm _ (fold_mem p)).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    · exact meas_segment (k := k) (v := fun _ => Word.bare) (measurable_fst.comp measurable_snd).aemeasurable (h2.mono fun w hw => hw.1)
        aemeasurable_const
    · exact h2.mono fun w hw => N47_3Fin.seg_sub hw.1.reg (by rw [hw.2.2.1]; exact le_top)
  have h3 : AEMeasurable (fun w : R × (Stage × HField) => ⨅ q : {q : ℚ // 0 < q},
      (fun c : Curve => if c ∈ 𝓗 then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) ((j w.1).join ((w.2.1.segment (q : ℝ).toNNReal).map (Φ w.1 ∘ fold))))
      (l.prod (coupled k Word.bare)) :=
    AEMeasurable.iInf fun q => (show Measurable fun c : Curve => if c ∈ 𝓗 then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ from
      Measurable.ite hH measurable_const measurable_const).comp_aemeasurable (key _)
  refine h3.congr ?_
  filter_upwards [h2] with w hw
  refine iInf_congr fun q => ?_
  have h4 := mem_hset (A := reachS 𝓗 (j w.1) (Φ w.1)) hw.2.1 hw.2.2.2.1.1 hw.2.2.2.2 (q : ℝ).toNNReal
  have h5 : w.2.1 ∈ N4_6PrefixStop.aliveHit (ofSet (reachS 𝓗 (j w.1) (Φ w.1))) (q : ℝ).toNNReal ↔
      (j w.1).join ((w.2.1.segment (q : ℝ).toNNReal).map (Φ w.1 ∘ fold)) ∈ 𝓗 :=
    h4.trans ⟨fun h => h.2, fun h => ⟨by rw [hw.2.2.1]; exact ENNReal.coe_lt_top, h⟩⟩
  simp only [h5]

/-- **One measurable set of records and chords which start afresh.** -/
theorem joint_fresh (hk : flowing k) (hj : AEMeasurable j l) (hc : ∀ᵐ r ∂l, ContinuousOn (Φ r) (closure half))
    (hm : ∀ p ∈ closure half, AEMeasurable (fun r => Φ r p) l) (hH : MeasurableSet 𝓗) (hG : Measurable G)
    (hGh : ∀ x, (G x).trace ⊆ closure half) (hGp : ∀ᵐ x ∂paired k Word.bare, G x.2 = x.1) (hV : MeasurableSet V)
    (hVp : ∀ᵐ x ∂paired k Word.bare, x.2 ∈ V) {E₀ : Set (Stage × HField)} (hE₀ : ∀ᵐ p ∂coupled k Word.bare, p ∈ E₀) :
    ∃ B : Set (R × (Stage × HField)), MeasurableSet B ∧ (∀ᵐ r ∂l, ∀ᵐ p ∂coupled k Word.bare, (r, p) ∈ B) ∧
      ∀ r p, (r, p) ∈ B → p ∈ E₀ ∧ Rgl k p.1 ∧ Fresh k G V (reachS 𝓗 (j r) (Φ r)) p := by
  have hP := N4_1.isProbabilityMeasure_coupled hk.1 N1_3.ordered_bare
  set μ := l.prod (coupled k Word.bare) with hμ
  set T : R × (Stage × HField) → ℝ≥0∞ := fun w => hset (reachS 𝓗 (j w.1) (Φ w.1)) w.2.1 with hTd
  have hT : AEMeasurable T μ := aem_hset hk hj hc hm hH
  have h2 : ∀ᵐ w ∂μ, Rgl k w.2.1 := Measure.quasiMeasurePreserving_snd.ae (ae_rgl hk)
  have h2' : ∀ᵐ w ∂μ, StrandOK k Word.bare w.2.1 := h2.mono fun w hw => hw.1
  have ht : AEMeasurable (fun w => (T w).toNNReal) μ := hT.ennreal_toNNReal
  have ha : AEMeasurable (fun w : R × (Stage × HField) => w.2.1) μ := (measurable_fst.comp measurable_snd).aemeasurable
  have hact : AEMeasurable (fun w : R × (Stage × HField) => w.2.1.active k w.2.2 (T w).toNNReal) μ :=
    meas_active (v := fun _ => Word.bare) ha h2' ht (measurable_snd.comp measurable_snd).aemeasurable
  have hrhs : AEMeasurable (fun w : R × (Stage × HField) => (w.2.1.segment (T w).toNNReal).join
      ((G (w.2.1.active k w.2.2 (T w).toNNReal)).map (w.2.1.zipChart (T w).toNNReal))) μ := by
    have hle : ∀ᵐ w ∂μ, ((T w).toNNReal : ℝ≥0∞) ≤ w.2.1.life := h2.mono fun w hw => by rw [hw.2.2.1]; exact le_top
    refine aem_join (meas_segment (v := fun _ => Word.bare) ha h2' ht) (aemeasurable_mapCurve ?_ ?_ (hG.comp_aemeasurable hact) (ae_of_all _ fun w => hGh _))
    · filter_upwards [h2, hle] with w h1 h3
      exact (h1.1.reg.pieceAll hk N1_3.ordered_bare h1.1.pos h3).geo.cont
    · exact fun p hp => meas_zip (v := fun _ => Word.bare) hk ha h2' (ae_of_all _ fun _ => N1_3.ordered_bare) ht hle hp
  have hpath : AEMeasurable (fun w : R × (Stage × HField) => w.2.1.path) μ := meas_path (v := fun _ => Word.bare) ha h2'
  -- the good set
  set E : Set (R × (Stage × HField)) := {w | T w ≠ ⊤ → 0 < T w → w.2.1.path = (w.2.1.segment (T w).toNNReal).join
      ((G (w.2.1.active k w.2.2 (T w).toNNReal)).map (w.2.1.zipChart (T w).toNNReal)) ∧ w.2.1.active k w.2.2 (T w).toNNReal ∈ V} with hE
  have hEm : NullMeasurableSet E μ := by
    have e1 : NullMeasurableSet {w | T w = ⊤} μ := hT.nullMeasurableSet_preimage (measurableSet_singleton _)
    have e2 : NullMeasurableSet {w | T w = 0} μ := hT.nullMeasurableSet_preimage (measurableSet_singleton _)
    have e3 : NullMeasurableSet {w | w.2.1.path = (w.2.1.segment (T w).toNNReal).join
        ((G (w.2.1.active k w.2.2 (T w).toNNReal)).map (w.2.1.zipChart (T w).toNNReal))} μ :=
      (hpath.prodMk hrhs).nullMeasurableSet_preimage (measurableSet_eq_fun measurable_fst measurable_snd)
    have e4 : NullMeasurableSet {w | w.2.1.active k w.2.2 (T w).toNNReal ∈ V} μ := hact.nullMeasurableSet_preimage hV
    refine ((e1.union e2).union (e3.inter e4)).congr (Eventually.of_forall fun w => propext ?_)
    show ((T w = ⊤ ∨ T w = 0) ∨ _ ∧ _) ↔ (T w ≠ ⊤ → 0 < T w → _ ∧ _)
    constructor
    · rintro ((h | h) | h) h1 h0
      · exact absurd h h1
      · exact absurd h h0.ne'
      · exact h
    · intro h
      by_cases h1 : T w = ⊤
      · exact Or.inl (Or.inl h1)
      by_cases h0 : T w = 0
      · exact Or.inl (Or.inr h0)
      exact Or.inr (h h1 (pos_iff_ne_zero.2 h0))
  have hsec : ∀ᵐ r ∂l, ∀ᵐ p ∂coupled k Word.bare, (r, p) ∈ E := by
    filter_upwards [hc] with r hr
    have h3 := ae_restart_hit hk.1 (measurable_reachS hH (j r) hr) (E := {x : Curve × HField | G x.2 = x.1 ∧ x.2 ∈ V})
      ((measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst).inter (measurable_snd hV)) (hGp.and hVp)
    filter_upwards [h3, ae_rgl hk] with p h4 h5 h6 h7
    have h8 : (((T (r, p)).toNNReal : ℝ≥0) : ℝ≥0∞) = T (r, p) := ENNReal.coe_toNNReal h6
    have h9 : 0 < (T (r, p)).toNNReal := ENNReal.toNNReal_pos h7.ne' h6
    obtain ⟨h10, h11⟩ := h4 _ h9 (by rw [h5.2.2.1]; exact ENNReal.coe_lt_top) h8.symm
    exact ⟨by
      show p.1.path = (p.1.segment (T (r, p)).toNNReal).join ((G (p.1.active k p.2 (T (r, p)).toNNReal)).map (p.1.zipChart (T (r, p)).toNNReal))
      have h12 : G (p.1.active k p.2 (T (r, p)).toNNReal) = p.1.liftedFuture (T (r, p)).toNNReal := h10
      rw [h12]
      exact (N50_2Fin.split_path h5.2 h9).1, h11⟩
  set E' := E ∩ {w | w.2 ∈ E₀ ∧ Rgl k w.2.1} with hE'
  have h20 : ∀ᵐ w ∂μ, w.2 ∈ E₀ := Measure.quasiMeasurePreserving_snd.ae hE₀
  have hEm' : NullMeasurableSet E' μ := hEm.inter (NullMeasurableSet.of_compl (NullMeasurableSet.of_null (ae_iff.1 (h20.and h2))))
  have hsec' : ∀ᵐ r ∂l, ∀ᵐ p ∂coupled k Word.bare, (r, p) ∈ E' := by
    filter_upwards [hsec] with r hr
    filter_upwards [hr, hE₀, ae_rgl hk] with p h3 h4 h5 using ⟨h3, h4, h5⟩
  obtain ⟨B, hBE, hB, hBe⟩ := hEm'.exists_measurable_subset_ae_eq
  refine ⟨B, hB, ?_, fun r p h => ⟨(hBE h).2.1, (hBE h).2.2, fun t h0 h1 => ?_⟩⟩
  · filter_upwards [hsec', Measure.ae_ae_of_ae_prod hBe] with r h3 h4
    filter_upwards [h3, h4] with p h5 h6
    exact (iff_of_eq h6).2 h5
  · have h3 : T (r, p) = t := h1
    have h4 := (hBE h).1 (by rw [h3]; exact ENNReal.coe_ne_top) (by rw [h3]; exact ENNReal.coe_pos.2 h0)
    rw [h3, ENNReal.toNNReal_coe] at h4
    exact h4

/-- **The reference chord.** If the law of the reading `𝒳` given the record is absolutely continuous to the law of the reading `π` of the chord,
then almost surely the reading is the reading of a chord which starts afresh at the first time in `reachS 𝓗 (j ρ) (Φ ρ)`. -/
theorem ref_fresh {Ω F Y : Type} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y] {J : Measure Ω}
    [IsProbabilityMeasure J] {ρ : Ω → R} {h : Ω → F} {K : R → Measure F} (hK : Given J ρ h K) {𝒳 : R × F → Y} (hX : Measurable 𝒳)
    {π : HField → Y} (hπ : Measurable π) (hk : flowing k) (hj : AEMeasurable j (J.map ρ))
    (hc : ∀ᵐ r ∂J.map ρ, ContinuousOn (Φ r) (closure half)) (hm : ∀ p ∈ closure half, AEMeasurable (fun r => Φ r p) (J.map ρ))
    (hH : MeasurableSet 𝓗) (hG : Measurable G) (hGh : ∀ x, (G x).trace ⊆ closure half) (hGp : ∀ᵐ x ∂paired k Word.bare, G x.2 = x.1)
    (hV : MeasurableSet V) (hVp : ∀ᵐ x ∂paired k Word.bare, x.2 ∈ V) {E₀ : Set (Stage × HField)} (hE₀ : ∀ᵐ p ∂coupled k Word.bare, p ∈ E₀)
    {q : Ω → Prop} (hq : ∀ᵐ x ∂J, q x → (K (ρ x)).map (fun f => 𝒳 (ρ x, f)) ≪ (coupled k Word.bare).map fun w => π w.2) :
    ∀ᵐ x ∂J, q x → ∃ w : Stage × HField, π w.2 = 𝒳 (ρ x, h x) ∧ w ∈ E₀ ∧ Rgl k w.1 ∧ Fresh k G V (reachS 𝓗 (j (ρ x)) (Φ (ρ x))) w := by
  have hP := N4_1.isProbabilityMeasure_coupled hk.1 N1_3.ordered_bare
  have hρ : AEMeasurable ρ J := hK.1
  obtain ⟨B, hB, h1, h2⟩ := joint_fresh hk hj hc hm hH hG hGh hGp hV hVp hE₀
  have : StandardBorelSpace N2_3.StageCode := N2_3.standardBorelSpace_stageCode
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let c : Stage × HField → N2_3.StageCode × HField := fun w => (N2_3.code w.1, w.2)
  let d : N2_3.StageCode × HField → Stage × HField := fun w => (N2_3.decode w.1, w.2)
  have hcm : Measurable c := (N2_3.measurable_code.comp measurable_fst).prodMk measurable_snd
  have hdm : Measurable d := (N2_3.measurable_decode.comp measurable_fst).prodMk measurable_snd
  have hdc : ∀ᵐ w ∂coupled k Word.bare, d (c w) = w :=
    (N2_3.ae_decode_coupled hk.1 N1_3.ordered_bare).mono fun w hw => Prod.ext hw rfl
  have hQ : IsProbabilityMeasure ((coupled k Word.bare).map c) := (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2 inferInstance
  have h3 := N27_3Fin.exists_ref hK hX (Q := (coupled k Word.bare).map c) (π := fun g => π g.2) (hπ.comp measurable_snd)
    (A := {w | (w.1.1, d w.2) ∈ B}) (hB.preimage ((measurable_fst.comp measurable_fst).prodMk (hdm.comp measurable_snd))) (p := q) (by
    filter_upwards [hq, ae_of_ae_map hρ h1] with x a1 a2 a3
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map (g := fun g : N2_3.StageCode × HField => π g.2) (hπ.comp measurable_snd) hcm]
      exact a1 a3
    · have h5 : MeasurableSet {g : N2_3.StageCode × HField | (ρ x, d g) ∈ B} := hB.preimage (measurable_const.prodMk hdm)
      refine ((ae_map_iff hcm.aemeasurable h5).2 ?_).mono fun g hg f _ => hg
      filter_upwards [a2, hdc] with w b1 b2
      rw [b2]; exact b1)
  filter_upwards [h3] with x hx hp
  obtain ⟨g, hg1, hg2⟩ := hx hp
  exact ⟨d g, hg1, h2 _ _ hg2⟩

end Joint

end IGBlueprint.Lib.N37_4Fin
