import IGBlueprint.Lib.N10_6FinWords
import IGBlueprint.Lib.N10_6FinCoup

/-!
# Node 10.6: the first comparison

`fresh_comparison`: at the stop of the first balanced scale the future of the chord is close to the
fresh chord with the two total weights at the images of the two extreme points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N2_1

/-! ### The two kernels -/

/-- The chordal law of `wd w s` as a function of `s`. -/
def Kw (k : ℝ) (w : Word) (s : St w.left.length w.right.length) : Measure Curve :=
  (histLaw k w.ρL w.ρR s).map (N61_1.pathOf ∘ Ψ w)

theorem measurable_Kw {k : ℝ} (hk : 0 < k) (w : Word) : Measurable (Kw k w) :=
  (Measure.measurable_map _ (N61_1.measurable_pathOf.comp (measurable_Ψ w))).comp
    (measurable_histLaw hk)

theorem Kw_univ_le (k : ℝ) (w : Word) (s : St w.left.length w.right.length) :
    Kw k w s univ ≤ 1 := by
  rw [Kw, Measure.map_apply (N61_1.measurable_pathOf.comp (measurable_Ψ w)) MeasurableSet.univ,
    preimage_univ]
  exact histLaw_univ_le _

/-- The state of the word with two marks. -/
def st2 (L₀ R₀ : ℝ) (p : ℝ × ℝ) :
    St (Word.two L₀ R₀ 1 1).left.length (Word.two L₀ R₀ 1 1).right.length :=
  (fun _ => -p.1, fun _ => p.2)

theorem measurable_st2 (L₀ R₀ : ℝ) : Measurable (st2 L₀ R₀) :=
  (measurable_pi_iff.2 fun _ => measurable_fst.neg).prodMk
    (measurable_pi_iff.2 fun _ => measurable_snd)

/-- The fresh chord as a kernel of the two gaps. -/
def K2 (k L₀ R₀ : ℝ) (p : ℝ × ℝ) : Measure Curve := Kw k (Word.two L₀ R₀ 1 1) (st2 L₀ R₀ p)

theorem measurable_K2 {k : ℝ} (hk : 0 < k) (L₀ R₀ : ℝ) : Measurable (K2 k L₀ R₀) :=
  (measurable_Kw hk _).comp (measurable_st2 L₀ R₀)

theorem K2_eq {k : ℝ} (hk : 0 < k) (L₀ R₀ : ℝ) {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) :
    K2 k L₀ R₀ p = chordal k (.two L₀ R₀ p.1 p.2) := by
  have hs : st2 L₀ R₀ p ∈ GoodStart :=
    ⟨⟨fun _ _ _ => le_rfl, fun _ => (neg_neg_of_pos h1).le, fun _ _ _ => le_rfl, fun _ => h2.le⟩,
      fun _ _ => (neg_neg_of_pos h1).trans h2⟩
  have e : wd (Word.two L₀ R₀ 1 1) (st2 L₀ R₀ p) = Word.two L₀ R₀ p.1 p.2 := rfl
  rw [← e, chordal_wd hk hs]
  rfl

/-! ### Facts at the alive cuts -/

section Cut

variable {k : ℝ} {w : Word} {b R ε : ℝ} {S : PrefixStop}

/-- What holds at an alive cut of the stop. -/
theorem at_cut (hS : S.Valid) (hb : 0 < b)
    (hgood : ∀ a ∈ Gd, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.path ∈ S.hits →
      a.segment t = S.cut a.path → 0 < t ∧ (sI w b t a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2))
    {a : Stage} (ha : a ∈ ES S) :
    0 < Tm S a ∧ S.time a = Tm S a ∧ (sI w b (Tm S a) a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) ∧
      a ∈ S.before (R * b) ∧ S.extremes b a = (cutM S a, (sI w b (Tm S a) a).2) := by
  obtain ⟨h1, h2, h3, -⟩ := ES_spec hS ha
  obtain ⟨h4, h5⟩ := hgood a ha.1 _ h1 h2 h3
  have hT := time_eq (Gd.gst ha.1) h1 h3
  refine ⟨h4, hT, h5, ⟨live_of_attained (Gd.gst ha.1) h1 h2 h3, ?_, ?_⟩, ?_⟩
  · rw [hT]; exact h1
  · rw [← h3]
    have := trace_cut ha.1 hb h1 h5
    rwa [show 2 * (R * b / 2) = R * b by ring] at this
  · show (S.cut a.path, a.W (S.time a) - a.imageOf .left (-b) (S.time a),
      a.imageOf .right b (S.time a) - a.W (S.time a)) = _
    rw [hT, gaps_eq ha.1 hb.le, cutM_eq ha.1]

theorem mem_ES_of_before (hS : S.Valid) {a : Stage} (ha : a ∈ Gd) {ϱ : ℝ}
    (h : a ∈ S.before ϱ) : a ∈ ES S := by
  refine ⟨ha, ?_⟩
  show aliveHitE S a < a.life
  rw [(attained_of_live hS (Gd.gst ha) h.1 h.2.1).2]
  exact h.2.1

end Cut

/-- **The first comparison.** -/
theorem fresh_comparison {k : ℝ} (hk : ordinary k) {l r : List ℝ} (hl : -2 < l.sum)
    (hr : -2 < r.sum) : ∃ ε C c : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < C ∧ 0 < c ∧
      ∀ w : Word, w.hasWeights l r → w.ordered → ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) →
        2 ≤ R → FreshComparison k w b R ε (C * R ^ (-c)) := by
  obtain ⟨ε, C₁, hε, hε8, hC₁, hcut⟩ := exists_cut hk.1 hl hr
  obtain ⟨C₂, c₂, hC₂, hc₂, htv⟩ := tv_two hk hl hr hε
  refine ⟨ε, C₁ + C₂, min (1 / 4) c₂, hε, hε8, by linarith, lt_min (by norm_num) hc₂,
    fun w hw hwo b R hb hmarks hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
  set err : ℝ := (C₁ + C₂) * R ^ (-min (1 / 4) c₂) with herr
  have herr0 : 0 ≤ err := by positivity
  set e₁ : ℝ := C₁ * R ^ (-(1 / 4 : ℝ)) with he₁
  set e₂ : ℝ := C₂ * R ^ (-c₂) with he₂
  have he₁0 : 0 ≤ e₁ := by positivity
  have he₂0 : 0 ≤ e₂ := by positivity
  have hee : e₁ + e₂ ≤ err := by
    have h1 : R ^ (-(1 / 4 : ℝ)) ≤ R ^ (-min (1 / 4) c₂) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
    have h2 : R ^ (-c₂) ≤ R ^ (-min (1 / 4) c₂) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))
    have h3 := mul_le_mul_of_nonneg_left h1 hC₁.le
    have h4 := mul_le_mul_of_nonneg_left h2 hC₂.le
    rw [herr, add_mul]; exact add_le_add h3 h4
  have heeE : ENNReal.ofReal e₁ + ENNReal.ofReal e₂ ≤ ENNReal.ofReal err := by
    rw [← ENNReal.ofReal_add he₁0 he₂0]; exact ENNReal.ofReal_le_ofReal hee
  obtain ⟨S, hS, hgood, hmiss⟩ := hcut w hw hwo b R hb hmarks hR
  obtain ⟨Λ, hΛm, hΛ⟩ := exists_state_factor hS w b
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hwo
  refine ⟨S, hS, ?_⟩
  set μ := stageLaw k w with hμ
  set E := S.before (R * b) with hE
  have hGd := ae_Gd hk.1 hwo
  have hat := fun {a : Stage} (ha : a ∈ ES S) => at_cut (w := w) (ε := ε) hS hb hgood ha
  have hESm := measurableSet_ES hS
  -- the measurable data
  set F : Stage → CutPair := fun a => (cutM S a, (Λ (cutM S a)).2) with hF
  have hFm : Measurable F := (measurable_cutM hS).prodMk
    (measurable_snd.comp (hΛm.comp (measurable_cutM hS)))
  have hΛa : ∀ a ∈ ES S, sI w b (Tm S a) a = Λ (cutM S a) := fun a ha => by
    rw [cutM_eq ha.1]; exact hΛ a ha.1 ha.2
  have hdata : ∀ a ∈ ES S, S.extremes b a = F a := fun a ha => by
    rw [(hat ha).2.2.2.2, hΛa a ha]
  have hGP : ∀ a ∈ ES S, (F a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) := fun a ha => by
    have := (hat ha).2.2.1
    rwa [hΛa a ha] at this
  have hbs : 0 < b * Real.sqrt R := mul_pos hb hsR
  have hgaps : ∀ a ∈ ES S, comparableGaps ε (F a).2.1 (F a).2.2 := fun a ha =>
    gaps_cut hε hbs (hGP a ha)
  have hEE : ∀ᵐ a ∂μ, (a ∈ E ↔ a ∈ ES S) := by
    filter_upwards [hGd] with a ha
    exact ⟨mem_ES_of_before hS ha, fun h => (hat h).2.2.2.1⟩
  have hEE' : E =ᵐ[μ] ES S := hEE.mono fun a h => propext h
  have hrestr : μ.restrict E = μ.restrict (ES S) := Measure.restrict_congr_set hEE'
  -- the two kernels
  set L₀ := w.total .left with hL₀
  set R₀ := w.total .right with hR₀
  have hfresh : ∀ z : CutPair, 0 < z.2.1 → 0 < z.2.2 → freshChord k w z = K2 k L₀ R₀ z.2 :=
    fun z h1 h2 => (K2_eq hk.1 L₀ R₀ h1 h2).symm
  have hfreshP : ∀ z : CutPair, 0 < z.2.1 → 0 < z.2.2 → IsProbabilityMeasure (freshChord k w z) :=
    fun z h1 h2 => StageLaw.isProbabilityMeasure_chordal hk.1 (two_ordered h1 h2)
  set κ₁ : Kernel Curve Curve :=
    ⟨fun c => Kw k w (Λ c).1, (measurable_Kw hk.1 w).comp (measurable_fst.comp hΛm)⟩ with hκ₁
  set κ₂ : Kernel Curve Curve :=
    ⟨fun c => K2 k L₀ R₀ (Λ c).2, (measurable_K2 hk.1 L₀ R₀).comp (measurable_snd.comp hΛm)⟩
    with hκ₂
  have hκ₂f : IsFiniteKernel κ₂ := ⟨⟨1, ENNReal.one_lt_top, fun c => Kw_univ_le _ _ _⟩⟩
  have hTm := measurable_Tm hS
  have hBT : ∀ a ∈ ES S, 0 < Tm S a ∧ (Tm S a : ℝ≥0∞) < a.life := fun a ha =>
    ⟨(hat ha).1, (ES_spec hS ha).1⟩
  have hst := ae_st hk.1 hwo b
  have hrk : ∀ᵐ a ∂μ, a ∈ ES S → rker k w (Tm S) a = κ₁ (cutM S a) := by
    filter_upwards [hst] with a h ha
    have e1 : cSt w (Tm S) a = (Λ (cutM S a)).1 := by
      rw [cSt_eq w _ (Gd.cont ha.1), h _ (hBT a ha).2, hΛa a ha]
    show (histLaw k w.ρL w.ρR (cSt w (Tm S) a)).map _ = _
    rw [e1]; rfl
  have h₁ : ∀ D : Set (Curve × Curve), MeasurableSet D →
      μ {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} =
        ∫⁻ a in ES S, κ₁ (cutM S a) (Prod.mk (cutM S a) ⁻¹' D) ∂μ := by
    intro D hD
    rw [joint_ES hk.1 hwo hS (fun a ha => (hBT a ha).1) hD]
    refine setLIntegral_congr_fun_ae hESm ?_
    filter_upwards [hrk] with a h ha
    rw [h ha]
  have hκ : ∀ᵐ a ∂μ, a ∈ ES S → IsProbabilityMeasure (κ₂ (cutM S a)) ∧
      ∀ B, MeasurableSet B → κ₁ (cutM S a) B ≤ κ₂ (cutM S a) B + ENNReal.ofReal e₂ := by
    filter_upwards [hrk, ae_reword hk.1 hwo hTm hESm hBT, hst] with a h1 h2 h3 ha
    obtain ⟨hg1, hg2, hg3, hg4⟩ := hgaps a ha
    have e2 : κ₂ (cutM S a) = chordal k (.two L₀ R₀ (F a).2.1 (F a).2.2) :=
      K2_eq hk.1 L₀ R₀ hg1 hg2
    have e1 : κ₁ (cutM S a) = chordal k (wd w (sI w b (Tm S a) a).1) := by
      rw [← h1 ha, ← h2 ha, reword_eq_wd, h3 _ (hBT a ha).2]
    refine ⟨by rw [e2]; exact StageLaw.isProbabilityMeasure_chordal hk.1 (two_ordered hg1 hg2),
      fun B hB => ?_⟩
    have e3 : (F a).2 = (sI w b (Tm S a) a).2 := by rw [hΛa a ha]
    rw [e1, e2, hL₀, hR₀, total_left hw, total_right hw]
    refine htv _ (wd_weights hw _) (wd_ordered (sI_ordered hwo b _ a)) b R _ _ hb hR
      (hGP a ha).1.le hg3 hg4 ?_ ?_ B hB
    · rw [e3]; exact wd_left ha.1 hwo hmarks _
    · rw [e3]; exact wd_right ha.1 hwo hmarks _
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_join' hESm (measurable_cutM hS)
    (measurable_rpathAt w hTm) κ₁ κ₂ h₁ hκ
  -- tests on the data
  have hJ4 : ∀ D : Set (CutPair × Curve), MeasurableSet D →
      J {p | p.1 ∈ ES S ∧ (F p.1, p.2) ∈ D} =
        ∫⁻ a in ES S, K2 k L₀ R₀ (F a).2 (Prod.mk (F a) ⁻¹' D) ∂μ := fun D hD =>
    hJ2 ((fun x : Curve × Curve => ((x.1, (Λ x.1).2), x.2)) ⁻¹' D)
      (((measurable_fst.prodMk (measurable_snd.comp (hΛm.comp measurable_fst))).prodMk
        measurable_snd) hD)
  have hrest : ∀ a ∈ ES S, a.life = ⊤ → Stage.liftedFuture a (S.time a) = rpathAt w (Tm S) a :=
    fun a ha hlt => by
      rw [(hat ha).2.1]; exact lifted_eq w ha.1 hlt (T := Tm S) (hat ha).1
  set N : Set Stage := {a | a.life = ⊤ ∧ ¬ aliveHitE S a < a.life} with hN
  have hNm : MeasurableSet N :=
    (PathMeasurable.measurable_life (measurableSet_singleton _)).inter
      (measurableSet_lt (measurable_aliveHitE hS) PathMeasurable.measurable_life).compl
  have hJN : J (Prod.fst ⁻¹' N) ≤ ENNReal.ofReal e₁ := by
    rw [← Measure.map_apply measurable_fst hNm, hJ1]; exact hmiss
  have hJae : ∀ {q : Stage → Prop}, (∀ᵐ a ∂μ, q a) → ∀ᵐ p ∂J, q p.1 := fun {q} h => by
    rw [← hJ1] at h; exact ae_of_ae_map measurable_fst.aemeasurable h
  refine ⟨?_, ⟨J, hJ1, ?_, ?_⟩, ?_⟩
  · -- comparable gaps
    rw [hrestr]
    refine (ae_restrict_iff' hESm).2 (Eventually.of_forall fun a ha => ?_)
    have : S.extremes b a = F a := hdata a ha
    rw [this]; exact hgaps a ha
  · -- the conditional law
    have hJr : J.restrict (Prod.fst ⁻¹' E) = J.restrict (Prod.fst ⁻¹' ES S) :=
      Measure.restrict_congr_set ((hJae hEE).mono fun p h => propext h)
    rw [hJr]
    have hES1 : MeasurableSet (Prod.fst ⁻¹' ES S : Set (Stage × Curve)) := measurable_fst hESm
    set P := J.restrict (Prod.fst ⁻¹' ES S) with hP
    have hFe : (S.extremes b ∘ Prod.fst : Stage × Curve → CutPair) =ᵐ[P] F ∘ Prod.fst :=
      (ae_restrict_iff' hES1).2 (Eventually.of_forall fun p hp => hdata p.1 hp)
    have hF1 : Measurable (F ∘ Prod.fst : Stage × Curve → CutPair) := hFm.comp measurable_fst
    have hposm : MeasurableSet {z : CutPair | 0 < z.2.1 ∧ 0 < z.2.2} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
    have hposa : ∀ᵐ z ∂P.map (S.extremes b ∘ Prod.fst), 0 < z.2.1 ∧ 0 < z.2.2 := by
      rw [Measure.map_congr hFe]
      refine (ae_map_iff hF1.aemeasurable hposm).2 ((ae_restrict_iff' hES1).2
        (Eventually.of_forall fun p hp => ?_))
      exact ⟨(hgaps p.1 hp).1, (hgaps p.1 hp).2.1⟩
    refine ⟨hF1.aemeasurable.congr hFe.symm, measurable_snd.aemeasurable, ?_, ?_, ?_⟩
    · exact ((measurable_K2 hk.1 L₀ R₀).comp measurable_snd).aemeasurable.congr
        (hposa.mono fun z hz => (hfresh z hz.1 hz.2).symm)
    · exact hposa.mono fun z hz => hfreshP z hz.1 hz.2
    · intro A B hA hB
      have e1 : P {ω | (S.extremes b ∘ Prod.fst) ω ∈ A ∧ ω.2 ∈ B} =
          J {p | p.1 ∈ ES S ∧ (F p.1, p.2) ∈ A ×ˢ B} := by
        have h5 : P {ω | (S.extremes b ∘ Prod.fst) ω ∈ A ∧ ω.2 ∈ B} =
            P {ω | F ω.1 ∈ A ∧ ω.2 ∈ B} :=
          measure_congr (hFe.mono fun p hp => propext (by
            show ((S.extremes b ∘ Prod.fst) p ∈ A ∧ p.2 ∈ B) ↔ (F p.1 ∈ A ∧ p.2 ∈ B)
            rw [hp]; exact Iff.rfl))
        have h6 : MeasurableSet {ω : Stage × Curve | F ω.1 ∈ A ∧ ω.2 ∈ B} :=
          (hF1 hA).inter (measurable_snd hB)
        rw [h5, hP, Measure.restrict_apply h6]
        congr 1
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod]
        tauto
      have hKB : Measurable fun a => K2 k L₀ R₀ (F a).2 B :=
        (Measure.measurable_coe hB).comp ((measurable_K2 hk.1 L₀ R₀).comp
          (measurable_snd.comp hFm))
      have e2 : ∫⁻ ω in (S.extremes b ∘ Prod.fst) ⁻¹' A,
          freshChord k w ((S.extremes b ∘ Prod.fst) ω) B ∂P =
          ∫⁻ a in ES S, (F ⁻¹' A).indicator (fun a => K2 k L₀ R₀ (F a).2 B) a ∂μ := by
        have h6 : P.restrict ((S.extremes b ∘ Prod.fst) ⁻¹' A) =
            P.restrict ((F ∘ Prod.fst) ⁻¹' A) :=
          Measure.restrict_congr_set (hFe.mono fun p hp => propext (by
            show ((S.extremes b ∘ Prod.fst) p ∈ A) ↔ _
            rw [hp]; exact Iff.rfl))
        rw [h6, ← lintegral_indicator (hF1 hA), ← hJ1,
          setLIntegral_map hESm (hKB.indicator (hFm hA)) measurable_fst]
        refine setLIntegral_congr_fun hES1 fun p hp => ?_
        by_cases hpA : F p.1 ∈ A
        · rw [indicator_of_mem (show p ∈ (F ∘ Prod.fst) ⁻¹' A from hpA),
            indicator_of_mem (show p.1 ∈ F ⁻¹' A from hpA)]
          show freshChord k w (S.extremes b p.1) B = _
          rw [hdata p.1 hp, hfresh _ (hgaps p.1 hp).1 (hgaps p.1 hp).2.1]
        · rw [indicator_of_notMem (show p ∉ (F ∘ Prod.fst) ⁻¹' A from hpA),
            indicator_of_notMem (show p.1 ∉ F ⁻¹' A from hpA)]
      rw [e1, hJ4 _ (hA.prod hB), e2]
      refine lintegral_congr fun a => ?_
      by_cases ha : F a ∈ A
      · rw [mk_preimage_prod_right ha, indicator_of_mem (show a ∈ F ⁻¹' A from ha)]
      · rw [mk_preimage_prod_right_eq_empty ha, measure_empty,
          indicator_of_notMem (show a ∉ F ⁻¹' A from ha)]
  · -- the future agrees with the fresh chord
    refine ENNReal.toReal_le_of_le_ofReal herr0 (le_trans ?_ heeE)
    refine le_trans (measure_mono_ae (t := Prod.fst ⁻¹' N ∪
      {p | p.1 ∈ ES S ∧ rpathAt w (Tm S) p.1 ≠ p.2}) ?_)
      ((measure_union_le _ _).trans (add_le_add hJN hJ3))
    filter_upwards [hJae hGd, hJae hEE] with p hp1 hp2
    rintro ⟨h7, h8⟩
    by_cases h9 : p.1 ∈ ES S
    · refine Or.inr ⟨h9, fun h10 => h8 ⟨hp2.2 h9, ?_⟩⟩
      show Stage.liftedFuture p.1 (S.time p.1) = p.2
      rw [hrest p.1 h9 h7, h10]
    · exact Or.inl ⟨h7, fun h10 => h9 ⟨hp1, h10⟩⟩
  · -- the transfer of small events
    intro A p hA hp hAp
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
    have hπm : Measurable fun a : Stage => (F a, rpathAt w (Tm S) a) :=
      hFm.prodMk (measurable_rpathAt w hTm)
    set S₁ : Set Stage := N ∪ {a | a ∈ ES S ∧ (F a, rpathAt w (Tm S) a) ∈ A} with hS₁
    have hS₁m : MeasurableSet S₁ := hNm.union (hESm.inter (hπm hA))
    have h7 : μ {a | a.life = ⊤ ∧ (a ∉ E ∨ (S.extremes b a, Stage.liftedFuture a (S.time a)) ∈ A)}
        ≤ μ S₁ := by
      refine measure_mono_ae ?_
      filter_upwards [hGd, hEE] with a ha1 ha2
      rintro ⟨h8, h9⟩
      by_cases h10 : a ∈ ES S
      · refine Or.inr ⟨h10, ?_⟩
        rcases h9 with h9 | h9
        · exact absurd (ha2.2 h10) h9
        · rwa [hdata a h10, hrest a h10 h8] at h9
      · exact Or.inl ⟨h8, fun h11 => h10 ⟨ha1, h11⟩⟩
    refine h7.trans ?_
    have h8 : μ S₁ = J (Prod.fst ⁻¹' S₁) := by rw [← Measure.map_apply measurable_fst hS₁m, hJ1]
    have hsub : (Prod.fst ⁻¹' S₁ : Set (Stage × Curve)) ⊆ (Prod.fst ⁻¹' N ∪
        {p | p.1 ∈ ES S ∧ rpathAt w (Tm S) p.1 ≠ p.2}) ∪ {p | p.1 ∈ ES S ∧ (F p.1, p.2) ∈ A} := by
      rintro x (hx | ⟨hx1, hx2⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hx3 : rpathAt w (Tm S) x.1 = x.2
        · exact Or.inr ⟨hx1, by rwa [hx3] at hx2⟩
        · exact Or.inl (Or.inr ⟨hx1, hx3⟩)
    have h9 : J {p | p.1 ∈ ES S ∧ (F p.1, p.2) ∈ A} ≤ ENNReal.ofReal p := by
      rw [hJ4 A hA]
      have h10 : ∀ᵐ a ∂μ.restrict (ES S), K2 k L₀ R₀ (F a).2 (Prod.mk (F a) ⁻¹' A) ≤
          ENNReal.ofReal p := by
        rw [hrestr] at hAp
        filter_upwards [hAp, ae_restrict_mem hESm] with a h11 h12
        have h13 : S.extremes b a = F a := hdata a h12
        rw [h13] at h11
        have hpr := hfreshP (F a) (hgaps a h12).1 (hgaps a h12).2.1
        rw [← hfresh _ (hgaps a h12).1 (hgaps a h12).2.1,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal h11
      refine (lintegral_mono_ae h10).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_of_le_one_right zero_le prob_le_one
    rw [h8]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add hJN hJ3)) h9).trans ?_))
    rw [add_comm p err, ENNReal.ofReal_add herr0 hp]
    exact add_le_add heeE le_rfl

end IGBlueprint.Lib.N10_6Fin
