import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.S08Data

/-!
# Node 8.3, piece D: after reaching radius `√L` the walk lives forever and stays far out
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib

/-- Curves with a finite life bounded by `M`, or with an infinite life which after reaching `M`
stay beyond `8 B`, both read at rational times. -/
def goodFar (B M : ℝ) : Set Stage :=
  {a | (a.life < ⊤ ∧ ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life →
      ‖a.η (q : ℝ).toNNReal‖ ≤ M) ∨
    (a.life = ⊤ ∧ ∀ q r : ℚ, (q : ℝ).toNNReal ≤ (r : ℝ).toNNReal →
      M ≤ ‖a.η (q : ℝ).toNNReal‖ → 8 * B ≤ ‖a.η (r : ℝ).toNNReal‖)}

theorem measurableSet_goodFar (B M : ℝ) : MeasurableSet (goodFar B M) := by
  have hl : Measurable fun a : Stage => a.life := PathMeasurable.measurable_life
  have hη : ∀ t : ℝ≥0, Measurable fun a : Stage => ‖a.η t‖ := fun t =>
    (PathMeasurable.measurable_eta_at t).norm
  have h1 : MeasurableSet {a : Stage | ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life →
      ‖a.η (q : ℝ).toNNReal‖ ≤ M} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    have e : {a : Stage | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life →
        ‖a.η (q : ℝ).toNNReal‖ ≤ M} =
        {a : Stage | (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life}ᶜ ∪
          {a : Stage | ‖a.η (q : ℝ).toNNReal‖ ≤ M} := by
      ext a; exact imp_iff_not_or
    rw [e]
    exact (measurableSet_le measurable_const hl).compl.union
      (measurableSet_le (hη _) measurable_const)
  have h2 : MeasurableSet {a : Stage | ∀ q r : ℚ, (q : ℝ).toNNReal ≤ (r : ℝ).toNNReal →
      M ≤ ‖a.η (q : ℝ).toNNReal‖ → 8 * B ≤ ‖a.η (r : ℝ).toNNReal‖} := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_
    have e : {a : Stage | M ≤ ‖a.η (q : ℝ).toNNReal‖ → 8 * B ≤ ‖a.η (r : ℝ).toNNReal‖} =
        {a : Stage | M ≤ ‖a.η (q : ℝ).toNNReal‖}ᶜ ∪
          {a : Stage | 8 * B ≤ ‖a.η (r : ℝ).toNNReal‖} := by
      ext a; exact imp_iff_not_or
    rw [e]
    exact (measurableSet_le measurable_const (hη _)).compl.union
      (measurableSet_le measurable_const (hη _))
  exact ((hl measurableSet_Iio).inter h1).union ((hl (measurableSet_singleton _)).inter h2)

theorem continuous_eta_of_generated {a : Stage} (hg : a.generated) : Continuous a.η := by
  by_cases htop : a.life = ⊤
  · have h := hg.1.2.1
    rw [show {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} = univ by
      ext t; simp [htop]] at h
    exact continuousOn_univ.1 h
  · have hL : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal htop
    have e : a.η = fun t => a.η (min t a.life.toNNReal) := by
      funext t
      rcases le_total t a.life.toNNReal with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        exact hg.2.2.1 t (by rw [← hL]; exact_mod_cast h)
    rw [e]
    exact hg.1.2.1.comp_continuous (continuous_id.min continuous_const) fun t =>
      show ((min t a.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life by
        rw [← hL]; exact ENNReal.coe_le_coe.2 (min_le_right _ _)

/-- On a continuous curve the finite branch of `goodFar` holds at all times. -/
theorem goodFar_fin {B M : ℝ} {a : Stage} (hc : Continuous a.η) (ha : a ∈ goodFar B M)
    (hfin : a.life < ⊤) (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ a.life) : ‖a.η t‖ ≤ M := by
  have h := (ha.resolve_right fun h => hfin.ne h.1).2
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using h 0 (by simp)
  have hg : Continuous fun x : ℝ => ‖a.η x.toNNReal‖ :=
    (hc.comp continuous_real_toNNReal).norm
  have htpos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht0
  have hsub : Ioo (0 : ℝ) t ∩ range (Rat.cast : ℚ → ℝ) ⊆ {x | ‖a.η x.toNNReal‖ ≤ M} := by
    rintro x ⟨hx, q, rfl⟩
    refine h q (le_trans ?_ ht)
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hx.2.le)
  have h1 := closure_minimal hsub (isClosed_le hg continuous_const)
  have h2 : Icc (0 : ℝ) t ⊆ closure (Ioo (0 : ℝ) t ∩ range (Rat.cast : ℚ → ℝ)) := by
    rw [← closure_Ioo htpos.ne]
    exact closure_minimal
      ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo) isClosed_closure
  have := h1 (h2 ⟨htpos.le, le_rfl⟩)
  simpa using this

/-- On a continuous curve the infinite branch of `goodFar` holds at all times. -/
theorem goodFar_inf {B M : ℝ} {a : Stage} (hc : Continuous a.η) (ha : a ∈ goodFar B M)
    (htop : a.life = ⊤) (s t : ℝ≥0) (hst : s ≤ t) (hs : M < ‖a.η s‖) :
    8 * B ≤ ‖a.η t‖ := by
  have h := (ha.resolve_left fun h => h.1.ne htop).2
  have hg : Continuous fun x : ℝ => ‖a.η x.toNNReal‖ :=
    (hc.comp continuous_real_toNNReal).norm
  obtain ⟨q, hqs, hqM⟩ : ∃ q : ℚ, (q : ℝ).toNNReal ≤ s ∧ M ≤ ‖a.η (q : ℝ).toNNReal‖ := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact ⟨0, by simp, by simpa using hs.le⟩
    have hspos : (0 : ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hs0
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (isOpen_lt continuous_const hg : IsOpen {x : ℝ | M < ‖a.η x.toNNReal‖}) (s : ℝ)
      (by simpa using hs)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) - δ < s by linarith)
    refine ⟨q, Real.toNNReal_le_iff_le_coe.2 hq2.le, (hball ?_).le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsub : Ioi (t : ℝ) ∩ range (Rat.cast : ℚ → ℝ) ⊆ {x | 8 * B ≤ ‖a.η x.toNNReal‖} := by
    rintro x ⟨hx, r, rfl⟩
    refine h q r (hqs.trans (hst.trans ?_)) hqM
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t.coe_nonneg.trans (le_of_lt hx))]
    exact le_of_lt hx
  have h1 := closure_minimal hsub (isClosed_le continuous_const hg)
  have h2 : Ici (t : ℝ) ⊆ closure (Ioi (t : ℝ) ∩ range (Rat.cast : ℚ → ℝ)) := by
    rw [← closure_Ioi]
    exact closure_minimal
      ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioi) isClosed_closure
  have := h1 (h2 (mem_Ici.2 le_rfl))
  simpa using this

theorem exists_goodFar {B : ℝ} {a : Stage} (hg : a.generated) :
    ∃ m : ℕ, a ∈ goodFar B (m + 1) := by
  have hc := continuous_eta_of_generated hg
  by_cases htop : a.life = ⊤
  · have h1 := N2_8Transfer.tendsto_norm_of_pole (hg.2.2.2 htop)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually_ge_atTop (8 * B))
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_gt M0
    refine ⟨m, Or.inr ⟨htop, fun q r hqr hq => ?_⟩⟩
    refine hT _ (le_trans ?_ hqr)
    by_contra hlt
    have := hM0 _ ⟨zero_le, (not_le.1 hlt).le⟩
    linarith
  · obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := a.life.toNNReal)).exists_bound_of_continuousOn
      hc.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_gt M0
    refine ⟨m, Or.inl ⟨lt_top_iff_ne_top.2 htop, fun q hq => ?_⟩⟩
    have := hM0 (q : ℝ).toNNReal ⟨zero_le,
      ENNReal.coe_le_coe.1 (le_trans hq (le_of_eq (ENNReal.coe_toNNReal htop).symm))⟩
    linarith

theorem goodFar_mono {B M M' : ℝ} (h : M ≤ M') : goodFar B M ⊆ goodFar B M' := by
  rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, fun q hq => (h2 q hq).trans h⟩
  · exact Or.inr ⟨h1, fun q r hqr hq => h2 q r hqr (h.trans hq)⟩

/-- A dilation by `d` close to `1` keeps a curve good, with slightly worse constants. -/
theorem goodFar_dilate {B M ε : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M) (hε : ε ≤ 1 / 4) {w v : Word}
    {a b : Stage} (hal : N8_1StageAlign.AlignAt w v ε a b) (hg : a.generated)
    (ha : a ∈ goodFar B M) : b ∈ goodFar (3 * B / 4) (2 * M) := by
  obtain ⟨d, hd0, hd1, -, hlife, hηW, -⟩ := hal
  have hc := continuous_eta_of_generated hg
  rw [abs_le] at hd1
  have hdl : 3 / 4 ≤ (d : ℝ) := by linarith [hd1.1]
  have hdu : (d : ℝ) ≤ 5 / 4 := by linarith [hd1.2]
  have hd2 : (d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hd0.ne'
  have hdne : ((d : ℝ≥0∞)) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd0.ne')
  have hnorm : ∀ u : ℝ≥0, ((u / d ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ a.life →
      ‖b.η u‖ = (d : ℝ) * ‖a.η (u / d ^ 2)‖ := fun u hu => by
    have h := (hηW _ hu).1
    rw [mul_div_cancel₀ u hd2] at h
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg d.coe_nonneg]
  by_cases htop : a.life = ⊤
  · have hbtop : b.life = ⊤ := by
      rw [hlife, htop, ENNReal.mul_top hdne]
    refine Or.inr ⟨hbtop, fun q r hqr hq => ?_⟩
    rw [hnorm _ (by rw [htop]; exact le_top)] at hq ⊢
    have h1 : M < ‖a.η ((q : ℝ).toNNReal / d ^ 2)‖ := by
      by_contra h
      have := mul_le_mul hdu (not_lt.1 h) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
      linarith
    have h2 := goodFar_inf hc ha htop _ ((r : ℝ).toNNReal / d ^ 2) (by gcongr) h1
    have := mul_le_mul hdl h2 (by positivity) d.coe_nonneg
    linarith
  · have hbfin : b.life < ⊤ := by
      rw [hlife]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (lt_top_iff_ne_top.2 htop)
    refine Or.inl ⟨hbfin, fun q hq => ?_⟩
    have h0 : (((q : ℝ).toNNReal / d ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
      rw [ENNReal.coe_div hd2, ENNReal.coe_pow]
      exact ENNReal.div_le_of_le_mul' (hq.trans_eq hlife)
    rw [hnorm _ h0]
    have h1 := goodFar_fin hc ha (lt_top_iff_ne_top.2 htop) _ h0
    have := mul_le_mul hdu h1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    linarith

theorem laterTail (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hm : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (hL : Tendsto L atTop atTop)
    (B : ℝ) (hB1 : 1 ≤ B) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ n in atTop, stageLaw k (v n)
      {c | ∃ s : ℝ≥0, (s : ℝ≥0∞) < c.life ∧ ‖c.η s‖ = √(L n) ∧ (∀ u < s, ‖c.η u‖ < √(L n)) ∧
        ¬ (c.life = ⊤ ∧ ∀ u : ℝ≥0, s ≤ u → 4 * B < ‖c.η u‖)} ≤ ε := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_stageLaw hk.1 hm.1.1
  have hgenw : ∀ᵐ a ∂stageLaw k w, a.generated := by
    filter_upwards [N8_2Arc.ae_gen_stageLaw hk.1 hm.1.1] with a ha
    exact N4_6Gen.generated_of_mem ha
  obtain ⟨m, hmM⟩ : ∃ m : ℕ, stageLaw k w (goodFar B (m + 1))ᶜ ≤ ε / 2 := by
    have h0 : stageLaw k w (⋂ m : ℕ, (goodFar B (m + 1))ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hgenw] with a ha h
      obtain ⟨m, hm⟩ := exists_goodFar (B := B) ha
      exact mem_iInter.1 h m hm
    have hanti : Antitone fun m : ℕ => (goodFar B (m + 1))ᶜ := fun i j hij =>
      compl_subset_compl.2 (goodFar_mono (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith))
    have h := tendsto_measure_iInter_atTop (μ := stageLaw k w)
      (fun m : ℕ => (measurableSet_goodFar B (m + 1)).compl.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [h0] at h
    exact (ENNReal.tendsto_nhds_zero.1 h _ (ENNReal.half_pos hε.ne')).exists
  have hAS : AllowedSplits k w v := fun x hx => absurd hx (hd x)
  obtain ⟨J, εs, hJ, hεs, hHP⟩ := N8_1StageAlign.n8_1_clause1_exact hk hm hAS
  set M : ℝ := m + 1 with hM
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hHP _ (ENNReal.half_pos hε.ne'),
    hεs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    hL.eventually_gt_atTop ((2 * M) ^ 2)] with n hn1 hn2 hn3
  haveI : IsProbabilityMeasure (stageLaw k (v n)) :=
    StageLaw.isProbabilityMeasure_stageLaw hk.1 (hm.2.1 n).1
  have hsq : 2 * M < √(L n) := by
    rw [show 2 * M = √((2 * M) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn3
  set G : Set Stage := goodFar (3 * B / 4) (2 * M) with hG
  have hgenv : ∀ᵐ a ∂stageLaw k (v n), a.generated := by
    filter_upwards [N8_2Arc.ae_gen_stageLaw hk.1 (hm.2.1 n).1] with a ha
    exact N4_6Gen.generated_of_mem ha
  refine (measure_mono_ae (t := Gᶜ) ?_).trans ?_
  · filter_upwards [hgenv] with c hcg
    rintro ⟨s, hs, hsR, -, hbad⟩ hcG
    have hc := continuous_eta_of_generated hcg
    refine hbad ?_
    by_cases htop : c.life = ⊤
    · refine ⟨htop, fun u hu => ?_⟩
      have := goodFar_inf hc hcG htop s u hu (by rw [hsR]; exact hsq)
      linarith
    · have := goodFar_fin hc hcG (lt_top_iff_ne_top.2 htop) s hs.le
      rw [hsR] at this
      linarith
  have hsnd : stageLaw k (v n) Gᶜ = J n (Prod.snd ⁻¹' Gᶜ) := by
    rw [← (hJ n).2, Measure.map_apply measurable_snd]
    exact (measurableSet_goodFar _ _).compl
  have hfst : J n (Prod.fst ⁻¹' (goodFar B M)ᶜ) ≤ ε / 2 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_goodFar _ _).compl, (hJ n).1]
    exact hmM
  have hgenJ : ∀ᵐ p ∂J n, p.1.generated := by
    have h := hgenw
    rw [← (hJ n).1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  rw [hsnd]
  refine (measure_mono_ae (t := {p : Stage × Stage |
    ¬ (N8_1StageAlign.AlignAt w (v n) (εs n) p.1 p.2 ∧
      (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal))} ∪
      Prod.fst ⁻¹' (goodFar B M)ᶜ) ?_).trans ?_
  · filter_upwards [hgenJ] with p hp hbad
    by_contra h
    rw [mem_union, not_or] at h
    have h1 := not_not.1 h.1
    have h2 : p.1 ∈ goodFar B M := not_not.1 h.2
    exact hbad (goodFar_dilate (by linarith) hM1 hn2 h1.1 hp h2)
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn1 hfst
    _ = ε := ENNReal.add_halves _

end IGBlueprint.Lib.N8_3
