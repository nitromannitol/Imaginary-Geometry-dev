import IGBlueprint.Lib.N2_9C
import IGBlueprint.Lib.N2_8Transfer

/-!
# Node 2.9, close: a measurable set of generated stages, and the target event

`Egen` is a measurable set of stages on which `Stage.generated` holds (`generated_of_mem`) and
which contains almost every stage of any stage law (`ae_mem_Egen`). It is the good set `G8` of
node 2.8 without its injectivity part, with three countable conditions added at dyadic times:
the trace stays in the closed upper half-plane up to the lifetime, is constant after a finite
lifetime, and runs off to infinity when the lifetime is infinite. With continuity of the trace
these give the last three clauses of `generated`.

Then `target_positive` pulls the positive stopped event back to the stage law, and `n2_9_of`
closes 2.9 from 2.4 (part 2) and 2.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_9

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StageLaw
open InteractingSLE InteractingSLE.Sec2.Assembly

/-! ### Dyadic upper approximations -/

theorem dyad_up (n : ℕ) (t : ℝ≥0) :
    (dyad n (flr n t + 1) : ℝ) = dyad n (flr n t) + 1 / 2 ^ n := by
  unfold dyad
  push_cast
  ring

theorem lt_dyad_up (n : ℕ) (t : ℝ≥0) : t < dyad n (flr n t + 1) := by
  have h1 := sub_lt_dyad_flr n t
  have h2 := dyad_up n t
  rw [← NNReal.coe_lt_coe, h2]
  linarith

theorem tendsto_dyad_up (t : ℝ≥0) : Tendsto (fun n => dyad n (flr n t + 1)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / 2 ^ n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => NNReal.coe_le_coe.2 (lt_dyad_up n t).le) fun n => ?_
  have h3 : (dyad n (flr n t) : ℝ) ≤ t := by exact_mod_cast dyad_flr_le n t
  show (dyad n (flr n t + 1) : ℝ) ≤ t + 1 / 2 ^ n
  rw [dyad_up n t]
  linarith

/-! ### The good set -/

/-- A measurable set of generated stages containing almost every run. -/
def Egen : Set Stage :=
  {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧ a.W 0 = 0 ∧
    decide (Continuous a.η) = true ∧ (a.W, a.life) ∈ Sec7.RandRestart.traceSet ∧
    (∀ n k : ℕ, ((dyad n k : ℝ≥0) : ℝ≥0∞) < a.life →
      a.η (dyad n k) = LP.traceAt (dyad n k) a.W) ∧
    a.η 0 = 0 ∧
    (∀ n k : ℕ, ((dyad n k : ℝ≥0) : ℝ≥0∞) ≤ a.life → 0 ≤ (a.η (dyad n k)).im) ∧
    (∀ n k n' k' : ℕ, a.life ≤ ((dyad n k : ℝ≥0) : ℝ≥0∞) →
      a.life ≤ ((dyad n' k' : ℝ≥0) : ℝ≥0∞) → a.η (dyad n k) = a.η (dyad n' k')) ∧
    (a.life = ⊤ → ∀ M : ℕ, ∃ T : ℕ, ∀ n k : ℕ, (T : ℝ≥0) ≤ dyad n k →
      (M : ℝ) ≤ ‖a.η (dyad n k)‖)}

theorem measurableSet_Egen : MeasurableSet Egen := by
  have mL := N2_8Transfer.measurable_life
  have mη := N2_8Transfer.measurable_eta_at
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ ?_))))))))
  · exact measurableSet_setOfPred.1 (N2_8Transfer.measurable_flag (measurableSet_singleton true))
  · exact measurableSet_setOfPred.1
      (((measurable_pi_apply 0).comp N2_8Transfer.measurable_W) (measurableSet_singleton 0))
  · exact measurableSet_setOfPred.1
      (N2_8Transfer.measurable_etaFlag (measurableSet_singleton true))
  · exact measurableSet_setOfPred.1
      ((N2_8Transfer.measurable_W.prodMk mL) Sec7.RandRestart.measurableSet_traceSet)
  · refine Measurable.forall fun n => Measurable.forall fun k => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const mL)) ?_
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun (mη _)
      ((LP.measurable_traceAt _).comp N2_8Transfer.measurable_W))
  · exact measurableSet_setOfPred.1 ((mη 0) (measurableSet_singleton 0))
  · refine Measurable.forall fun n => Measurable.forall fun k => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le measurable_const mL)) ?_
    exact measurableSet_setOfPred.1
      (measurableSet_le measurable_const (Complex.measurable_im.comp (mη _)))
  · refine Measurable.forall fun n => Measurable.forall fun k => Measurable.forall fun n' =>
      Measurable.forall fun k' => Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le mL measurable_const)) (Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_le mL measurable_const)) ?_)
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun (mη _) (mη _))
  · refine Measurable.imp (measurableSet_setOfPred.1 (mL (measurableSet_singleton ⊤)))
      (Measurable.forall fun M => Measurable.exists fun T => Measurable.forall fun n =>
      Measurable.forall fun k => Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (mη _).norm)

theorem generated_of_mem {a : Stage} (ha : a ∈ Egen) : a.generated := by
  obtain ⟨hf, h0, hcη, hTr, hagree, hη0, him, hconst, hinf⟩ := ha
  have hc : Continuous a.W := (of_decide_eq_true hf).1
  have hcη' : Continuous a.η := of_decide_eq_true hcη
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun hL => ?_⟩
  · have hlim : 0 < a.life → a.life < ⊤ →
        ∃ w₀ : ℝ, Tendsto a.W (𝓝[<] a.life.toNNReal) (𝓝 w₀) :=
      fun _ _ => ⟨_, hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    obtain ⟨η', hη', -⟩ := (Sec7.RandRestart.mem_traceSet_iff hc.continuousOn h0 hlim).1 hTr
    have heq : ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life → a.η s = η' s := fun s hs =>
      N2_8Transfer.eq_of_dyad hcη'.continuousOn hη'.2.1 (fun m j hmj => by
        rw [hagree m j hmj]
        exact LP.traceAt_eq_of_isGeneratingTrace hη' hc.continuousOn h0 hmj) hs
    refine ⟨hη0, hcη'.continuousOn, fun t ht => ?_⟩
    have himg : a.η '' Icc 0 t = η' '' Icc 0 t :=
      image_congr fun s hs => heq s (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs.2) ht)
    rw [himg]
    exact hη'.2.2 t ht
  · have hlim : Tendsto (fun n => (a.η (dyad n (flr n t))).im) atTop (𝓝 (a.η t).im) :=
      (Complex.continuous_im.tendsto _).comp ((hcη'.tendsto t).comp (tendsto_dyad_flr t))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n =>
      him n _ ((ENNReal.coe_le_coe.2 (dyad_flr_le n t)).trans ht))
  · have hLt : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have hLc : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hLt
    have hup : ∀ s : ℝ≥0, a.life ≤ s → ∀ n,
        a.life ≤ ((dyad n (flr n s + 1) : ℝ≥0) : ℝ≥0∞) :=
      fun s hs n => hs.trans (ENNReal.coe_le_coe.2 (lt_dyad_up n s).le)
    have h1 := (hcη'.tendsto t).comp (tendsto_dyad_up t)
    have h2 := (hcη'.tendsto a.life.toNNReal).comp (tendsto_dyad_up a.life.toNNReal)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact hconst _ _ _ _ (hup _ hLc.ge n) (hup _ ht n)
  · have hn : Tendsto (fun t => ‖a.η t‖) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨T, hT⟩ := hinf hL ⌈b⌉₊
      refine eventually_atTop.2 ⟨(T : ℝ≥0), fun t ht => ?_⟩
      have hl : Tendsto (fun n => ‖a.η (dyad n (flr n t + 1))‖) atTop (𝓝 ‖a.η t‖) :=
        (continuous_norm.tendsto _).comp ((hcη'.tendsto t).comp (tendsto_dyad_up t))
      exact (Nat.le_ceil b).trans (ge_of_tendsto hl (Eventually.of_forall fun n =>
        hT n _ (ht.trans (lt_dyad_up n t).le)))
    have h3 : Tendsto a.η atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1 hn
    have h4 : Tendsto a.η atTop (coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact h3
    exact OnePoint.tendsto_coe_infty.comp h4

theorem mem_Egen {a : Stage} {w : Word} (hfz : a.toDrive.frozen w) (hg : a.generated)
    (h0 : a.W 0 = 0) : a ∈ Egen := by
  have hc : Continuous a.W := hfz.1
  have hcη := N2_8Transfer.continuous_eta hg
  have hlim : 0 < a.life → a.life < ⊤ →
      ∃ w₀ : ℝ, Tendsto a.W (𝓝[<] a.life.toNNReal) (𝓝 w₀) :=
    fun _ _ => ⟨_, hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  refine ⟨decide_eq_true ⟨hfz.1, hfz.2.1⟩, h0, decide_eq_true hcη, ?_, fun n k hd => ?_,
    hg.1.1, fun n k hd => hg.2.1 _ hd, fun n k n' k' h1 h2 => ?_, fun hL M => ?_⟩
  · exact (Sec7.RandRestart.mem_traceSet_iff hc.continuousOn h0 hlim).2
      ⟨a.η, hg.1, fun hL => N2_8Transfer.tendsto_norm_of_pole (hg.2.2.2 hL)⟩
  · exact (LP.traceAt_eq_of_isGeneratingTrace hg.1 hc.continuousOn h0 hd).symm
  · rw [hg.2.2.1 _ h1, hg.2.2.1 _ h2]
  · obtain ⟨T0, hT0⟩ := eventually_atTop.1
      (tendsto_atTop.1 (N2_8Transfer.tendsto_norm_of_pole (hg.2.2.2 hL)) (M : ℝ))
    exact ⟨⌈T0⌉₊, fun n k hk => hT0 _ ((Nat.le_ceil T0).trans hk)⟩

/-- Almost every stage of a stage law lies in `Egen`. -/
theorem ae_mem_Egen {q : ℝ} {w : Word} {μ : Measure Stage} (hμ : IsStageLaw q w μ) :
    ∀ᵐ a ∂μ, a ∈ Egen := by
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ Egen := by
    filter_upwards [hae, hE.2.2.2.2] with ω hω hp
    exact mem_Egen hω.1 hω.2 hp.1
  rw [← hmap]
  exact (ae_map_iff hXm.aemeasurable measurableSet_Egen).2 hgood

/-! ### The target event -/

theorem target_positive {r ε : ℝ} (hr : r ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 (r / 4))
    (h : Positive ((box r).stopped 6 (wT ε)) (Cev (box r).union r)) :
    Positive (stageLaw 6 (wT ε)) {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧
      a.toDrive.swallows 1 t ∧ a.toDrive.swallows (1 + ε) t ∧
      ∀ u, u ≤ t → r < ‖a.η u - 1‖} := by
  have hS : IsStageLaw 6 (wT ε) (stageLaw 6 (wT ε)) :=
    Classical.epsilon_spec (exists_isStageLaw (by norm_num) (ready_wT hε.1).1)
  have hE := ae_mem_Egen hS
  have hpath : Stage.path =ᵐ[stageLaw 6 (wT ε)] fun a => Curve.ofRaw (raw a) := by
    filter_upwards [hE] with a ha
    exact path_eq_raw (good_of_generated (generated_of_mem ha))
  obtain ⟨B, hBm, hBC, hBpos⟩ := h
  have hT := measurable_through (isClosed_union_box r)
  have hC := measurable_path' (hT hBm)
  have hpos : Positive (stageLaw 6 (wT ε))
      ((fun a => Curve.ofRaw (raw a)) ⁻¹' ((fun c : Curve => c.through (box r).union) ⁻¹' B)) := by
    refine ⟨_, hC, subset_rfl, ?_⟩
    rw [Boxes.stopped, Measure.map_apply hT hBm, chordal, Measure.map_congr hpath,
      Measure.map_apply measurable_path' (hT hBm)] at hBpos
    exact hBpos
  refine positive_mono_ae hpos ?_
  filter_upwards [hE, hpath] with a ha hpa hmem
  have hg := generated_of_mem ha
  have hc : a.path.through (box r).union ∈ Cev (box r).union r := by
    have h1 : (Curve.ofRaw (raw a)).through (box r).union ∈ B := hmem
    rw [← hpa] at h1
    exact hBC h1
  exact target_of_evG hg (of_decide_eq_true ha.1).1 ha.2.1 hr.1 hε.1
    (by linarith [hε.2, hr.1]) (evG_of_through hg hr.1 hc)

/-! ### Side conditions of 2.4 and 2.5 for the passive word -/

theorem one_eq_wP : Word.one .right 1 0 = wP := by
  simp [Word.one, Side.select, wP]

theorem zero_lt_avoid : (0 : ℝ) < avoid 6 := by
  norm_num [avoid]

theorem wP_hyps : wP.ordered ∧ (1 : ℝ) ∈ wP.sites .right ∧ (1 : ℝ) ∈ Side.right.ray ∧
    wP.nearerLegal .right 1 ∧ crit 6 < wP.cum .right |1| := by
  refine ⟨ready_wP.1, ⟨0, by simp [Word.atSide, Side.select, wP]⟩, ?_,
    fun r _ _ => by rw [cum_wP]; norm_num, by rw [cum_wP]; norm_num [crit]⟩
  show 0 < Side.right.sign * 1
  simp [Side.sign]

/-- **2.9 from 2.4 (part 2) and 2.5.** -/
theorem n2_9_of
    (h4 : ∀ᵐ a ∂stageLaw 6 (Word.one .right 1 0), ∃ t, a.toDrive.contact .right 0 t ∧
      a.toDrive.swallows 1 t ∧ (a.η t).im = 0)
    (h5 : ∀ᵐ a ∂stageLaw 6 wP, ∀ t, a.toDrive.swallows 1 t → a.η t ≠ ((1 : ℝ) : ℂ)) :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ ∀ ε : ℝ, ε ∈ Ioo 0 (r / 4) →
      Positive (stageLaw 6 (wT ε))
        {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.toDrive.swallows 1 t ∧
          a.toDrive.swallows (1 + ε) t ∧ ∀ u, u ≤ t → r < ‖a.η u - 1‖} := by
  rw [one_eq_wP] at h4
  have h4' : ∀ᵐ a ∂stageLaw 6 wP, ∃ t, a.toDrive.swallows 1 t := by
    filter_upwards [h4] with a ha
    obtain ⟨t, -, ht, -⟩ := ha
    exact ⟨t, ht⟩
  obtain ⟨r, hr, hP⟩ := stopped_passive h4' h5
  exact ⟨r, hr, fun ε hε => target_positive hr hε (stopped_positive hr hε hP)⟩

end IGBlueprint.Lib.N2_9
