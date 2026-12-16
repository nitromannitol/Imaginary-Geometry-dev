import IGBlueprint.Lib.N6_1C9
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_5Stage
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Supplement.GB6LifeBase

/-!
# Node 2.9, the passive event

Under the stage law of the passive word `wP = (1, 0)`:
* the lifetime is infinite (weight `0` never meets the threshold), `life_eq_top_of_runs`;
* a generated trace does not visit a real point while that point is exposed
  (`eta_ne_of_exposed`, from the tip convergence of the inverse forward map and Leo's
  `not_isForwardSol_of_tip`);
* with almost sure swallowing of `1` (node 2.4) and no landing at `1` (node 2.5), the trace stays
  at positive distance from `1` up to the swallowing, and a countable union over the distances
  `1 / (k + 1)` of measurable events (`Bk`) gives a radius `r` with a positive event
  (`passive_positive_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_1C

open IGBlueprint

/-- The passive event: `1` is swallowed before the lifetime, the trace staying `r` away from `1`. -/
def evP (r : ℝ) : Set Stage :=
  {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.toDrive.swallows 1 t ∧
    ∀ u, u ≤ t → r < ‖a.η u - 1‖}

/-! ### Infinite lifetime -/

theorem not_threshold_wP (w₀ : ℝ) (vL : Fin wP.left.length → ℝ) (vR : Fin wP.right.length → ℝ) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition wP.ρL wP.ρR w₀ vL vR := by
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => vL i = w₀), wP.ρL i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have := i.2
      simp [wP] at this
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => vR i = w₀), wP.ρR i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      fin_cases i
      simp [Word.ρR, wP]
  rintro (h | h)
  · rw [h1] at h
    norm_num at h
  · rw [h2] at h
    norm_num at h

theorem life_eq_top_of_runs {e : Experiment} {X : e.space → Stage} (hR : Runs 6 wP e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := hp
  obtain ⟨hW, hV, -⟩ := hfg.1
  by_contra hne
  have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
  rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
  · refine not_threshold_wP 0 _ _ (h0 ?_)
    show (X ω).life = 0
    rw [← hT', ← h]
    rfl
  · refine not_threshold_wP ((X ω).W (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.left wP i (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.right wP i (X ω).life.toNNReal)
      (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
    exact hW.prodMk ((continuous_pi fun (i : Fin wP.left.length) => hV .left i.val).prodMk
      (continuous_pi fun (i : Fin wP.right.length) => hV .right i.val))

/-! ### The trace does not visit an exposed point -/

theorem eta_ne_of_exposed {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {x : ℝ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < a.life) (hx : a.toDrive.exposed x u) :
    a.η u ≠ (x : ℂ) := by
  intro he
  obtain ⟨fsol, hsol⟩ := hx
  have htip := InteractingSLE.IsGeneratingTrace.tendsto_fwdMapInv_tip hg.1 hW.continuousOn hW0 hu
  rw [he] at htip
  have hU : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hU0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  exact InteractingSLE.Supp8.GB6.not_isForwardSol_of_tip (U := a.toDrive.realDriver) hU hU0
    u.2 htip hsol

/-! ### Measurable events -/

theorem mem_aliveSet_iff_exposed (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ}
    (hx : 0 < x) (v : ℝ≥0) :
    a.W ∈ InteractingSLE.LP.LP3.aliveSet 1 x hx v ↔ a.exposed x v := by
  have hd : InteractingSLE.LP.LP3.pathDrive 1 a.W = a.realDriver := funext fun s => one_mul _
  rw [InteractingSLE.LP.LP3.mem_aliveSet_iff hW hW0, hd]
  exact Iff.rfl

/-- Regular stages with infinite lifetime swallowing `1`, whose trace is `1 / (k + 1)` away from
`1` at the rational times where `1` is exposed. -/
def Bk (k : ℕ) : Set Stage :=
  N2_6.Good ∩ {a | decide (Continuous a.η) = true} ∩ {a | a.life = ⊤} ∩
    {a | a.W ∈ N2_6.swal 1 one_pos} ∩
    ⋂ q : ℚ, ({a | a.W ∈ InteractingSLE.LP.LP3.aliveSet 1 1 one_pos ((q : ℝ).toNNReal)}ᶜ ∪
      {a | 1 / ((k : ℝ) + 1) ≤ ‖a.η ((q : ℝ).toNNReal) - 1‖})

theorem measurableSet_Bk (k : ℕ) : MeasurableSet (Bk k) := by
  obtain ⟨mη, mηb, ml⟩ := N2_5.measurable_stage_obs
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp N2_6.measurable_stageObs
  have mW : Measurable fun a : Stage => a.W :=
    measurable_fst.comp (N2_6.measurable_driveObs.comp hD)
  refine ((((N2_6.measurableSet_good.inter (mηb (measurableSet_singleton true))).inter
    (ml (measurableSet_singleton ⊤))).inter (mW (N2_6.measurableSet_swal 1 one_pos))).inter
    (MeasurableSet.iInter fun q : ℚ => ?_))
  refine (mW (InteractingSLE.LP.LP3.measurableSet_aliveSet _ _ _ _)).compl.union ?_
  exact measurableSet_le measurable_const
    ((((measurable_pi_apply ((q : ℝ).toNNReal)).comp mη).sub_const 1).norm)

theorem Bk_subset (k : ℕ) : Bk k ⊆ evP (1 / ((k : ℝ) + 2)) := by
  rintro a ⟨⟨⟨⟨hG, hc⟩, hl⟩, hsw⟩, hq⟩
  have hc' : decide (Continuous a.η) = true := hc
  have hl' : a.life = ⊤ := hl
  have hWc : Continuous a.W := (of_decide_eq_true hG.1).1
  have hW0 : a.W 0 = 0 := hG.2
  have hηc : Continuous a.η := of_decide_eq_true hc'
  obtain ⟨n, hn⟩ := (N2_6.mem_swal_iff a.toDrive hWc hW0 one_pos).1 hsw
  obtain ⟨t, ht⟩ := N2_6.exists_swallows_of_not_exposed a.toDrive hWc
    (by show a.W 0 < 1; rw [hW0]; exact one_pos) hn
    (by show _ ≤ a.life; rw [hl']; exact le_top)
  refine ⟨t, by rw [hl']; exact ENNReal.coe_lt_top, ht, fun u hu => ?_⟩
  have hk : 1 / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine hk.trans_le ?_
  by_contra hlt
  push_neg at hlt
  have hfc : Continuous fun v : ℝ≥0 => ‖a.η v - 1‖ := (hηc.sub continuous_const).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hfc u _ (sub_pos.2 hlt)
  obtain ⟨q, hqt, hqd⟩ : ∃ q : ℚ, ((q : ℝ).toNNReal) < t ∧ dist ((q : ℝ).toNNReal) u < δ := by
    rcases (zero_le : (0 : ℝ≥0) ≤ u).eq_or_lt with h0 | h0
    · refine ⟨0, ?_, ?_⟩
      · simp only [Rat.cast_zero, Real.toNNReal_zero]
        exact pos_iff_ne_zero.2 ht.1
      · simp only [Rat.cast_zero, Real.toNNReal_zero]
        rw [← h0, dist_self]
        exact hδ
    · have hu0 : (0 : ℝ) < u := NNReal.coe_pos.2 h0
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self (u : ℝ) hδ) hu0)
      have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
      have hqδ : (u : ℝ) - δ < q := (le_max_left _ _).trans_lt hq1
      have hcq : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
      refine ⟨q, ?_, ?_⟩
      · refine (NNReal.coe_lt_coe.1 ?_).trans_le hu
        rw [hcq]
        exact hq2
      · rw [NNReal.dist_eq, hcq, abs_of_neg (by linarith)]
        linarith
  have hexp : a.toDrive.exposed 1 ((q : ℝ).toNNReal) := ht.2.2.2 _ hqt
  have hmem := (mem_aliveSet_iff_exposed a.toDrive hWc hW0 one_pos _).2 hexp
  rcases mem_iInter.1 hq q with h | h
  · exact h hmem
  · have h1 : 1 / ((k : ℝ) + 1) ≤ ‖a.η ((q : ℝ).toNNReal) - 1‖ := h
    have h2 := hball _ hqd
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.1 h2).2
    linarith

theorem exists_mem_Bk {a : Stage} (hG : a ∈ N2_6.Good) (hg : a.generated) (hl : a.life = ⊤)
    (h4 : ∃ t, a.toDrive.swallows 1 t)
    (h5 : ∀ t, a.toDrive.swallows 1 t → a.η t ≠ ((1 : ℝ) : ℂ)) : ∃ k : ℕ, a ∈ Bk k := by
  have hWc : Continuous a.W := (of_decide_eq_true hG.1).1
  have hW0 : a.W 0 = 0 := hG.2
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  obtain ⟨t, ht⟩ := h4
  have hfc : Continuous fun v : ℝ≥0 => ‖a.η v - 1‖ := (hηc.sub continuous_const).norm
  obtain ⟨u₀, hu₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ t)) hfc.continuousOn
  have hne : a.η u₀ ≠ 1 := by
    rcases hu₀.2.lt_or_eq with h | h
    · have := eta_ne_of_exposed hg hWc hW0 (by rw [hl]; exact ENNReal.coe_lt_top)
        (ht.2.2.2 u₀ h)
      simpa using this
    · rw [h]
      simpa using h5 t ht
  have hm : 0 < ‖a.η u₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hm
  refine ⟨k, ⟨⟨⟨hG, decide_eq_true hηc⟩, hl⟩, ?_⟩, mem_iInter.2 fun q => ?_⟩
  · exact (N2_6.mem_swal_iff a.toDrive hWc hW0 one_pos).2
      ⟨⌈t⌉₊, fun h => ht.2.2.1 (N2_6.exposed_mono a.toDrive h (Nat.le_ceil t))⟩
  · by_cases hq : a.W ∈ InteractingSLE.LP.LP3.aliveSet 1 1 one_pos ((q : ℝ).toNNReal)
    · have hexp := (mem_aliveSet_iff_exposed a.toDrive hWc hW0 one_pos _).1 hq
      have hqt : (q : ℝ).toNNReal ≤ t := by
        by_contra hlt
        push_neg at hlt
        exact ht.2.2.1 (N2_6.exposed_mono a.toDrive hexp hlt.le)
      have h1 : ‖a.η u₀ - 1‖ ≤ ‖a.η ((q : ℝ).toNNReal) - 1‖ := hmin ⟨(zero_le : (0 : ℝ≥0) ≤ _), hqt⟩
      exact Or.inr (hk.le.trans h1)
    · exact Or.inl hq

/-! ### The passive event is positive -/

/-- **(P)**, from a.s. swallowing of `1` (node 2.4) and no landing at `1` (node 2.5). -/
theorem passive_positive_of
    (h4 : ∀ᵐ a ∂stageLaw 6 wP, ∃ t, a.toDrive.swallows 1 t)
    (h5 : ∀ᵐ a ∂stageLaw 6 wP, ∀ t, a.toDrive.swallows 1 t → a.η t ≠ ((1 : ℝ) : ℂ)) :
    ∃ r : ℝ, r ∈ Ioo 0 1 ∧ Positive (stageLaw 6 wP) (evP r) := by
  have hS := N2_6.isStageLaw_stageLaw (q := 6) (w := wP) (by norm_num) ready_wP.1
  obtain ⟨e, X, hR, -, hmap⟩ := hS
  obtain ⟨F, B, hEv⟩ := hR.2.1
  haveI : IsProbabilityMeasure e.law := hEv.1
  have hm : AEMeasurable X e.law := hR.1.aemeasurable
  have g4 := ae_of_ae_map hm (p := fun a : Stage => ∃ t, a.toDrive.swallows 1 t)
    (by rw [hmap]; exact h4)
  have g5 := ae_of_ae_map hm
    (p := fun a : Stage => ∀ t, a.toDrive.swallows 1 t → a.η t ≠ ((1 : ℝ) : ℂ))
    (by rw [hmap]; exact h5)
  have gG := ae_of_ae_map hm (p := fun a : Stage => a ∈ N2_6.Good)
    (by rw [hmap]; exact N2_6.ae_good (N2_6.isStageLaw_stageLaw (by norm_num) ready_wP.1))
  have hae : ∀ᵐ ω ∂e.law, ∃ k, X ω ∈ Bk k := by
    filter_upwards [g4, g5, gG, life_eq_top_of_runs hR, hR.2.2] with ω h4' h5' hG hl hfg
    exact exists_mem_Bk hG hfg.2 hl h4' h5'
  have hpos : ∃ k, 0 < stageLaw 6 wP (Bk k) := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∀ k, e.law (X ⁻¹' Bk k) = 0 := fun k => by
      rw [← Measure.map_apply hR.1 (measurableSet_Bk k), hmap]
      exact nonpos_iff_eq_zero.1 (hcon k)
    have hU : e.law (⋃ k, X ⁻¹' Bk k) = 0 := measure_iUnion_null h0
    have hf : ∀ᵐ ω ∂e.law, (⊥ : Prop) := by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hU] with ω h1 h2
      exact h2 (mem_iUnion.2 h1)
    exact IsProbabilityMeasure.ne_zero e.law
      (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hf))
  obtain ⟨k, hk⟩ := hpos
  refine ⟨1 / ((k : ℝ) + 2), ⟨by positivity, ?_⟩, Bk k, measurableSet_Bk k, Bk_subset k, hk⟩
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

end IGBlueprint.Lib.N6_1C
