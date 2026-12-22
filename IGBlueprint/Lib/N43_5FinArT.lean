import IGBlueprint.Lib.N42_1FinTest
import IGBlueprint.Lib.N43_3FinMeaH

/-!
# Node 43.5: the first hit of a real interval as an own test

`hitT q`: the first time at which the stage is in `[q, ∞)`; it is read at rational times only, and set to `⊤` where this infimum
is not attained. So it is an own test (`ownT_hit`), and on a stage with a continuous path it is the first hit (`hitT_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

/-- The distance to the interval. -/
def gapR (q : ℝ) (z : ℂ) : ℝ := z.im ^ 2 + max (q - z.re) 0 ^ 2

theorem cont_gapR (q : ℝ) : Continuous (gapR q) := by unfold gapR; fun_prop

theorem gapR_nonneg (q : ℝ) (z : ℂ) : 0 ≤ gapR q z := by unfold gapR; positivity

theorem gapR_zero {q : ℝ} {z : ℂ} : gapR q z = 0 ↔ z ∈ Complex.ofReal '' Ici q := by
  unfold gapR
  constructor
  · intro h
    have h1 : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
    have h2 : max (q - z.re) 0 = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (max (q - z.re) 0)]
    refine ⟨z.re, ?_, Complex.ext rfl (by simp [h1])⟩
    have h3 := le_max_left (q - z.re) 0
    rw [h2] at h3
    show q ≤ z.re
    linarith
  · rintro ⟨x, hx, rfl⟩
    have hx' : q ≤ x := hx
    simp [hx']

/-- Up to the time `t` the stage comes near to the interval, at rational times. -/
def near (q : ℝ) (a : Stage) (t : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∃ s : ℚ≥0, ((s : ℝ≥0) : ℝ≥0∞) ≤ t ∧ ((s : ℝ≥0) : ℝ≥0∞) ≤ a.life ∧ gapR q (a.η (s : ℝ≥0)) < 1 / ((n : ℝ) + 1)

theorem near_mono {q : ℝ} {a : Stage} {t t' : ℝ≥0∞} (h : t ≤ t') (hn : near q a t) : near q a t' := fun n => by
  obtain ⟨s, h1, h2⟩ := hn n
  exact ⟨s, h1.trans h, h2⟩

/-- The infimum of the times. -/
def infT (q : ℝ) (a : Stage) : ℝ≥0∞ := sInf {t | near q a t}

/-- **The first hit** of `[q, ∞)`. -/
def hitT (q : ℝ) (a : Stage) : ℝ≥0∞ := if near q a (infT q a) then infT q a else ⊤

theorem hitT_le {q : ℝ} {a : Stage} {t : ℝ≥0} : hitT q a ≤ (t : ℝ≥0∞) ↔ ∃ t₀ ≤ (t : ℝ≥0∞), near q a t₀ ∧ ∀ t' < t₀, ¬ near q a t' := by
  constructor
  · intro h
    unfold hitT at h
    split_ifs at h with h1
    · exact ⟨_, h, h1, fun t' ht' hn => not_le.2 ht' (sInf_le hn)⟩
    · exact absurd h (by simp)
  · rintro ⟨t₀, h1, h2, h3⟩
    have e : infT q a = t₀ := le_antisymm (sInf_le h2) (le_sInf fun t' ht' => not_lt.1 fun h => h3 t' h ht')
    unfold hitT
    rw [e, ite_eq_left h2]
    exact h1

theorem near_congr {q : ℝ} {a b : Stage} {t : ℝ≥0} (h : Stage.readAt a t = b.readAt t) {t' : ℝ≥0∞} (ht : t' ≤ t) (hn : near q a t') :
    near q b t' := fun n => by
  obtain ⟨s, h1, h2, h3⟩ := hn n
  have hst : (s : ℝ≥0) ≤ t := ENNReal.coe_le_coe.1 (h1.trans ht)
  unfold Stage.readAt at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, -, e1, e2⟩ := h
  refine ⟨s, h1, ?_, ?_⟩
  · split_ifs at e2 with c1 c2 c2
    · rw [← e2]; exact h2
    · exact ((ENNReal.coe_le_coe.2 hst).trans (not_le.1 c2).le)
    · exact absurd (e2 ▸ c2) (by simp)
    · exact ((ENNReal.coe_le_coe.2 hst).trans (not_le.1 c2).le)
  · have := congrFun e1 (s : ℝ≥0)
    simp only [Function.comp_apply, min_eq_right hst] at this
    rw [← this]; exact h3

theorem measurableSet_near (q : ℝ) {f : Stage → ℝ≥0∞} (hf : Measurable f) : MeasurableSet {a | near q a (f a)} := by
  unfold near
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => ?_
  refine (measurableSet_le measurable_const hf).inter ((measurableSet_le measurable_const PathMeasurable.measurable_life).inter ?_)
  exact measurableSet_lt ((cont_gapR q).measurable.comp (PathMeasurable.measurable_eta_at _)) measurable_const

theorem measurable_infT (q : ℝ) : Measurable (infT q) := by
  refine measurable_of_Iio fun c => ?_
  have e : infT q ⁻¹' Iio c = ⋃ s : ℚ≥0, {a | ((s : ℝ≥0) : ℝ≥0∞) < c ∧ near q a ((s : ℝ≥0) : ℝ≥0∞)} := by
    ext a
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨t, ht, htc⟩ := sInf_lt_iff.1 h
      obtain ⟨p, hp0, hp1, hp2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 htc
      let s : ℚ≥0 := ⟨p, hp0⟩
      have e1 : (s : ℝ≥0) = Real.toNNReal p := by
        refine NNReal.coe_injective ?_
        rw [Real.coe_toNNReal _ (by exact_mod_cast hp0)]
        rfl
      refine ⟨s, ?_, ?_⟩
      · rw [e1]; exact hp2
      · rw [e1]; exact near_mono hp1.le ht
    · rintro ⟨s, h1, h2⟩
      exact (sInf_le h2).trans_lt h1
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  exact (MeasurableSet.const _).inter (measurableSet_near q measurable_const)

/-- **The first hit is an own test.** -/
theorem ownT_hit (q : ℝ) : OwnT (hitT q) := by
  refine ⟨Measurable.ite (measurableSet_near q (measurable_infT q)) (measurable_infT q) measurable_const, ?_⟩
  have key : ∀ a b (t : ℝ≥0), Stage.readAt a t = b.readAt t → hitT q a ≤ (t : ℝ≥0∞) → hitT q b ≤ (t : ℝ≥0∞) := by
    intro a b t h h1
    obtain ⟨t₀, h2, h3, h4⟩ := hitT_le.1 h1
    exact hitT_le.2 ⟨t₀, h2, near_congr h h2 h3, fun t' ht' hn => h4 t' ht' (near_congr h.symm (ht'.le.trans h2) hn)⟩
  exact fun a b t h => ⟨key a b t h, key b a t h.symm⟩

theorem ownT_min {T : Stage → ℝ≥0∞} (hT : OwnT T) (s : ℝ≥0∞) : OwnT fun a => min s (T a) :=
  ⟨measurable_const.min hT.meas, fun a b t h => by rw [min_le_iff, min_le_iff, hT.read a b t h]⟩

/-- **On a continuous stage** it is the first hit. -/
theorem hitT_eq {q : ℝ} {a : Stage} (hc : Continuous a.η) {t : ℝ≥0}
    (ht : IsLeast {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life ∧ a.η t ∈ Complex.ofReal '' Ici q} t) : hitT q a = t := by
  have hg : Continuous fun s : ℝ≥0 => gapR q (a.η s) := (cont_gapR q).comp hc
  -- near means a hit
  have h1 : ∀ s : ℝ≥0, near q a s → t ≤ s := by
    intro s hs
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn ⟨0, le_rfl, bot_le⟩ hg.continuousOn
    have hpos : 0 < gapR q (a.η m) := by
      refine lt_of_le_of_ne (gapR_nonneg _ _) fun h0 => ?_
      have h2 := ht.2 ⟨(ENNReal.coe_le_coe.2 (hm.2.trans hlt.le)).trans ht.1.1, gapR_zero.1 h0.symm⟩
      exact absurd (h2.trans hm.2) (not_le.2 hlt)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨p, h2, -, h3⟩ := hs n
    have h4 : gapR q (a.η m) ≤ gapR q (a.η (p : ℝ≥0)) := hmin (show (p : ℝ≥0) ∈ Icc 0 s from ⟨bot_le, ENNReal.coe_le_coe.1 h2⟩)
    linarith
  have h2 : near q a t := by
    intro n
    have h3 : gapR q (a.η t) < 1 / ((n : ℝ) + 1) := by rw [gapR_zero.2 ht.1.2]; positivity
    rcases (show (0 : ℝ≥0) ≤ t from bot_le).eq_or_lt with h0 | h0
    · exact ⟨0, by simp, by simp, by rw [← h0] at h3; simpa using h3⟩
    · have h4 := (hg.tendsto t).eventually (gt_mem_nhds h3)
      obtain ⟨l, hl, hls⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h0).1 (mem_nhdsWithin_of_mem_nhds h4)
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (show l < t from hl))
      have hp0 : (0 : ℚ) ≤ p := by exact_mod_cast (NNReal.coe_nonneg l).trans hp1.le
      let s : ℚ≥0 := ⟨p, hp0⟩
      have e1 : ((s : ℝ≥0) : ℝ) = p := rfl
      have h5 : (s : ℝ≥0) < t := NNReal.coe_lt_coe.1 (by rw [e1]; exact hp2)
      have h6 : l < (s : ℝ≥0) := NNReal.coe_lt_coe.1 (by rw [e1]; exact hp1)
      exact ⟨s, ENNReal.coe_le_coe.2 h5.le, (ENNReal.coe_le_coe.2 h5.le).trans ht.1.1, hls ⟨h6, h5.le⟩⟩
  have e : infT q a = t := by
    refine le_antisymm (sInf_le h2) (le_sInf fun s hs => ?_)
    induction s using ENNReal.recTopCoe with
    | top => exact le_top
    | coe s => exact ENNReal.coe_le_coe.2 (h1 s hs)
  unfold hitT
  rw [e, ite_eq_left h2]

end IGBlueprint.Lib.N43_5Fin
