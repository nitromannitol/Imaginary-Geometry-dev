import IGBlueprint.Lib.N2_4Meet
import IGBlueprint.Lib.N2_7Run
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal

/-!
# Node 2.4, conjunct 2: the first contact swallows `x`, and the trace is real there

On a run of the one-mark word `(x, ρ)` with `ρ < q/2 - 2`, the force point meets the driver up to
the lifetime (`N2_4Meet.ae_meet`); let `τ` be the first contact.

* `swallows_of_contact`: `x` is exposed before `τ` (an earlier swallowing would close the gap
  earlier, `N2_7Life.contact_of_swallows_lt`) and not at `τ` (`N2_7Run.gap_pos_of_exposed`).
* `rightImg_at_contact`, `tip_at_contact`: before `τ` the force point is the image `rightImg` of
  `x`; by continuity this holds at `τ`, where it meets the driver, and Leo's terminal boundary
  data (`FlowStopIdentLL.terminal_boundary_data`, `real_tip_of_rightImg_eq`,
  `rightImg_eq_iff_of_zero_collision`) make the tip real, at least `x`, and below every point
  still exposed. This also covers a contact at the lifetime.
* `goodSet`: the same facts read at rational times through the measurable swallowing time
  `N2_7Life.sig`, so that they pass to the stage law.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_4Swallow

open IGBlueprint IGBlueprint.Lib.N2_4 IGBlueprint.Lib.N2_6 InteractingSLE.MartChar.RealFlow

/-! ### Reading values at rational times -/

/-- `f` vanishes at `t`, read at rational times. -/
def ZeroAt (f : ℝ≥0 → ℝ) (t : ℝ) : Prop :=
  ∀ n : ℕ, ∃ c : ℚ, 0 ≤ (c : ℝ) ∧ |(c : ℝ) - t| < 1 / ((n : ℝ) + 1) ∧
    |f (c : ℝ).toNNReal| < 1 / ((n : ℝ) + 1)

theorem zeroAt_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) : ZeroAt f t ↔ f t = 0 := by
  have hF : Continuous fun s : ℝ => f s.toNNReal := hf.comp continuous_real_toNNReal
  constructor
  · intro h
    choose c _ hct hcf using h
    have hlim : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq]
      exact (hct n).le
    have h1 : Tendsto (fun n => f (c n : ℝ).toNNReal) atTop (𝓝 (f (t : ℝ).toNNReal)) :=
      (hF.tendsto _).comp hlim
    have h2 : Tendsto (fun n => f (c n : ℝ).toNNReal) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq, sub_zero]
      exact (hcf n).le
    have h3 := tendsto_nhds_unique h1 h2
    rwa [Real.toNNReal_coe] at h3
  · intro h0 n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hF (t : ℝ) _ hn
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show (t : ℝ) < t + min δ (1 / ((n : ℝ) + 1)) from
      lt_add_of_pos_right _ (lt_min hδ hn))
    have hd : |(c : ℝ) - t| < min δ (1 / ((n : ℝ) + 1)) := by
      rw [abs_of_pos (by linarith)]
      linarith
    refine ⟨c, t.coe_nonneg.trans hc1.le, hd.trans_le (min_le_right _ _), ?_⟩
    have h : dist (f (c : ℝ).toNNReal) (f (t : ℝ).toNNReal) < 1 / ((n : ℝ) + 1) :=
      hball (c : ℝ) (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _))
    rw [Real.dist_eq, Real.toNNReal_coe, h0, sub_zero] at h
    exact h

theorem measurable_zeroAt {α : Type*} [MeasurableSpace α] {g : α → ℝ≥0 → ℝ}
    (hg : ∀ c, Measurable fun a => g a c) {τ : α → ℝ} (hτ : Measurable τ) :
    Measurable fun a => ZeroAt (g a) (τ a) := by
  unfold ZeroAt
  refine Measurable.forall fun n => Measurable.exists fun c => ?_
  refine measurable_const.and (Measurable.and ?_ ?_)
  · exact measurableSet_setOfPred.1
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_const.sub hτ)) measurable_const)
  · exact measurableSet_setOfPred.1
      (measurableSet_lt (continuous_abs.measurable.comp (hg _)) measurable_const)

/-- `g` is bounded below by a positive constant on every rational window before `s`. -/
def PosBefore (g : ℝ≥0 → ℝ) (s : ℝ≥0∞) : Prop :=
  ∀ r : ℚ, (((r : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < s → ∃ n : ℕ, ∀ c : ℚ, 0 ≤ (c : ℝ) →
    (c : ℝ) ≤ r → 1 / ((n : ℝ) + 1) ≤ g (c : ℝ).toNNReal

theorem measurable_posBefore {α : Type*} [MeasurableSpace α] {g : α → ℝ≥0 → ℝ}
    (hg : ∀ c, Measurable fun a => g a c) {s : α → ℝ≥0∞} (hs : Measurable s) :
    Measurable fun a => PosBefore (g a) (s a) := by
  unfold PosBefore
  refine Measurable.forall fun r => Measurable.imp ?_
    (Measurable.exists fun n => Measurable.forall fun c => measurable_const.imp
      (measurable_const.imp ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const hs)
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (hg _))

theorem pos_of_posBefore {g : ℝ≥0 → ℝ} (hg : Continuous g) {t : ℝ≥0} (h : PosBefore g t) :
    ∀ v : ℝ≥0, v < t → 0 < g v := by
  intro v hv
  have hG : Continuous fun s : ℝ => g s.toNNReal := hg.comp continuous_real_toNNReal
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hv)
  have hr0 : (0 : ℝ) ≤ r := v.coe_nonneg.trans hr1.le
  have hrt : (r : ℝ).toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr0).2 hr2
  obtain ⟨n, hn⟩ := h r (ENNReal.coe_lt_coe.2 hrt)
  have hseq : ∀ k : ℕ, ∃ c : ℚ, (v : ℝ) < c ∧ (c : ℝ) < min (r : ℝ) (v + 1 / ((k : ℝ) + 1)) :=
    fun k => exists_rat_btwn (lt_min hr1 (lt_add_of_pos_right _ (by positivity)))
  choose c hc1 hc2 using hseq
  have hlim : Tendsto (fun k => (c k : ℝ)) atTop (𝓝 (v : ℝ)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, abs_of_pos (by linarith [hc1 k])]
    linarith [hc2 k, min_le_right (r : ℝ) (v + 1 / ((k : ℝ) + 1))]
  have h1 : Tendsto (fun k => g (c k : ℝ).toNNReal) atTop (𝓝 (g (v : ℝ).toNNReal)) :=
    (hG.tendsto _).comp hlim
  have h2 : 1 / ((n : ℝ) + 1) ≤ g (v : ℝ).toNNReal :=
    ge_of_tendsto h1 (Eventually.of_forall fun k =>
      hn (c k) (v.coe_nonneg.trans (hc1 k).le) ((hc2 k).le.trans (min_le_left _ _)))
  rw [Real.toNNReal_coe] at h2
  exact lt_of_lt_of_le (by positivity) h2

theorem posBefore_of_pos {g : ℝ≥0 → ℝ} (hg : Continuous g) {t : ℝ≥0}
    (h : ∀ v : ℝ≥0, v < t → 0 < g v) : PosBefore g t := by
  intro r hr
  have hrt : (r : ℝ).toNNReal < t := ENNReal.coe_lt_coe.1 hr
  have hG : Continuous fun s : ℝ => g s.toNNReal := hg.comp continuous_real_toNNReal
  rcases lt_or_ge (r : ℝ) 0 with hneg | hr0
  · exact ⟨0, fun c hc hcr => absurd (hc.trans hcr) (not_le.2 hneg)⟩
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr0) hG.continuousOn
  have hpos : ∀ z ∈ Icc (0 : ℝ) r, 0 < g z.toNNReal := fun z hz =>
    h _ (lt_of_le_of_lt (Real.toNNReal_le_toNNReal hz.2) hrt)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos y hy)
  refine ⟨n, fun c hc hcr => ?_⟩
  have hm : g (y : ℝ).toNNReal ≤ g (c : ℝ).toNNReal := hmin (show (c : ℝ) ∈ Icc (0 : ℝ) r from ⟨hc, hcr⟩)
  linarith

/-! ### The first contact on a path -/

/-- **The first contact is the swallowing time of `x`**, with the force-point equation assumed
only before the contact. -/
theorem swallows_of_contact (a : Drive) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} (hx : 0 < x) (hV0 : V 0 = x) {τ : ℝ≥0}
    (hτl : (τ : ℝ≥0∞) ≤ a.life)
    (hle : ∀ s : ℝ≥0, s < τ → a.W s ≤ V s)
    (hV : ∀ s : ℝ≥0, s < τ → V s = x + ∫ r in (0 : ℝ)..s, 2 / gapF V a.W r)
    (hint : ∀ s : ℝ≥0, s < τ → IntervalIntegrable (fun r => 2 / gapF V a.W r) volume 0 s)
    (hc : V τ = a.W τ) (hne : ∀ s : ℝ≥0, s < τ → V s ≠ a.W s) : a.swallows x τ := by
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  unfold Drive.swallows
  refine ⟨fun h0 => ?_, hτl, fun he => ?_, fun v hv => ?_⟩
  · rw [h0, hV0, hW0] at hc
    exact hx.ne' hc
  · have h := N2_7Run.gap_pos_of_exposed a hW hW0 hVc hx hV0 hle hV hint he
    rw [hc] at h
    exact lt_irrefl _ h
  · by_contra hnv
    rcases swallows_or_exposed ({ a with life := (v : ℝ≥0∞) } : Drive) hW hx' ENNReal.coe_lt_top
      with ⟨s, hs⟩ | hs
    · have hsv : s ≤ v := ENNReal.coe_le_coe.1 hs.2.1
      have hsτ : s < τ := lt_of_le_of_lt hsv hv
      have hsw : a.swallows x s := by
        unfold Drive.swallows
        exact ⟨hs.1, (ENNReal.coe_le_coe.2 hsτ.le).trans hτl, hs.2.2.1, hs.2.2.2⟩
      have hcs := N2_7Life.contact_of_swallows_lt a hW hW0 hVc hx hV0
        (fun u hu => hle u (hu.trans hsτ)) (fun u hu => hV u (hu.trans hsτ))
        (fun u hu => hint u (hu.trans hsτ)) hsw
      exact hne s hsτ hcs.1
    · have h2 : (({ a with life := (v : ℝ≥0∞) } : Drive).life).toNNReal = v :=
        ENNReal.toNNReal_coe v
      rw [h2] at hs
      exact hnv hs

/-- **The image of `x` meets the driver at the contact** (also at a contact at the lifetime). -/
theorem rightImg_at_contact {W : ℝ≥0 → ℝ} (hW : Continuous W)
    {V : ℝ≥0 → ℝ} (hVc : Continuous V) {x : ℝ} {τ : ℝ≥0} (hτ0 : 0 < τ)
    (hpos : ∀ s : ℝ≥0, s < τ → W s < V s)
    (hV : ∀ s : ℝ≥0, s < τ → V s = x + ∫ r in (0 : ℝ)..s, 2 / gapF V W r)
    (hc : V τ = W τ) : rightImg (fun s : ℝ => W s.toNNReal) x τ = W τ := by
  have hD : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  have hP : ∀ s : ℝ, 0 ≤ s → s < τ → IsPosSol (fun s : ℝ => W s.toNNReal) x s (gapF V W) := by
    intro s _ hst
    refine ⟨(N2_7Life.continuous_gapF hVc hW).continuousOn, fun r hr => ?_⟩
    have hrt : r.toNNReal < τ := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1]
      exact hr.2.trans_lt hst
    refine ⟨?_, ?_⟩
    · show 0 < V r.toNNReal - W r.toNNReal
      exact sub_pos.2 (hpos _ hrt)
    · have h := hV _ hrt
      rw [Real.coe_toNNReal _ hr.1] at h
      show V r.toNNReal - W r.toNNReal = x - W r.toNNReal + ∫ u in (0 : ℝ)..r, 2 / gapF V W u
      rw [h]
      ring
  have hR : EqOn (rightImg (fun s : ℝ => W s.toNNReal) x) (fun s : ℝ => V s.toNNReal)
      (Ico 0 (τ : ℝ)) := by
    intro s hs
    have hA : Alive (fun s : ℝ => W s.toNNReal) x s := ⟨_, hP s hs.1 hs.2⟩
    show rightImg (fun s : ℝ => W s.toNNReal) x s = V s.toNNReal
    rw [rightImg_eq_gImg hD hs.1 hA, gImg,
      cflow_eq_of_isPosSol hD (hP s hs.1 hs.2) ⟨hs.1, le_rfl⟩]
    show W s.toNNReal + (V s.toNNReal - W s.toNNReal) = V s.toNNReal
    ring
  have hτ0' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ0
  have hcl := hR.of_subset_closure ((continuousOn_rightImg hD x).mono Icc_subset_Ici_self)
    (hVc.comp continuous_real_toNNReal).continuousOn Ico_subset_Icc_self
    (fun z hz => by rw [closure_Ico hτ0'.ne]; exact hz)
  have h : rightImg (fun s : ℝ => W s.toNNReal) x τ = V (τ : ℝ).toNNReal :=
    hcl ⟨τ.coe_nonneg, le_rfl⟩
  rw [h, Real.toNNReal_coe]
  exact hc

/-- **The tip at a contact** (also at a contact at the lifetime): it is real, at least `x`, and
below every point still exposed. -/
theorem tip_at_contact {W : ℝ≥0 → ℝ} {L : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hg : InteractingSLE.IsGeneratingTrace W L η) (hW : Continuous W) (hW0 : W 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) {τ : ℝ≥0} (hτ0 : 0 < τ) (hτL : (τ : ℝ≥0∞) ≤ L)
    (hcoll : rightImg (fun s : ℝ => W s.toNNReal) x τ = W τ) :
    (η τ).im = 0 ∧ x ≤ (η τ).re ∧
      (∀ y : ℝ, Alive (fun s : ℝ => W s.toNNReal) y τ → (η τ).re < y) ∧
      ∀ y : ℝ, ¬ Alive (fun s : ℝ => W s.toNNReal) y τ → y ≤ (η τ).re := by
  have hD : Continuous fun s : ℝ => W s.toNNReal := hW.comp continuous_real_toNNReal
  have hD0 : (fun s : ℝ => W s.toNNReal) 0 = 0 := by
    show W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  have hDτ : (fun s : ℝ => W s.toNNReal) (τ : ℝ) = W τ := by
    show W (τ : ℝ).toNNReal = W τ
    rw [Real.toNNReal_coe]
  have hcoll' : rightImg (fun s : ℝ => W s.toNNReal) x τ = (fun s : ℝ => W s.toNNReal) τ := by
    rw [hDτ]
    exact hcoll
  obtain ⟨hB, htip⟩ := InteractingSLE.Restart.FlowStopIdentLL.terminal_boundary_data hg hτ0 hτL
    hD hD0 (fun s _ => by show W (s : ℝ).toNNReal = W s; rw [Real.toNNReal_coe])
  obtain ⟨him, hre⟩ := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hD hD0
    τ.coe_nonneg hB htip hcoll'
  have hzero : rightImg (fun s : ℝ => W s.toNNReal) 0 τ = (fun s : ℝ => W s.toNNReal) τ :=
    le_antisymm ((rightImg_mono_index hD τ.coe_nonneg hx).trans hcoll'.le)
      (le_rightImg hD 0 τ.coe_nonneg)
  refine ⟨him, hre, fun y hy => ?_, fun y hny => ?_⟩
  swap
  · have hsub : imgSet (fun s : ℝ => W s.toNNReal) x τ ⊆ imgSet (fun s : ℝ => W s.toNNReal) y τ := by
      rintro g ⟨z, hxz, hz, rfl⟩
      exact ⟨z, lt_of_not_ge fun hzy => hny (hz.of_le hD hzy τ.coe_nonneg), hz, rfl⟩
    have h1 : rightImg (fun s : ℝ => W s.toNNReal) y τ ≤ rightImg (fun s : ℝ => W s.toNNReal) x τ :=
      csInf_le_csInf (imgSet_bddBelow hD y τ.coe_nonneg) (imgSet_nonempty hD x τ.coe_nonneg) hsub
    have h2 : rightImg (fun s : ℝ => W s.toNNReal) y τ = (fun s : ℝ => W s.toNNReal) τ :=
      le_antisymm (h1.trans hcoll'.le) (le_rightImg hD y τ.coe_nonneg)
    exact (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hD hD0
      τ.coe_nonneg hB htip hzero y).1 h2
  by_contra hle
  have h1 := (InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hD hD0
    τ.coe_nonneg hB htip hzero y).2 (not_lt.1 hle)
  rw [rightImg_eq_gImg hD τ.coe_nonneg hy] at h1
  have h2 := hy.lt_gImg hD ⟨τ.coe_nonneg, le_rfl⟩
  rw [h1] at h2
  exact lt_irrefl _ h2

/-! ### The measurable event -/

/-- Regular stages on which the swallowing time of `x` is a contact of the force point, with a
real trace there, all read at rational times. -/
def goodSet (x : ℝ) (hx : 0 < x) : Set Stage :=
  {a | a ∈ Good ∧ decide (Continuous a.η) = true ∧ N2_7Life.sig x hx a.W ≠ 0 ∧
    N2_7Life.sig x hx a.W ≠ ⊤ ∧ N2_7Life.sig x hx a.W ≤ a.life ∧
    ZeroAt (fun u => a.V .right 0 u - a.W u) (N2_7Life.sig x hx a.W).toReal ∧
    ZeroAt (fun u => (a.η u).im) (N2_7Life.sig x hx a.W).toReal ∧
    PosBefore (fun u => a.V .right 0 u - a.W u) (N2_7Life.sig x hx a.W)}

theorem measurableSet_goodSet (x : ℝ) (hx : 0 < x) : MeasurableSet (goodSet x hx) := by
  obtain ⟨mW, mV, -⟩ := measurable_drive_obs
  obtain ⟨mη, mc, ml⟩ := N2_5.measurable_stage_obs
  have ms : Measurable fun a : Stage => N2_7Life.sig x hx a.W :=
    (N2_7Life.measurable_sig x hx).comp mW
  have mg : ∀ d : ℝ≥0, Measurable (fun a : Stage => a.V .right 0 d - a.W d) := fun d =>
    ((measurable_pi_apply d).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply Side.right).comp mV))).sub ((measurable_pi_apply d).comp mW)
  have mi : ∀ d : ℝ≥0, Measurable (fun a : Stage => (a.η d).im) := fun d =>
    Complex.continuous_im.measurable.comp ((measurable_pi_apply d).comp mη)
  have mr : Measurable fun a : Stage => (N2_7Life.sig x hx a.W).toReal :=
    ENNReal.measurable_toReal.comp ms
  refine measurableSet_setOfPred.2 ?_
  refine measurableSet_good.mem.and ((mc.eq_const true).and ((ms.eq_const 0).not.and
    ((ms.eq_const ⊤).not.and ((measurableSet_setOfPred.1 (measurableSet_le ms ml)).and
    ((measurable_zeroAt mg mr).and ((measurable_zeroAt mi mr).and
    (measurable_posBefore mg ms)))))))

/-- On `goodSet` the conclusion of conjunct 2 holds at the swallowing time. -/
theorem facts_of_mem {x : ℝ} (hx : 0 < x) {a : Stage} (ha : a ∈ goodSet x hx) :
    a.toDrive.contact .right 0 (N2_7Life.sig x hx a.W).toNNReal ∧
      a.toDrive.swallows x (N2_7Life.sig x hx a.W).toNNReal ∧
      (a.η (N2_7Life.sig x hx a.W).toNNReal).im = 0 := by
  obtain ⟨hG, hη, h0, htop, hl, hZV, hZη, hP⟩ := ha
  have hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) := of_decide_eq_true hG.1
  have hηc : Continuous a.η := of_decide_eq_true hη
  set t : ℝ≥0 := (N2_7Life.sig x hx a.W).toNNReal with htdef
  have hst : N2_7Life.sig x hx a.W = t := (ENNReal.coe_toNNReal htop).symm
  have hgc : Continuous fun u => a.V .right 0 u - a.W u := (hc.2 _ _).sub hc.1
  rw [hst, ENNReal.coe_toReal] at hZV hZη
  rw [hst] at hP hl h0
  have hVt : a.V .right 0 t - a.W t = 0 := (zeroAt_iff hgc t).1 hZV
  have hpos := pos_of_posBefore hgc hP
  have hcon : a.toDrive.contact .right 0 t := by
    unfold Drive.contact
    exact ⟨hl, sub_eq_zero.1 hVt, fun v hv => (sub_pos.1 (hpos v hv)).ne'⟩
  refine ⟨hcon, ?_, (zeroAt_iff (Complex.continuous_im.comp hηc) t).1 hZη⟩
  exact (N2_7Life.swallows_iff_sig a.toDrive hc.1 hG.2 hx t).2
    ⟨ENNReal.coe_ne_zero.1 h0, hl, hst⟩

/-- On every run, almost surely the stage lies in `goodSet`, and the tip at the swallowing time
of `x` is at least `x` and below every point still exposed. -/
theorem ae_tip_of_runs {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, X ω ∈ goodSet x hx ∧ ∃ τ : ℝ≥0, N2_7Life.sig x hx (X ω).W = τ ∧
      (X ω).toDrive.contact .right 0 τ ∧ x ≤ ((X ω).η τ).re ∧
      (∀ y : ℝ, x < y → (X ω).toDrive.exposed y τ → ((X ω).η τ).re < y) ∧
      ∀ y : ℝ, x < y → ¬ (X ω).toDrive.exposed y τ → y ≤ ((X ω).η τ).re := by
  have hmeet := N2_4Meet.ae_meet hq hx hρ hR
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hE.2.2.2.2, hae, hmeet] with ω hp hfg hm
  obtain ⟨hw0, -, hvR0, -, -, -, -, -, hwle, -, -, hintR, -, -, hvReq, -⟩ := hp
  let i0 : Fin (w1 x ρ).right.length := ⟨0, by simp [w1]⟩
  have hWc : Continuous (X ω).W := hfg.1.1
  have hVc : Continuous ((X ω).V .right 0) := hfg.1.2.1 .right 0
  have hW0 : (X ω).W 0 = 0 := hw0
  have hV0 : (X ω).V .right 0 0 = x := hvR0 i0
  obtain ⟨τ, hτl, hτc, hτne⟩ := exists_contact hWc hVc hm
  have hlt : ∀ v : ℝ≥0, v < τ → (v : ℝ≥0∞) < (X ω).life := fun v hv =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hτl
  have hle : ∀ v : ℝ≥0, v < τ → (X ω).W v ≤ (X ω).V .right 0 v := fun v hv =>
    hwle v (hlt v hv) i0
  have hV : ∀ v : ℝ≥0, v < τ → (X ω).V .right 0 v =
      x + ∫ s in (0 : ℝ)..v, 2 / gapF ((X ω).V .right 0) (X ω).W s := fun v hv =>
    hvReq v (hlt v hv) i0
  have hint : ∀ v : ℝ≥0, v < τ →
      IntervalIntegrable (fun s => 2 / gapF ((X ω).V .right 0) (X ω).W s) volume 0 v := by
    intro v hv
    refine (intervalIntegrable_congr fun s _ => ?_).1 ((hintR v (hlt v hv) i0).const_mul (-2))
    show -2 * ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal)⁻¹ =
      2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)
    rw [show (X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal =
      -((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) by ring, div_neg, div_eq_mul_inv]
    ring
  have hsw := swallows_of_contact (X ω).toDrive hWc hW0 hVc hx hV0 hτl hle hV hint hτc hτne
  have hτ0 : 0 < τ := pos_iff_ne_zero.2 hsw.1
  have hpos : ∀ v : ℝ≥0, v < τ → (X ω).W v < (X ω).V .right 0 v := fun v hv =>
    lt_of_le_of_ne (hle v hv) (hτne v hv).symm
  have hcoll := rightImg_at_contact hWc hVc hτ0 hpos hV hτc
  obtain ⟨him, hre, hbelow, habove⟩ := tip_at_contact hfg.2.1 hWc hW0 hx.le hτ0 hτl hcoll
  have hηc := N2_5.continuous_eta_of_generated hfg.2
  have hgc : Continuous fun u => (X ω).V .right 0 u - (X ω).W u := hVc.sub hWc
  have hsig : N2_7Life.sig x hx (X ω).W = τ :=
    ((N2_7Life.swallows_iff_sig (X ω).toDrive hWc hW0 hx τ).1 hsw).2.2
  have hcon : (X ω).toDrive.contact .right 0 τ := by
    unfold Drive.contact
    exact ⟨hτl, hτc, hτne⟩
  refine ⟨?_, τ, hsig, hcon, hre, fun y hxy he => hbelow y ?_, fun y hxy hne => habove y
    fun hA => hne ((exposed_iff_alive (X ω).toDrive hWc (by rw [hW0]; exact hx.trans hxy) τ).2
      hA)⟩
  swap
  · exact (exposed_iff_alive (X ω).toDrive hWc (by rw [hW0]; exact hx.trans hxy) τ).1 he
  refine ⟨⟨decide_eq_true ⟨hfg.1.1, hfg.1.2.1⟩, hW0⟩, decide_eq_true hηc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsig]; exact ENNReal.coe_ne_zero.2 hsw.1
  · rw [hsig]; exact ENNReal.coe_ne_top
  · rw [hsig]; exact hτl
  · rw [hsig, ENNReal.coe_toReal]
    exact (zeroAt_iff hgc τ).2 (sub_eq_zero.2 hτc)
  · rw [hsig, ENNReal.coe_toReal]
    exact (zeroAt_iff (Complex.continuous_im.comp hηc) τ).2 him
  · rw [hsig]
    exact posBefore_of_pos hgc fun v hv => sub_pos.2 (hpos v hv)

/-- On every run, almost surely the stage lies in `goodSet`. -/
theorem ae_mem_of_runs {q ρ x : ℝ} (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q)
    {e : Experiment} {X : e.space → Stage} (hR : Runs q (w1 x ρ) e.law X) :
    ∀ᵐ ω ∂e.law, X ω ∈ goodSet x hx := by
  filter_upwards [ae_tip_of_runs hq hx hρ hR] with ω h
  exact h.1

/-- **Conjunct 2 of node 2.4**: for `ρ < q/2 - 2` the force point meets the driver, at the
swallowing time of `x`, where the trace is real. -/
theorem conj2 (q ρ x : ℝ) (hq : 0 < q) (hx : 0 < x) (hρ : ρ < avoid q) :
    ∀ᵐ a ∂stageLaw q (.one .right x ρ), ∃ t, a.toDrive.contact .right 0 t ∧
      a.toDrive.swallows x t ∧ (a.η t).im = 0 := by
  rw [one_right]
  have hμ : IsStageLaw q (w1 x ρ) (stageLaw q (w1 x ρ)) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq (ordered_one hx.le))
  obtain ⟨e, X, hR, -, hmap⟩ := hμ
  have hXm : Measurable X := hR.1
  rw [← hmap]
  have h1 : ∀ᵐ a ∂(e.law.map X), a ∈ goodSet x hx := by
    rw [ae_map_iff (p := fun a : Stage => a ∈ goodSet x hx) hXm.aemeasurable
      (measurableSet_goodSet x hx)]
    exact ae_mem_of_runs hq hx hρ hR
  filter_upwards [h1] with a ha
  exact ⟨_, facts_of_mem hx ha⟩

/-! ### The landing point is the trace at the contact -/

theorem contact_unique {a : Drive} {s : Side} {i : ℕ} {t t' : ℝ≥0} (h : a.contact s i t)
    (h' : a.contact s i t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h.2.1 (h'.2.2 t hlt)
  · exact heq
  · exact absurd h'.2.1 (h.2.2 t' hgt)

/-- The landing point (first contact time read through `sInf`) is the trace at any contact. -/
theorem landing_eq {a : Stage} {s : Side} {i : ℕ} {t : ℝ≥0} (h : a.toDrive.contact s i t) :
    (a.η (sInf {u | a.toDrive.contact s i u})).re = (a.η t).re := by
  have hset : {u | a.toDrive.contact s i u} = {t} := by
    ext u
    exact ⟨fun hu => Set.mem_singleton_iff.2 (contact_unique hu h),
      fun hu => by rw [Set.mem_singleton_iff.1 hu]; exact h⟩
  rw [hset, csInf_singleton]

end IGBlueprint.Lib.N2_4Swallow
