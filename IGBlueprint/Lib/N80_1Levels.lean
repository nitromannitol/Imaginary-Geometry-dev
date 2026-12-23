import Mathlib

/-! # 80.1: from null sets of capacities to null sets of levels

`τ s ω` is the capacity at which the level (modulus left) `s` is met. It is only known one level at a time: it falls
with the level, and along the rational levels the level is Lipschitz in the capacity. A measurable set of pairs
`(t, ω)` which has no length in `t` for almost every `ω` is then missed, at almost every level, for almost every `ω`.
The capacity read from the rational levels above `s` is jointly measurable, and it is `τ s ω` wherever the mean of
`arctan (τ s)` is continuous, hence at almost every level. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N80Levels

/-- The capacity at level `s`, read from the rational levels above `s`. -/
noncomputable def above {Ω : Type*} (hi : ℝ) (τ : ℚ → Ω → ℝ) (s : ℝ) (ω : Ω) : EReal :=
  ⨆ q : ℚ, ⨆ _ : s < q ∧ (q : ℝ) < hi, (τ q ω : EReal)

theorem measurable_above {Ω : Type*} [MeasurableSpace Ω] (hi : ℝ) {τ : ℚ → Ω → ℝ} (hτ : ∀ q, Measurable (τ q)) :
    Measurable (fun z : ℝ × Ω => above hi τ z.1 z.2) := by
  refine Measurable.iSup fun q => ?_
  classical
  simp only [iSup_eq_if]
  refine Measurable.ite ?_ (measurable_coe_real_ereal.comp ((hτ q).comp measurable_snd)) measurable_const
  change MeasurableSet {z : ℝ × Ω | z.1 < q ∧ (q : ℝ) < hi}
  exact (measurableSet_lt measurable_fst measurable_const).inter (MeasurableSet.const _)

/-- what one outcome gives: the rational levels in the range are ordered and Lipschitz -/
structure Ordered {Ω : Type*} (lo hi : ℝ) (τ : ℚ → Ω → ℝ) (ω : Ω) : Prop where
  anti : ∀ q q' : ℚ, (q : ℝ) ∈ Ioo lo hi → (q' : ℝ) ∈ Ioo lo hi → q' < q → τ q ω < τ q' ω
  lip : ∀ q1 q2 : ℚ, (q1 : ℝ) ∈ Ioo lo hi → (q2 : ℝ) ∈ Ioo lo hi → ∃ L : ℝ, 0 < L ∧
    ∀ q q' : ℚ, q ∈ Icc q1 q2 → q' ∈ Icc q1 q2 → q' < q → (q : ℝ) - q' ≤ L * (τ q' ω - τ q ω)

theorem above_finite {Ω : Type*} {lo hi s : ℝ} {τ : ℚ → Ω → ℝ} {ω : Ω} (h : Ordered lo hi τ ω)
    (hs : s ∈ Ioo lo hi) :
    above hi τ s ω = ((above hi τ s ω).toReal : EReal) ∧
      ∀ q : ℚ, s < q → (q : ℝ) < hi → τ q ω ≤ (above hi τ s ω).toReal := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hs.1
  obtain ⟨q0, h01, h02⟩ := exists_rat_btwn hs.2
  have hup : above hi τ s ω ≤ (τ r ω : EReal) := by
    refine iSup_le fun q => iSup_le fun hq => EReal.coe_le_coe_iff.2 ?_
    have hrq : (r : ℝ) < q := hr2.trans hq.1
    exact (h.anti q r ⟨hs.1.trans hq.1, hq.2⟩ ⟨hr1, hr2.trans hs.2⟩ (by exact_mod_cast hrq)).le
  have hlow : ∀ q : ℚ, s < q → (q : ℝ) < hi → (τ q ω : EReal) ≤ above hi τ s ω := fun q h1 h2 =>
    le_iSup_of_le q (le_iSup_of_le ⟨h1, h2⟩ le_rfl)
  have htop : above hi τ s ω ≠ ⊤ := (hup.trans_lt (EReal.coe_lt_top _)).ne
  have hbot : above hi τ s ω ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (hlow q0 h01 h02)).ne'
  have e := (EReal.coe_toReal htop hbot).symm
  refine ⟨e, fun q h1 h2 => ?_⟩
  have := hlow q h1 h2
  rw [e] at this
  exact EReal.coe_le_coe_iff.1 this

/-- The level is Lipschitz in the capacity read from above. -/
theorem above_lip {Ω : Type*} {lo hi s s' L : ℝ} {τ : ℚ → Ω → ℝ} {ω : Ω} (h : Ordered lo hi τ ω) {q1 q2 : ℚ}
    (h1 : (q1 : ℝ) ∈ Ioo lo hi) (h2 : (q2 : ℝ) ∈ Ioo lo hi) (hL : 0 < L)
    (hlip : ∀ q q' : ℚ, q ∈ Icc q1 q2 → q' ∈ Icc q1 q2 → q' < q → (q : ℝ) - q' ≤ L * (τ q' ω - τ q ω))
    (hs : s ∈ Ioo (q1 : ℝ) q2) (hs' : s' ∈ Ioo (q1 : ℝ) q2) (hlt : s' < s) :
    s - s' ≤ L * ((above hi τ s' ω).toReal - (above hi τ s ω).toReal) := by
  have hsm : s ∈ Ioo lo hi := ⟨h1.1.trans hs.1, hs.2.trans h2.2⟩
  have hsm' : s' ∈ Ioo lo hi := ⟨h1.1.trans hs'.1, hs'.2.trans h2.2⟩
  obtain ⟨e, -⟩ := above_finite h hsm
  obtain ⟨-, hlow'⟩ := above_finite h hsm'
  set σ := (above hi τ s ω).toReal with hσ
  set σ' := (above hi τ s' ω).toReal with hσ'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s' < min (s' + ε) s from lt_min (by linarith) hlt)
  have hrs : (r : ℝ) < s := hr2.trans_le (min_le_right _ _)
  have hrε : (r : ℝ) < s' + ε := hr2.trans_le (min_le_left _ _)
  have hrm : (r : ℝ) ∈ Ioo lo hi := ⟨hsm'.1.trans hr1, hrs.trans hsm.2⟩
  have hrI : r ∈ Icc q1 q2 :=
    ⟨by exact_mod_cast (hs'.1.trans hr1).le, by exact_mod_cast (hrs.trans hs.2).le⟩
  have hrσ : τ r ω ≤ σ' := hlow' r hr1 (hrs.trans hsm.2)
  have hbound : σ ≤ τ r ω - (s - r) / L := by
    have key : ∀ q : ℚ, s < q → (q : ℝ) ≤ q2 → τ q ω ≤ τ r ω - (s - r) / L := by
      intro q hq hq2
      have hq1 : (q1 : ℝ) ≤ q := (hs.1.trans hq).le
      have hrq : (r : ℝ) < q := hrs.trans hq
      have h3 := hlip q r ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩ hrI (by exact_mod_cast hrq)
      have h4 : (s - r) / L ≤ τ r ω - τ q ω := by
        rw [div_le_iff₀' hL]
        linarith
      linarith
    have hE : above hi τ s ω ≤ ((τ r ω - (s - r) / L : ℝ) : EReal) := by
      refine iSup_le fun q => iSup_le fun hq => EReal.coe_le_coe_iff.2 ?_
      by_cases hqq : (q : ℝ) ≤ q2
      · exact key q hq.1 hqq
      · have h5 : q2 < q := by exact_mod_cast not_le.1 hqq
        exact (h.anti q q2 ⟨hsm.1.trans hq.1, hq.2⟩ h2 h5).le.trans (key q2 hs.2 le_rfl)
    rw [e] at hE
    exact EReal.coe_le_coe_iff.1 hE
  have h6 : (s - r) / L ≤ σ' - σ := by linarith
  rw [div_le_iff₀' hL] at h6
  linarith

/-- **Null sets of capacities are null sets of levels.** -/
theorem ae_level_notMem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {lo hi : ℝ}
    (τ : ℝ → Ω → ℝ) (hτm : ∀ s ∈ Ioo lo hi, AEMeasurable (τ s) P) (N : Set (ℝ × Ω)) (hN : MeasurableSet N)
    (hord : ∀ s ∈ Ioo lo hi, ∀ s' ∈ Ioo lo hi, s' < s → ∀ᵐ ω ∂P, τ s ω < τ s' ω)
    (hlip : ∀ᵐ ω ∂P, ∀ q1 q2 : ℚ, (q1 : ℝ) ∈ Ioo lo hi → (q2 : ℝ) ∈ Ioo lo hi → ∃ L : ℝ, 0 < L ∧
      ∀ q q' : ℚ, q ∈ Icc q1 q2 → q' ∈ Icc q1 q2 → q' < q → (q : ℝ) - q' ≤ L * (τ q' ω - τ q ω))
    (hnull : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume : Measure ℝ), (t, ω) ∉ N) :
    ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), ∀ᵐ ω ∂P, (τ s ω, ω) ∉ N := by
  -- measurable versions at the rational levels
  have hτr : ∀ q : ℚ, ∃ g : Ω → ℝ, Measurable g ∧ ((q : ℝ) ∈ Ioo lo hi → ∀ᵐ ω ∂P, τ q ω = g ω) := by
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo lo hi
    · exact ⟨(hτm q hq).mk _, (hτm q hq).measurable_mk, fun _ => (hτm q hq).ae_eq_mk⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hq⟩
  choose τ' hτ'm hτ'e using hτr
  have hτe : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ Ioo lo hi → τ q ω = τ' q ω := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ Ioo lo hi
    · exact (hτ'e q hq).mono fun ω h _ => h
    · exact Eventually.of_forall fun ω h => absurd h hq
  have hanti : ∀ᵐ ω ∂P, ∀ q q' : ℚ, (q : ℝ) ∈ Ioo lo hi → (q' : ℝ) ∈ Ioo lo hi → q' < q →
      τ q ω < τ q' ω := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases h : (q : ℝ) ∈ Ioo lo hi ∧ (q' : ℝ) ∈ Ioo lo hi ∧ q' < q
    · exact (hord q h.1 q' h.2.1 (by exact_mod_cast h.2.2)).mono fun ω hh _ _ _ => hh
    · exact Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have hO : ∀ᵐ ω ∂P, Ordered lo hi τ' ω := by
    filter_upwards [hτe, hanti, hlip] with ω he ha hl
    refine ⟨fun q q' hq hq' h => ?_, fun q1 q2 h1 h2 => ?_⟩
    · rw [← he q hq, ← he q' hq']
      exact ha q q' hq hq' h
    · obtain ⟨L, hL, h⟩ := hl q1 q2 h1 h2
      refine ⟨L, hL, fun q q' hq hq' hlt => ?_⟩
      have hm : ∀ r : ℚ, r ∈ Icc q1 q2 → (r : ℝ) ∈ Ioo lo hi := fun r hr =>
        ⟨h1.1.trans_le (by exact_mod_cast hr.1), lt_of_le_of_lt (by exact_mod_cast hr.2) h2.2⟩
      rw [← he q (hm q hq), ← he q' (hm q' hq')]
      exact h q q' hq hq' hlt
  set σ : ℝ → Ω → ℝ := fun s ω => (above hi τ' s ω).toReal with hσ
  have hσm : Measurable (fun z : ℝ × Ω => σ z.1 z.2) := (measurable_above hi hτ'm).ereal_toReal
  -- the capacity read from above is the capacity, at almost every level
  set f : ℝ → ℝ := fun s => ∫ ω, Real.arctan (τ s ω) ∂P with hf
  have hint : ∀ g : Ω → ℝ, AEMeasurable g P → Integrable (fun ω => Real.arctan (g ω)) P := by
    intro g hg
    refine Integrable.of_bound (Real.measurable_arctan.comp_aemeasurable hg).aestronglyMeasurable (π / 2)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hfanti : AntitoneOn f (Ioo lo hi) := by
    intro s' hs' s hs hle
    rcases hle.lt_or_eq with h | h
    · exact integral_mono_ae (hint _ (hτm s hs)) (hint _ (hτm s' hs'))
        ((hord s hs s' hs' h).mono fun ω hh => Real.arctan_strictMono.monotone hh.le)
    · rw [h]
  have heq : ∀ s ∈ Ioo lo hi, ContinuousWithinAt f (Ioo lo hi) s → ∀ᵐ ω ∂P, σ s ω = τ s ω := by
    intro s hs hcont
    have hq : ∀ n : ℕ, ∃ q : ℚ, s < q ∧ (q : ℝ) < min hi (s + 1 / (n + 1)) := fun n =>
      exists_rat_btwn (lt_min hs.2 (lt_add_of_pos_right s (by positivity)))
    choose q hq1 hq2 using hq
    have hqm : ∀ n, (q n : ℝ) ∈ Ioo lo hi := fun n => ⟨hs.1.trans (hq1 n), (hq2 n).trans_le (min_le_left _ _)⟩
    have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 s) := by
      have h : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => (hq1 n).le)
        fun n => ((hq2 n).trans_le (min_le_right _ _)).le
    have hle : ∀ᵐ ω ∂P, σ s ω ≤ τ s ω := by
      have h : ∀ᵐ ω ∂P, ∀ r : ℚ, s < r → (r : ℝ) < hi → τ' r ω < τ s ω := by
        refine ae_all_iff.2 fun r => ?_
        by_cases hr : s < r ∧ (r : ℝ) < hi
        · have hrm : (r : ℝ) ∈ Ioo lo hi := ⟨hs.1.trans hr.1, hr.2⟩
          filter_upwards [hord r hrm s hs hr.1, hτ'e r hrm] with ω h1 h2 _ _
          rwa [← h2]
        · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hr
      filter_upwards [h, hO] with ω hω ho
      have hE : above hi τ' s ω ≤ (τ s ω : EReal) :=
        iSup_le fun r => iSup_le fun hr => EReal.coe_le_coe_iff.2 (hω r hr.1 hr.2).le
      rw [(above_finite ho hs).1] at hE
      exact EReal.coe_le_coe_iff.1 hE
    have hlimσ : ∀ᵐ ω ∂P, Tendsto (fun n => Real.arctan (τ (q n) ω)) atTop (𝓝 (Real.arctan (σ s ω))) := by
      have he : ∀ᵐ ω ∂P, ∀ n, τ (q n) ω = τ' (q n) ω := by
        filter_upwards [hτe] with ω h n using h _ (hqm n)
      filter_upwards [he, hO] with ω h1 ho
      refine (Real.continuous_arctan.tendsto _).comp ?_
      have hlow := (above_finite ho hs).2
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      have hex : ∃ r : ℚ, (s < r ∧ (r : ℝ) < hi) ∧ σ s ω - ε < τ' r ω := by
        by_contra hc
        have hE : above hi τ' s ω ≤ ((σ s ω - ε : ℝ) : EReal) :=
          iSup_le fun r => iSup_le fun hr => EReal.coe_le_coe_iff.2 (not_lt.1 fun h => hc ⟨r, hr, h⟩)
        rw [(above_finite ho hs).1] at hE
        have := EReal.coe_le_coe_iff.1 hE
        change σ s ω ≤ σ s ω - ε at this
        linarith
      obtain ⟨r, hr, hrε⟩ := hex
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hqt.eventually_lt_const hr.1)
      refine ⟨n0, fun n hn => ?_⟩
      have hqr : q n < r := by exact_mod_cast hn0 n hn
      have h2 := ho.anti r (q n) ⟨hs.1.trans hr.1, hr.2⟩ (hqm n) hqr
      have h3 : τ' (q n) ω ≤ σ s ω := hlow (q n) (hq1 n) (hqm n).2
      rw [h1 n, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hσs : AEMeasurable (σ s) P := (hσm.comp measurable_prodMk_left).aemeasurable
    have h1 : Tendsto (fun n => f (q n)) atTop (𝓝 (∫ ω, Real.arctan (σ s ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => π / 2)
        (fun n => (hint _ (hτm _ (hqm n))).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun ω => ?_) hlimσ
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have h2 : Tendsto (fun n => f (q n)) atTop (𝓝 (f s)) :=
      hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hqt, Eventually.of_forall hqm⟩)
    have h3 : ∫ ω, Real.arctan (σ s ω) ∂P = ∫ ω, Real.arctan (τ s ω) ∂P := tendsto_nhds_unique h1 h2
    have h4 := (integral_eq_iff_of_ae_le (hint _ hσs) (hint _ (hτm s hs))
      (hle.mono fun ω h => Real.arctan_strictMono.monotone h)).1 h3
    exact h4.mono fun ω h => Real.arctan_injective h
  -- for one outcome the bad levels have no length
  set E : Set (ℝ × Ω) := {z | (σ z.1 z.2, z.2) ∉ N} with hE
  have hEm : MeasurableSet E := ((hσm.prodMk measurable_snd) hN).compl
  have hgood : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), (s, ω) ∈ E := by
    filter_upwards [hO, hnull] with ω ho hn
    set Z : ℚ × ℚ → Set ℝ := fun w =>
      {s | ((w.1 : ℝ) ∈ Ioo lo hi ∧ (w.2 : ℝ) ∈ Ioo lo hi) ∧ s ∈ Ioo (w.1 : ℝ) w.2 ∧ (σ s ω, ω) ∈ N} with hZ
    have hZ0 : ∀ w, volume (Z w) = 0 := by
      intro w
      by_cases hw : (w.1 : ℝ) ∈ Ioo lo hi ∧ (w.2 : ℝ) ∈ Ioo lo hi
      swap
      · exact measure_mono_null (t := ∅) (fun s hs => absurd hs.1 hw) measure_empty
      obtain ⟨L, hL, hl⟩ := ho.lip w.1 w.2 hw.1 hw.2
      set φ : ℝ → ℝ := fun s => σ s ω with hφ
      have hdist : ∀ s ∈ Ioo (w.1 : ℝ) w.2, ∀ s' ∈ Ioo (w.1 : ℝ) w.2, s' < s → s - s' ≤ L * (φ s' - φ s) :=
        fun s hs s' hs' h => above_lip ho hw.1 hw.2 hL hl hs hs' h
      have hinj : InjOn φ (Ioo (w.1 : ℝ) w.2) := by
        intro s hs s' hs' h
        rcases lt_trichotomy s' s with hlt | hlt | hlt
        · have := hdist s hs s' hs' hlt
          rw [h, sub_self, mul_zero] at this
          linarith
        · exact hlt.symm
        · have := hdist s' hs' s hs hlt
          rw [h, sub_self, mul_zero] at this
          linarith
      set ψ := Function.invFunOn φ (Ioo (w.1 : ℝ) w.2) with hψ
      have hψ' : ∀ s ∈ Ioo (w.1 : ℝ) w.2, ψ (φ s) = s := fun s hs => hinj.leftInvOn_invFunOn hs
      have hlipψ : LipschitzOnWith L.toNNReal ψ (φ '' Ioo (w.1 : ℝ) w.2) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨s', hs', rfl⟩ := hy
        rw [hψ' s hs, hψ' s' hs', Real.coe_toNNReal L hL.le, Real.dist_eq, Real.dist_eq]
        rcases lt_trichotomy s' s with hlt | hlt | hlt
        · have h1 := hdist s hs s' hs' hlt
          rw [abs_of_pos (sub_pos.2 hlt), abs_sub_comm]
          exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL.le)
        · subst hlt
          simp
        · have h1 := hdist s' hs' s hs hlt
          rw [abs_sub_comm s, abs_of_pos (sub_pos.2 hlt)]
          exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL.le)
      set B : Set ℝ := φ '' Ioo (w.1 : ℝ) w.2 ∩ {t | (t, ω) ∈ N} with hB
      have hB0 : volume B = 0 := by
        rw [ae_iff] at hn
        exact measure_mono_null (show B ⊆ _ from fun t ht => not_not_intro ht.2) hn
      have himg : volume (ψ '' B) = 0 := by
        have := (hlipψ.mono (s := B) inter_subset_left).hausdorffMeasure_image_le (d := 1) zero_le_one
        rw [hausdorffMeasure_real, hB0, mul_zero] at this
        exact le_antisymm this bot_le
      refine measure_mono_null (fun s hs => ?_) himg
      exact ⟨φ s, ⟨⟨s, hs.2.1, rfl⟩, hs.2.2⟩, hψ' s hs.2.1⟩
    have hU : volume (⋃ w, Z w) = 0 := measure_iUnion_null hZ0
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hU] with s hsn hs
    obtain ⟨q1, h11, h12⟩ := exists_rat_btwn hs.1
    obtain ⟨q2, h21, h22⟩ := exists_rat_btwn hs.2
    intro hc
    exact hsn (mem_iUnion.2 ⟨(q1, q2), ⟨⟨h11, h12.trans hs.2⟩, ⟨hs.1.trans h21, h22⟩⟩, ⟨h12, h21⟩, hc⟩)
  have hswap : ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), ∀ᵐ ω ∂P, (s, ω) ∈ E :=
    (Measure.ae_ae_comm (p := fun s ω => (s, ω) ∈ E) hEm).2 hgood
  have hc : ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), ContinuousWithinAt f (Ioo lo hi) s := by
    have h := (hfanti.countable_not_continuousWithinAt).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hsn hs
    exact not_not.1 fun hn => hsn ⟨hs, hn⟩
  filter_upwards [hswap, hc, ae_restrict_mem measurableSet_Ioo] with s h1 h2 hs
  filter_upwards [h1, heq s hs h2] with ω h3 h4
  rw [← h4]
  exact h3

end IGBlueprint.Lib.N80Levels

#print axioms IGBlueprint.Lib.N80Levels.ae_level_notMem
