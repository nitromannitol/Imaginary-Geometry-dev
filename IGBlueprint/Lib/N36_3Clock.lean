import IGBlueprint.Lib.N36_3Agree

/-! Clocks on shorter and shorter intervals have a clock on the closed interval in the limit,
when the curve which is read is not constant on any interval. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N36_3
open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

private theorem exists_rat_toNNReal {a b : ℝ≥0} (h : a < b) :
    ∃ r : ℚ, a < (r : ℝ).toNNReal ∧ (r : ℝ).toNNReal < b := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  exact ⟨r, Real.lt_toNNReal_iff_coe_lt.2 h1,
    (Real.toNNReal_lt_iff_lt_coe (a.coe_nonneg.trans h1.le)).2 h2⟩

theorem exists_clock_limit {p q : ℝ≥0 → Sph} (hp : Continuous p) (hq : Continuous q)
    (hqn : ∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, q u ≠ q s) {T C : ℝ≥0} (hT : 0 < T)
    (h : ∀ t < T, ∃ σ : ℝ≥0 → ℝ≥0, ContinuousOn σ (Icc 0 t) ∧ MonotoneOn σ (Icc 0 t) ∧
      σ 0 = 0 ∧ σ t ≤ C ∧ ∀ s ≤ t, p s = q (σ s)) :
    ∃ ρ : ℝ≥0 → ℝ≥0, ContinuousOn ρ (Icc 0 T) ∧ MonotoneOn ρ (Icc 0 T) ∧ ρ 0 = 0 ∧
      ρ T ≤ C ∧ ∀ s ≤ T, p s = q (ρ s) := by
  classical
  set t : ℕ → ℝ≥0 := fun k => T * (1 - (1 / 2) ^ (k + 1)) with ht
  have htT : ∀ k, t k < T := fun k => by
    have h1 : (1 : ℝ≥0) - (1 / 2) ^ (k + 1) < 1 :=
      tsub_lt_self one_pos (pow_pos (by norm_num) _)
    calc t k < T * 1 := by rw [ht]; exact mul_lt_mul_of_pos_left h1 hT
      _ = T := mul_one T
  have htl : Tendsto t atTop (𝓝 T) := by
    have h1 : Tendsto (fun n : ℕ => ((1 : ℝ≥0) / 2) ^ (n + 1)) atTop (𝓝 0) :=
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [div_lt_one two_pos]; exact one_lt_two)).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub h1
    rw [tsub_zero] at h2
    have h3 := (tendsto_const_nhds (x := T)).mul h2
    rwa [mul_one] at h3
  choose σ hc hm h0 hC he using fun k => h (t k) (htT k)
  set f : ℕ → ℚ → ℝ≥0 := fun k r => min (σ k (r : ℝ).toNNReal) C with hf
  have hK : IsCompact (univ.pi fun _ : ℚ => Icc (0 : ℝ≥0) C) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨L, -, φ, hφ, hL⟩ := hK.tendsto_subseq (x := f) fun k r _ =>
    ⟨zero_le, min_le_right _ _⟩
  rw [tendsto_pi_nhds] at hL
  have hev : ∀ r < T, ∀ᶠ k in atTop, r ≤ t (φ k) := fun r hr =>
    ((htl.comp hφ.tendsto_atTop).eventually (Ioi_mem_nhds hr)).mono fun k hk => hk.le
  have hmC : ∀ k, ∀ r ≤ t (φ k), σ (φ k) r ≤ C := fun k r hr =>
    (hm (φ k) ⟨zero_le, hr⟩ ⟨zero_le, le_rfl⟩ hr).trans (hC (φ k))
  have hlim : ∀ r : ℚ, (r : ℝ).toNNReal < T →
      Tendsto (fun k => σ (φ k) (r : ℝ).toNNReal) atTop (𝓝 (L r)) := fun r hr =>
    (hL r).congr' ((hev _ hr).mono fun k hk => min_eq_left (hmC k _ hk))
  have hpL : ∀ r : ℚ, (r : ℝ).toNNReal < T → p (r : ℝ).toNNReal = q (L r) := fun r hr =>
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((hev _ hr).mono fun k hk =>
      he (φ k) _ hk)) ((hq.tendsto _).comp (hlim r hr))
  have hLm : ∀ r r' : ℚ, (r : ℝ).toNNReal ≤ (r' : ℝ).toNNReal → (r' : ℝ).toNNReal < T →
      L r ≤ L r' := fun r r' hrr hr' => by
    refine le_of_tendsto_of_tendsto (hlim r (hrr.trans_lt hr')) (hlim r' hr') ?_
    exact (hev _ hr').mono fun k hk => hm (φ k) ⟨zero_le, hrr.trans hk⟩ ⟨zero_le, hk⟩ hrr
  have hLC : ∀ r, L r ≤ C := fun r => le_of_tendsto' (hL r) fun k => min_le_right _ _
  set A : ℝ≥0 → Set ℝ≥0 := fun s => L '' {r : ℚ | (r : ℝ).toNNReal < s} with hA
  set ρ : ℝ≥0 → ℝ≥0 := fun s => sSup (A s) with hρ
  have hbdd : ∀ s, BddAbove (A s) := fun s => ⟨C, by rintro _ ⟨r, -, rfl⟩; exact hLC r⟩
  have hρm : Monotone ρ := fun a b hab => by
    refine csSup_le' ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_csSup (hbdd b) ⟨r, lt_of_lt_of_le hr hab, rfl⟩
  have hρ0 : ρ 0 = 0 := by
    have : A 0 = ∅ := by
      rw [hA]; simp
    simp only [hρ, this, csSup_empty, bot_eq_zero]
  have hρC : ∀ s, ρ s ≤ C := fun s => csSup_le' (by rintro _ ⟨r, -, rfl⟩; exact hLC r)
  have hLρ : ∀ (r : ℚ) (s : ℝ≥0), (r : ℝ).toNNReal < s → L r ≤ ρ s := fun r s hr =>
    le_csSup (hbdd s) ⟨r, hr, rfl⟩
  have hρL : ∀ (r : ℚ) (s : ℝ≥0), s ≤ (r : ℝ).toNNReal → (r : ℝ).toNNReal < T →
      ρ s ≤ L r := fun r s hr hrT => by
    refine csSup_le' ?_
    rintro _ ⟨r', hr', rfl⟩
    exact hLm r' r (hr'.le.trans hr) hrT
  have hbelow : ∀ s, ∀ a < ρ s, ∃ r : ℚ, (r : ℝ).toNNReal < s ∧ a < L r := by
    intro s a ha
    have hne : (A s).Nonempty := by
      refine nonempty_iff_ne_empty.2 fun h => ?_
      simp only [hρ, h, csSup_empty] at ha
      exact not_lt_bot ha
    obtain ⟨_, ⟨r, hr, rfl⟩, har⟩ := exists_lt_of_lt_csSup hne ha
    exact ⟨r, hr, har⟩
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ≥0) / 2) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [div_lt_one two_pos]; exact one_lt_two)
  have hpq : ∀ s, 0 < s → s ≤ T → p s = q (ρ s) := by
    intro s hs hsT
    have key : ∀ n : ℕ, ∃ r : ℚ, (r : ℝ).toNNReal < s ∧ s - s * (1 / 2) ^ n ≤ (r : ℝ).toNNReal ∧
        ρ s - (1 / 2) ^ n ≤ L r := by
      intro n
      have h1 : s - s * (1 / 2) ^ n < s :=
        tsub_lt_self hs (mul_pos hs (pow_pos (by norm_num) _))
      obtain ⟨r1, hr1, hr1'⟩ := exists_rat_toNNReal h1
      by_cases h2 : ρ s - (1 / 2) ^ n < ρ s
      · obtain ⟨r2, hr2, hr2'⟩ := hbelow s _ h2
        rcases le_total (r1 : ℝ).toNNReal (r2 : ℝ).toNNReal with h3 | h3
        · exact ⟨r2, hr2, hr1.le.trans h3, hr2'.le⟩
        · exact ⟨r1, hr1', hr1.le, hr2'.le.trans (hLm r2 r1 h3 (hr1'.trans_le hsT))⟩
      · have h3 : ρ s = 0 := by
          by_contra h4
          exact h2 (tsub_lt_self (pos_iff_ne_zero.2 h4) (pow_pos (by norm_num) _))
        exact ⟨r1, hr1', hr1.le, by rw [h3, zero_tsub]; exact zero_le⟩
    choose r hr1 hr2 hr3 using key
    have h1 : Tendsto (fun n => ((r n : ℚ) : ℝ).toNNReal) atTop (𝓝 s) := by
      have h2 := (tendsto_const_nhds (x := s)).sub ((tendsto_const_nhds (x := s)).mul hpow)
      rw [mul_zero, tsub_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds hr2
        fun n => (hr1 n).le
    have h2 : Tendsto (fun n => L (r n)) atTop (𝓝 (ρ s)) := by
      have h3 := (tendsto_const_nhds (x := ρ s)).sub hpow
      rw [tsub_zero] at h3
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds hr3
        fun n => hLρ _ _ (hr1 n)
    exact tendsto_nhds_unique ((hp.tendsto s).comp h1)
      (((hq.tendsto _).comp h2).congr fun n => (hpL _ ((hr1 n).trans_le hsT)).symm)
  have hp0 : p 0 = q 0 := by
    have := he 0 0 zero_le
    rwa [h0] at this
  have hpρ : ∀ s ≤ T, p s = q (ρ s) := fun s hs => by
    rcases eq_zero_or_pos s with h1 | h1
    · rw [h1, hρ0, hp0]
    · exact hpq s h1 hs
  have hright : ∀ s < T, ∀ b, ρ s < b → ∃ s' > s, ρ s' < b := by
    intro s hs b hb
    by_contra hcon
    push Not at hcon
    have hconst : ∀ x ∈ Ioo (ρ s) b, q x = p s := by
      intro x hx
      have hin : ∀ r1 r2 : ℚ, (r1 = 0 ∧ s = 0 ∨ (r1 : ℝ).toNNReal < s) →
          s < (r2 : ℝ).toNNReal → (r2 : ℝ).toNNReal < T →
          q x ∈ p '' Icc (r1 : ℝ).toNNReal (r2 : ℝ).toNNReal := by
        intro r1 r2 hr1 hr2 hr2T
        have h12 : (r1 : ℝ).toNNReal ≤ (r2 : ℝ).toNNReal := by
          rcases hr1 with ⟨h1, -⟩ | h1
          · rw [h1]; simp
          · exact (h1.trans hr2).le
        have h1 : ∀ᶠ k in atTop, σ (φ k) (r1 : ℝ).toNNReal < x := by
          rcases hr1 with ⟨h1, -⟩ | h1
          · refine Eventually.of_forall fun k => ?_
            rw [h1, Rat.cast_zero, Real.toNNReal_zero, h0]
            exact zero_le.trans_lt hx.1
          · exact (hlim r1 (h1.trans hs)).eventually
              (Iio_mem_nhds ((hLρ _ _ h1).trans_lt hx.1))
        have h2 : ∀ᶠ k in atTop, x < σ (φ k) (r2 : ℝ).toNNReal := by
          obtain ⟨s', hs', hs'2⟩ := exists_between hr2
          have h3 : b ≤ L r2 := (hcon s' hs').trans (hρL _ _ hs'2.le hr2T)
          exact (hlim r2 hr2T).eventually (Ioi_mem_nhds (hx.2.trans_le h3))
        have hcl : IsClosed (p '' Icc (r1 : ℝ).toNNReal (r2 : ℝ).toNNReal) :=
          (isCompact_Icc.image hp).isClosed
        obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and (hev _ hr2T))).exists
        have h4 : ContinuousOn (σ (φ k)) (Icc (r1 : ℝ).toNNReal (r2 : ℝ).toNNReal) :=
          (hc (φ k)).mono (Icc_subset_Icc zero_le hk3)
        obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc h12 h4 ⟨hk1.le, hk2.le⟩
        exact ⟨y, hy, by rw [he (φ k) y (hy.2.trans hk3), hyx]⟩
      have key : ∀ n : ℕ, ∃ y : ℝ≥0, s - (1 / 2) ^ n ≤ y ∧ y ≤ s + (1 / 2) ^ n ∧
          p y = q x := by
        intro n
        have hn : (0 : ℝ≥0) < (1 / 2) ^ n := pow_pos (by norm_num) _
        obtain ⟨r2, hr2, hr2'⟩ := exists_rat_toNNReal (lt_min hs (lt_add_of_pos_right s hn))
        obtain ⟨r1, hr1, hr1'⟩ : ∃ r1 : ℚ, (r1 = 0 ∧ s = 0 ∨ (r1 : ℝ).toNNReal < s) ∧
            s - (1 / 2) ^ n ≤ (r1 : ℝ).toNNReal := by
          rcases eq_zero_or_pos s with h1 | h1
          · exact ⟨0, Or.inl ⟨rfl, h1⟩, by rw [h1, zero_tsub]; exact zero_le⟩
          · obtain ⟨r1, h2, h3⟩ := exists_rat_toNNReal (tsub_lt_self h1 hn)
            exact ⟨r1, Or.inr h3, h2.le⟩
        obtain ⟨y, hy, hyx⟩ := hin r1 r2 hr1 hr2 (hr2'.trans_le (min_le_left _ _))
        exact ⟨y, hr1'.trans hy.1, hy.2.trans (hr2'.le.trans (min_le_right _ _)), hyx⟩
      choose y hy1 hy2 hy3 using key
      have hyl : Tendsto y atTop (𝓝 s) := by
        have h1 := (tendsto_const_nhds (x := s)).sub hpow
        have h2 := (tendsto_const_nhds (x := s)).add hpow
        rw [tsub_zero] at h1
        rw [add_zero] at h2
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 hy1 hy2
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hy3 n).symm)
        ((hp.tendsto s).comp hyl)
    obtain ⟨a1, ha1, ha1'⟩ := exists_between hb
    obtain ⟨a2, ha2, ha2'⟩ := exists_between ha1'
    obtain ⟨u, hu, hne⟩ := hqn a1 a2 ha2
    exact hne ((hconst u ⟨ha1.trans_le hu.1, hu.2.trans_lt ha2'⟩).trans
      (hconst a1 ⟨ha1, ha1'⟩).symm)
  refine ⟨ρ, ?_, hρm.monotoneOn _, hρ0, hρC _, hpρ⟩
  intro s hs
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨r, hr, har⟩ := hbelow s a ha
    refine mem_nhdsWithin_of_mem_nhds ?_
    exact mem_of_superset (Ioi_mem_nhds hr) fun y hy => har.trans_le (hLρ _ _ hy)
  · rcases hs.2.lt_or_eq with h1 | h1
    · obtain ⟨s', hs', hb'⟩ := hright s h1 b hb
      refine mem_nhdsWithin_of_mem_nhds ?_
      exact mem_of_superset (Iio_mem_nhds hs') fun y hy => (hρm hy.le).trans_lt hb'
    · refine eventually_nhdsWithin_of_forall fun y hy => ?_
      exact (hρm (hy.2.trans_eq h1.symm)).trans_lt hb

end IGBlueprint.Lib.N36_3
