import IGBlueprint.Lib.N14_1FinTstTop
import IGBlueprint.Lib.N10_9TsFinC
import IGBlueprint.Lib.N8_2FinCpl
import IGBlueprint.Lib.N14_1Law

/-!
# Node 14.1, uniqueness: a pattern near the origin, for a general word

`ret_small`: a fixed chord does not come back to small neighborhoods of the origin. `bot_pat`: up to a small error the
probability of a pattern which ends near the origin is bounded by the probability of the pattern for the chord with two
force points at the origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N10_9Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ}

/-- First above the level `a`, then below the level `b`. -/
def HL (a b : ℝ) : Set Tr := {x | high a x.1 ∧ low b x.2.2}

theorem isOpen_HL (a b : ℝ) : IsOpen (HL a b) :=
  ((N14_1.isOpen_high a).preimage continuous_fst).inter
    ((N14_1.isOpen_low b).preimage (continuous_snd.comp continuous_snd))

/-- The low sets are small. -/
theorem low_small {U : Set Sph} (hU : IsOpen U) (h : pt 0 ∈ U) : ∃ b : ℝ, ∀ p, low b p → p ∈ U := by
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hU.preimage OnePoint.continuous_coe) 0 h
  refine ⟨Real.log r, fun p hp => ?_⟩
  rcases hp with rfl | ⟨h2, h3⟩
  · exact h
  · obtain ⟨z, rfl⟩ : ∃ z : ℂ, p = pt z := ⟨value p, (N17_2Chart.pt_value h2).symm⟩
    by_cases hz : z = 0
    · rw [hz]; exact h
    · refine h1 (mem_ball_zero_iff.2 ?_)
      exact (Real.log_lt_log_iff (norm_pos_iff.2 hz) hr).1 h3

/-- **A fixed chord does not come back to small neighborhoods of the origin.** -/
theorem ret_small (hk : ordinary k) {w : Word} (hw : w.legal) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, chordal k w {c | Occ c.rep (HL a b)} ≤ ENNReal.ofReal η := by
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hm : ∀ n : ℕ, MeasurableSet {c : Curve | Occ c.rep (HL a (-n))} := fun n => measurableSet_occ_rep (isOpen_HL _ _)
  have hanti : Antitone fun n : ℕ => {c : Curve | Occ c.rep (HL a (-n))} := by
    rintro n m hnm c ⟨s, u, t, h1, h2, h3, h4⟩
    exact ⟨s, u, t, h1, h2, h3, low_mono (neg_le_neg (Nat.cast_le.2 hnm)) h4⟩
  have h0 : chordal k w (⋂ n : ℕ, {c : Curve | Occ c.rep (HL a (-n))}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [N4_5I.C3a k w hk (N5_2.ready_of_legal hw) hw] with c hc hcc
    have hc0 : c.rep 0 = pt 0 := (N17_2Chart.run_coe c 0).symm.trans hc.2.1
    have h1 : ∀ᶠ s in 𝓝 (0 : unitInterval), low a (c.rep s) :=
      c.rep.continuous.continuousAt.eventually_mem ((N14_1.isOpen_low a).mem_nhds (by rw [hc0]; exact Or.inl rfl))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have hK : IsCompact (c.rep '' {s | δ ≤ dist s 0}) :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image c.rep.continuous
    have h3 : pt 0 ∈ (c.rep '' {s | δ ≤ dist s 0})ᶜ := by
      rintro ⟨s, hs, e⟩
      have h4 : (s : ℝ) = 0 := hc.1 s.2 ⟨le_rfl, zero_le_one⟩ (by
        rw [N17_2Chart.run_coe, e]; exact hc.2.1.symm)
      have h5 : s = 0 := Subtype.ext h4
      rw [h5] at hs
      have h6 : δ ≤ dist (0 : unitInterval) 0 := hs
      rw [dist_self] at h6
      linarith
    obtain ⟨b, hb⟩ := low_small hK.isClosed.isOpen_compl h3
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    obtain ⟨s, u, t, h4, h5, h6, h7⟩ := mem_iInter.1 hcc n
    refine hb _ (low_mono (by linarith) h7) ⟨t, ?_, rfl⟩
    by_contra h8
    have h8 : dist t 0 < δ := not_le.1 h8
    have h9 : dist s 0 ≤ dist t 0 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      show |(s : ℝ) - 0| ≤ |(t : ℝ) - 0|
      rw [sub_zero, sub_zero, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1]
      exact h4.trans h5
    exact high_not_low h6 (h2 (h9.trans_lt h8))
  have h1 := tendsto_measure_iInter_atTop (μ := chordal k w) (fun n => (hm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_le_const (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨_, hn⟩

/-- A pattern before the first visit is a pattern of the first part. -/
theorem occ_first {c : Curve} {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {O : Set Tr} {s u t : unitInterval} (h1 : s ≤ u)
    (h2 : u ≤ t) (h3 : (t : ℝ) ≤ τ) (h : (c.rep s, c.rep u, c.rep t) ∈ O) : Occ (c.part 0 τ).rep O := by
  rw [N17_2Glue.part_eq, occ_raw]
  have hm : ∀ x : unitInterval, x ≤ t → (x : ℝ) / τ ∈ unitInterval := fun x hx =>
    ⟨div_nonneg x.2.1 hτ.le, (div_le_one hτ).2 (le_trans (show (x : ℝ) ≤ t from hx) h3)⟩
  have he : ∀ (x : unitInterval) (hx : x ≤ t), N17_2Glue.partRaw c 0 τ ⟨_, hm x hx⟩ = c.rep x := fun x hx => by
    rw [N17_2Glue.partRaw_apply, ← N17_2Chart.run_coe]
    congr 1
    show 0 + (τ - 0) * ((x : ℝ) / τ) = x
    field_simp
    ring
  refine ⟨⟨_, hm s (h1.trans h2)⟩, ⟨_, hm u h2⟩, ⟨_, hm t le_rfl⟩, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (show (s : ℝ) ≤ u from h1) hτ.le
  · exact div_le_div_of_nonneg_right (show (u : ℝ) ≤ t from h2) hτ.le
  · rw [he s (h1.trans h2), he u h2, he t le_rfl]; exact h

theorem two_zero_ready {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (Word.two l r 0 0).legal :=
  (N10_8Fin.two_ok hl hr le_rfl le_rfl).legal

/-- **A pattern near the origin, for a general word.** -/
theorem bot_pat (hk : ordinary k) {w : Word} (hw : w.legal) {η : ℝ} (hη : 0 < η) : ∃ b : ℝ,
    ∀ {Φ : SphereMap}, ContinuousOn Φ (closure half) → ∀ {O : Set Tr}, IsOpen O →
      (∀ p ∈ closure half, ¬ low b p → ∀ x ∈ O, x.2.2 ≠ Φ p) →
      chordal k w {c | Occ (Φ ∘ c.rep) O} ≤
        chordal k (.two (w.cum .left 0) (w.cum .right 0) 0 0) {c | Occ (Φ ∘ c.rep) O} + ENNReal.ofReal η := by
  have hl := hw.2 .left 0 le_rfl
  have hr := hw.2 .right 0 le_rfl
  set v := Word.two (w.cum .left 0) (w.cum .right 0) 0 0 with hv
  have hvl : v.legal := two_zero_ready hl hr
  have hvc : ∀ (s : Side) (z : ℝ), 0 ≤ z → v.cum s z = w.cum s 0 := fun s z hz => by
    rw [hv, N10_8Fin.cum_two, ite_eq_left (by cases s <;> simpa [Side.select] using hz)]
    cases s <;> rfl
  -- the scales
  obtain ⟨X, hX, hXc⟩ : ∃ X : ℝ, 0 < X ∧ ∀ (s : Side) (z : ℝ), 0 ≤ z → z < X → w.cum s z = v.cum s z := by
    have h1 : ∀ s : Side, ∃ X : ℝ, 0 < X ∧ ∀ z, 0 < z → z < X → w.cum s z = w.cum s 0 := fun s => by
      obtain ⟨X, hX, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (N14_1.eventually_cum_zero w s)
      exact ⟨X, hX, fun z h1 h2 => h ⟨h1, h2⟩⟩
    obtain ⟨X₁, h2, h3⟩ := h1 .left
    obtain ⟨X₂, h4, h5⟩ := h1 .right
    refine ⟨min X₁ X₂, lt_min h2 h4, fun s z hz hzX => ?_⟩
    rw [hvc s z hz]
    rcases hz.eq_or_lt with rfl | h6
    · rfl
    · cases s
      · exact h3 z h6 (hzX.trans_le (min_le_left _ _))
      · exact h5 z h6 (hzX.trans_le (min_le_right _ _))
  obtain ⟨R, hR, hR10, hRe⟩ : ∃ R : ℝ, 0 < R ∧ 10 * R ≤ X ∧
      √(Real.exp (2 * (N6_1.massTot w v * R / X) ^ 2 / k) - 1) ≤ η / 2 := by
    have hc : Continuous fun R : ℝ => √(Real.exp (2 * (N6_1.massTot w v * R / X) ^ 2 / k) - 1) := by fun_prop
    have h1 := hc.tendsto 0
    have e0 : √(Real.exp (2 * (N6_1.massTot w v * 0 / X) ^ 2 / k) - 1) = 0 := by simp
    rw [e0] at h1
    have h2 : Tendsto (fun R : ℝ => 10 * R) (𝓝 0) (𝓝 (10 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h2
    obtain ⟨R, ⟨h3, h4⟩, h5⟩ := (((h1.eventually_le_const (by positivity : 0 < η / 2)).and
      (h2.eventually_le_const hX)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨R, h5, h4, h3⟩
  obtain ⟨b, hb⟩ := ret_small hk hw (Real.log R - 1) (half_pos hη)
  refine ⟨b, fun {Φ} hΦ {O} hO hfar => ?_⟩
  obtain ⟨O', hO', hOe⟩ := pull hΦ hO
  have hocc : ∀ {c : Curve}, c.trace ⊆ closure half → (Occ (Φ ∘ c.rep) O ↔ Occ c.rep O') := fun {c} hc =>
    exists_congr fun s => exists_congr fun u => exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
      (hOe _ (rep_mem hc s) _ (rep_mem hc u) _ (rep_mem hc t)).symm
  have hA : MeasurableSet {c : Curve | Occ c.rep O'} := measurableSet_occ_rep hO'
  have h1 := N8_2Fin.far_tv hk.1 (N5_2.ready_of_legal hw) (N5_2.ready_of_legal hvl) hR hR10 hXc hA
  have h2 : chordal k w {c | Occ (Φ ∘ c.rep) O} ≤ chordal k w ((fun c => c.through (N8_2Fin.outB R)) ⁻¹' {c | Occ c.rep O'} ∪
      {c | Occ c.rep (HL (Real.log R - 1) b)}) := by
    refine measure_mono_ae ?_
    filter_upwards [N4_5I.C3a k w hk (N5_2.ready_of_legal hw) hw] with c hc h
    have hcs := hc.2.2.2.1
    obtain ⟨s, u, t, h3, h4, h5⟩ := (hocc hcs).1 h
    set τ := c.firstTime (N8_2Fin.outB R) with hτ
    have hτI := N15_4Fin.ft_mem (N8_2Fin.outB R) c
    by_cases htτ : (t : ℝ) ≤ τ
    · refine Or.inl ?_
      have hc0 : c.run 0 = pt 0 := hc.2.1
      have hτ0 : 0 < τ := by
        refine lt_of_le_of_ne hτI.1 fun e => ?_
        have h6 : c.run τ ∈ N8_2Fin.outB R := by
          by_cases h7 : τ < 1
          · exact (N6_5Fin.first_spec (N8_2Fin.isClosed_outB R) h7)
          · rw [show τ = 1 from le_antisymm hτI.2 (not_lt.1 h7), hc.2.2.1]; exact Or.inl rfl
        rw [← e, hc0] at h6
        rcases h6 with h6 | h6
        · exact OnePoint.coe_ne_infty _ h6
        · have : ‖value (pt 0)‖ = 0 := norm_zero
          linarith
      exact occ_first hτ0 hτI.2 h3 h4 htτ h5
    · refine Or.inr ?_
      have htτ := not_le.1 htτ
      have h6 : c.run τ ∈ N8_2Fin.outB R := N6_5Fin.first_spec (N8_2Fin.isClosed_outB R) (htτ.trans_le t.2.2)
      have h7 : high (Real.log R - 1) (c.run τ) := by
        rcases h6 with h6 | h6
        · exact Or.inl h6
        · by_cases h8 : c.run τ = pole
          · exact Or.inl h8
          · refine Or.inr ⟨fun h9 => ?_, ?_⟩
            · rw [h9] at h6
              have : ‖value (pt 0)‖ = 0 := norm_zero
              linarith
            · have h9 : Real.log R ≤ Real.log ‖value (c.run τ)‖ := Real.log_le_log hR h6
              show _ < Real.log ‖value (c.run τ)‖
              linarith
      refine ⟨⟨τ, hτI⟩, ⟨τ, hτI⟩, t, le_rfl, htτ.le, ?_, ?_⟩
      · show high _ (c.rep ⟨τ, hτI⟩)
        rw [← N17_2Chart.run_coe]; exact h7
      · by_contra h8
        exact hfar _ (rep_mem hcs t) h8 _ ((hOe _ (rep_mem hcs s) _ (rep_mem hcs u) _ (rep_mem hcs t)).1 h5) rfl
  have h3 : chordal k v ((fun c => c.through (N8_2Fin.outB R)) ⁻¹' {c | Occ c.rep O'}) ≤
      chordal k v {c | Occ (Φ ∘ c.rep) O} := by
    refine measure_mono_ae ?_
    filter_upwards [N3_2.ae_trace hk.1 hvl.1] with c hc h
    have hτI := N15_4Fin.ft_mem (N8_2Fin.outB R) c
    exact (hocc hc).2 (Ts.occ_part le_rfl hτI.1 hτI.2 h)
  refine h2.trans ((measure_union_le _ _).trans ((add_le_add (h1.trans (add_le_add h3
    (ENNReal.ofReal_le_ofReal hRe))) hb).trans (le_of_eq ?_)))
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end IGBlueprint.Lib.N14_1FinTst
