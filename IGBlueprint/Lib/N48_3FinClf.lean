import IGBlueprint.Lib.N48_3FinClk

/-!
# Node 48.3, `PathStep`: the curve before the pole in the clock of its past

`Cv.follows`: the half path `hp c` is the curve `c` in the clock. `Cv.read`: before a time it is read from the piece up to this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

section
variable {c : Curve} (h : Cv c)
include h

theorem Cv.Lpos : 0 < Lc c := Lc_pos_of_ne (by rw [h.start, h.finish]; exact OnePoint.coe_ne_infty _)

theorem Cv.zero_run : c.run 0 = pt 0 := h.start

theorem Cv.kr_strict : StrictMonoOn (fun v => v * Lc c + Nr c v) (Ico 0 1) := fun u hu v hv huv => by
  have h1 := h.Nr_mono hu.1 huv.le hv.2
  have h2 := h.Lpos
  dsimp only
  nlinarith

theorem Cv.kr_cont : ContinuousOn (fun v => v * Lc c + Nr c v) (Ico 0 1) := (continuousOn_id.mul continuousOn_const).add h.Nr_cont

theorem Cv.kr_zero : (0:ℝ) * Lc c + Nr c 0 = 0 := by
  have : Nr c 0 = 0 := by
    unfold Nr
    have e : ((fun q => ‖value (c.run (0 * q))‖) '' I) = {0} := by
      ext x
      constructor
      · rintro ⟨q, -, rfl⟩
        simp only [zero_mul, h.zero_run]
        show ‖(0:ℂ)‖ = 0
        exact norm_zero
      · rintro rfl
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        simp only [zero_mul, h.zero_run]
        show ‖(0:ℂ)‖ = 0
        exact norm_zero
    rw [e, csSup_singleton]
  rw [this]; ring

/-- The modulus tends to infinity at the end. -/
theorem Cv.far (R : ℝ) : ∃ δ < 1, 0 ≤ δ ∧ ∀ v ∈ Ico δ 1, R < ‖value (c.run v)‖ := by
  have h1 : ContinuousWithinAt c.run I 1 := N1_2.continuousOn_run c 1 ⟨zero_le_one, le_rfl⟩
  have h2 : (pt '' Metric.closedBall 0 R)ᶜ ∈ 𝓝 (c.run 1) := by
    refine ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
    rw [show c.run 1 = IGBlueprint.pole from h.finish]
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have h3 := h1 h2
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨max 0 (1 - ε / 2), max_lt zero_lt_one (by linarith), le_max_left _ _, fun v hv => ?_⟩
  have h5 : 0 ≤ v := (le_max_left _ _).trans hv.1
  have h6 : 1 - ε / 2 ≤ v := (le_max_right _ _).trans hv.1
  have h7 := h4 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2], h5, hv.2.le⟩
  by_contra hn
  exact h7 ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hn), h.pt_run ⟨h5, hv.2⟩⟩

theorem Cv.kr_surj (t : ℝ≥0) : ∃ v ∈ Ico (0:ℝ) 1, v * Lc c + Nr c v = t := by
  obtain ⟨δ, h1, h2, h3⟩ := h.far t
  have h4 := h3 δ ⟨le_rfl, h1⟩
  have h5 := h.le_Nr ⟨h2, h1⟩ (show (1:ℝ) ∈ I from ⟨zero_le_one, le_rfl⟩)
  rw [mul_one] at h5
  have h6 := h.Lpos
  obtain ⟨v, h7, h8⟩ := intermediate_value_Icc h2 (h.kr_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt h1⟩) (show (t:ℝ) ∈ Icc _ _ from
    ⟨by rw [h.kr_zero]; exact t.2, by nlinarith⟩)
  exact ⟨v, ⟨h7.1, h7.2.trans_lt h1⟩, h8⟩

theorem Cv.ck_one : ck c 1 = ⊤ := by
  refine top_unique ?_
  refine le_trans ?_ (le_add_self : nm c 1 ≤ _)
  refine ENNReal.le_of_forall_nnreal_lt fun r _ => ?_
  obtain ⟨δ, h1, h2, h3⟩ := h.far r
  obtain ⟨q, h4, h5⟩ := exists_rat_btwn h1
  refine le_iSup_of_le q ?_
  rw [ite_eq_left (show (q:ℝ) ∈ I from ⟨h2.trans h4.le, h5.le⟩), one_mul]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h3 q ⟨h4.le, h5⟩).le)
  rw [ENNReal.ofReal_coe_nnreal]

/-- The inverse of the clock. -/
theorem Cv.iv_eq {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) {t : ℝ≥0} (ht : v * Lc c + Nr c v = t) : iv c t = v := by
  have key : ∀ q : ℚ, ((q:ℝ) ∈ I ∧ ck c q ≤ t) ↔ (q:ℝ) ∈ Icc 0 v := fun q => by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (q:ℝ) < 1 := lt_of_le_of_ne h1.2 fun h3 => by
        rw [h3, h.ck_one] at h2; exact ENNReal.coe_ne_top (top_unique h2)
      rw [h.ck_eq ⟨h1.1, h3⟩, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t), ← ht] at h2
      exact ⟨h1.1, (h.kr_strict.le_iff_le ⟨h1.1, h3⟩ hv).1 h2⟩
    · intro h1
      have h3 : (q:ℝ) < 1 := h1.2.trans_lt hv.2
      refine ⟨⟨h1.1, h3.le⟩, ?_⟩
      rw [h.ck_eq ⟨h1.1, h3⟩, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t), ← ht]
      exact (h.kr_strict.le_iff_le ⟨h1.1, h3⟩ hv).2 h1.2
  unfold iv
  simp only [key]
  refine le_antisymm (ciSup_le fun q => ?_) ?_
  · split_ifs with h1
    · exact h1.2
    · exact hv.1
  · refine le_of_forall_lt fun x hx => ?_
    by_cases hx0 : x < 0
    · refine hx0.trans_le ?_
      refine le_ciSup_of_le ⟨1, ?_⟩ 0 ?_
      · rintro _ ⟨q, rfl⟩
        dsimp only
        split_ifs with h1
        · exact h1.2.trans hv.2.le
        · exact zero_le_one
      · split_ifs <;> simp
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
      refine h1.trans_le (le_ciSup_of_le ⟨1, ?_⟩ q ?_)
      · rintro _ ⟨q, rfl⟩
        dsimp only
        split_ifs with h1
        · exact h1.2.trans hv.2.le
        · exact zero_le_one
      · rw [ite_eq_left ⟨(not_lt.1 hx0).trans h1.le, h2.le⟩]

theorem Cv.iv_spec (t : ℝ≥0) : iv c t ∈ Ico (0:ℝ) 1 ∧ iv c t * Lc c + Nr c (iv c t) = t := by
  obtain ⟨v, hv, h1⟩ := h.kr_surj t
  rw [h.iv_eq hv h1]; exact ⟨hv, h1⟩

theorem Cv.iv_mono : StrictMono (iv c) := fun s t hst => by
  obtain ⟨h1, h2⟩ := h.iv_spec s
  obtain ⟨h3, h4⟩ := h.iv_spec t
  refine (h.kr_strict.lt_iff_lt h1 h3).1 ?_
  rw [h2, h4]; exact_mod_cast hst

theorem Cv.kr_nonneg {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : 0 ≤ v * Lc c + Nr c v :=
  add_nonneg (mul_nonneg hv.1 (Lc_nonneg c)) ((norm_nonneg _).trans (h.le_Nr hv ⟨le_rfl, zero_le_one⟩))

theorem Cv.iv_range : range (iv c) = Ico 0 1 := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨t, rfl⟩; exact (h.iv_spec t).1
  · exact ⟨⟨_, h.kr_nonneg hv⟩, h.iv_eq hv rfl⟩

theorem Cv.iv_cont : Continuous (iv c) := by
  have h1 : Monotone fun t => (⟨iv c t, (h.iv_spec t).1⟩ : Ico (0:ℝ) 1) := fun s t hst => h.iv_mono.monotone hst
  have h2 : Function.Surjective fun t => (⟨iv c t, (h.iv_spec t).1⟩ : Ico (0:ℝ) 1) := fun v => by
    obtain ⟨t, ht⟩ : (v:ℝ) ∈ range (iv c) := by rw [h.iv_range]; exact v.2
    exact ⟨t, Subtype.ext ht⟩
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- **The curve in this clock.** -/
theorem Cv.follows : Follows c (hp c) (iv c) := by
  have h0 : iv c 0 = 0 := h.iv_eq ⟨le_rfl, zero_lt_one⟩ (by rw [h.kr_zero]; rfl)
  have hr : ∀ t, c.run (iv c t) = pt ((hp c).η t) := fun t => (h.pt_run (h.iv_spec t).1).symm
  refine ⟨⟨?_, ?_, fun t => ?_, ?_, ?_⟩, h.iv_mono, h.iv_cont, h0, h.iv_range, hr⟩
  · exact h.contg.comp_continuous h.iv_cont fun t => (h.iv_spec t).1
  · show value (c.run (iv c 0)) = 0
    rw [h0, h.zero_run]; rfl
  · have h1 : pt ((hp c).η t) ∈ closure half := h.sub ⟨iv c t, ⟨(h.iv_spec t).1.1, (h.iv_spec t).1.2.le⟩, hr t⟩
    exact N1_1.mem_closure_half h1
  · have h1 : Tendsto (iv c) atTop (𝓝[I] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun t => ⟨(h.iv_spec t).1.1, (h.iv_spec t).1.2.le⟩⟩
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => .of_forall fun t => (h.iv_spec t).1.2.trans hx⟩
      obtain ⟨y, h1, h2⟩ := exists_between (max_lt hx zero_lt_one)
      have h3 : y ∈ range (iv c) := by rw [h.iv_range]; exact ⟨(le_max_right _ _).trans h1.le, h2⟩
      obtain ⟨t, ht⟩ := h3
      filter_upwards [eventually_ge_atTop t] with s hs
      exact ((le_max_left _ _).trans_lt h1).trans_le (ht ▸ h.iv_mono.monotone hs)
    have h2 := (N1_2.continuousOn_run c 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1
    rw [show c.run 1 = IGBlueprint.pole from h.finish] at h2
    exact h2.congr fun t => hr t
  · refine dense_iff_inter_open.2 fun O hO ⟨t, ht⟩ => ?_
    have h1 : ∃ t' : ℝ≥0, t < t' ∧ Icc t t' ⊆ O := by
      obtain ⟨u, hu, h1⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds ht) ⟨t + 1, lt_add_one t⟩
      obtain ⟨m, h2, h3⟩ := exists_between hu
      exact ⟨m, h2, fun x hx => h1 ⟨hx.1, hx.2.trans_lt h3⟩⟩
    obtain ⟨t', h2, h3⟩ := h1
    have m1 := (h.iv_spec t).1
    have m2 := (h.iv_spec t').1
    obtain ⟨r, r1, r2, r3⟩ := h.dense ⟨iv c t, m1.1, m1.2.le⟩ ⟨iv c t', m2.1, m2.2.le⟩ (h.iv_mono h2)
    obtain ⟨u, hu⟩ : (r:ℝ) ∈ range (iv c) := by rw [h.iv_range]; exact ⟨r.2.1, lt_of_lt_of_le (show (r:ℝ) < iv c t' from r2) m2.2.le⟩
    refine ⟨u, h3 ⟨h.iv_mono.le_iff_le.1 (by rw [hu]; exact le_of_lt r1), h.iv_mono.le_iff_le.1 (by rw [hu]; exact le_of_lt r2)⟩, ?_⟩
    rw [← hu, hr u] at r3
    obtain ⟨w, hw, e⟩ := r3
    show (hp c).η u ∈ H
    rw [← OnePoint.coe_injective e]; exact hw

/-- Before the time `σ` the half path is read from the piece up to `σ`. -/
theorem Cv.read {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) {t : ℝ≥0} (ht : t < (ck (c.part 0 σ) 1).toNNReal) :
    (hp (c.part 0 σ)).η t = (hp c).η t := by
  have hσI : σ ∈ I := ⟨hσ.1, hσ.2.le⟩
  rw [ck_part c hσI ⟨zero_le_one, le_rfl⟩, mul_one, h.ck_eq hσ] at ht
  obtain ⟨m, e⟩ := h.iv_spec t
  have h1 : (t:ℝ) < σ * Lc c + Nr c σ := by
    have := NNReal.coe_lt_coe.2 ht
    rwa [show (ENNReal.ofReal (σ * Lc c + Nr c σ)).toNNReal = (σ * Lc c + Nr c σ).toNNReal from rfl, Real.coe_toNNReal _ (h.kr_nonneg hσ)] at this
  have h2 : iv c t < σ := (h.kr_strict.lt_iff_lt m hσ).1 (by rw [e]; exact h1)
  have h3 : 0 < σ := m.1.trans_lt h2
  have h4 : iv (c.part 0 σ) t = iv c t / σ := by
    have key : ∀ q : ℚ, ((q:ℝ) ∈ I ∧ ck (c.part 0 σ) q ≤ t) ↔ (q:ℝ) ∈ Icc 0 (iv c t / σ) := fun q => by
      constructor
      · rintro ⟨h5, h6⟩
        have h7 : σ * q ∈ Ico (0:ℝ) 1 := ⟨mul_nonneg h3.le h5.1, lt_of_le_of_lt (by nlinarith [h5.2]) hσ.2⟩
        rw [ck_part c hσI h5, h.ck_eq h7, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t), ← e] at h6
        have h8 := (h.kr_strict.le_iff_le h7 m).1 h6
        exact ⟨h5.1, by rw [le_div_iff₀ h3]; linarith⟩
      · intro h5
        have h6 : σ * q ≤ iv c t := by have := h5.2; rw [le_div_iff₀ h3] at this; linarith
        have h7 : (q:ℝ) ∈ I := ⟨h5.1, h5.2.trans ((div_le_one h3).2 h2.le)⟩
        have h8 : σ * q ∈ Ico (0:ℝ) 1 := ⟨mul_nonneg h3.le h5.1, h6.trans_lt m.2⟩
        refine ⟨h7, ?_⟩
        rw [ck_part c hσI h7, h.ck_eq h8, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg t), ← e]
        exact (h.kr_strict.le_iff_le h8 m).2 h6
    have hv0 : 0 ≤ iv c t / σ := div_nonneg m.1 h3.le
    have hv1 : iv c t / σ ≤ 1 := (div_le_one h3).2 h2.le
    have hb : BddAbove (range fun q : ℚ => open scoped Classical in if (q:ℝ) ∈ Icc 0 (iv c t / σ) then (q:ℝ) else 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨q, rfl⟩
      dsimp only
      split_ifs with h5
      · exact h5.2.trans hv1
      · exact zero_le_one
    unfold iv at key ⊢
    simp only [key]
    refine le_antisymm (ciSup_le fun q => ?_) (le_of_forall_lt fun x hx => ?_)
    · split_ifs with h5
      · exact h5.2
      · exact hv0
    · by_cases hx0 : x < 0
      · refine hx0.trans_le (le_ciSup_of_le hb 0 ?_)
        split_ifs <;> simp
      · obtain ⟨q, h5, h6⟩ := exists_rat_btwn hx
        refine h5.trans_le (le_ciSup_of_le hb q ?_)
        rw [ite_eq_left ⟨(not_lt.1 hx0).trans h5.le, h6.le⟩]
  show value ((c.part 0 σ).run (iv (c.part 0 σ) t)) = value (c.run (iv c t))
  rw [h4, part_run c hσI ⟨div_nonneg m.1 h3.le, (div_le_one h3).2 h2.le⟩, mul_div_cancel₀ _ h3.ne']

end

end IGBlueprint.Lib.N48_3Fin
