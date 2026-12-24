import IGBlueprint.Lib.N62_6FinQEUnb

/-!
# Node 79.1, the pocket theorem: contacts of a chord without marks off the root

For a word whose marks are all at the root the law of the chord is scale invariant. `ae_unb`: when the chord touches a ray, it touches it beyond every radius. `ae_open_off`:
the point where the chord leaves a ray for an excursion is not in a given null set: the last contact in `[0,x]` has the law of `x` times the last contact in `[0,1]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_1 (wdil chordal_wdil' continuous_dilation)
open IGBlueprint.Lib.N62_6Fin (wdil_self trace_map')

variable {k : ℝ} {w : Word} {s : Side} {c : Curve}

/-- The contacts of `c` with the ray, by their distance to the root. -/
def Cts (s : Side) (c : Curve) : Set ℝ := {a | realPt (s.sign * a) ∈ c.trace}

theorem cts_closed (s : Side) (c : Curve) : IsClosed (Cts s c) :=
  (N9_8.isClosed_trace c).preimage ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id))

theorem cts_dil {l : ℝ} (hl : 0 < l) (a : ℝ) : l * a ∈ Cts s (c.map (dilation l)) ↔ a ∈ Cts s c := by
  show realPt (s.sign * (l * a)) ∈ (c.map (dilation l)).trace ↔ realPt (s.sign * a) ∈ c.trace
  rw [trace_map' (continuous_dilation hl.ne').continuousOn, show s.sign * (l * a) = l * (s.sign * a) by ring, ← N7_4Fin.dil_real]
  refine ⟨fun ⟨q, hq, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  have := congrArg (dilation l⁻¹) e
  rw [N7_4Fin.dil_undo hl.ne', N7_4Fin.dil_undo hl.ne'] at this
  exact this ▸ hq

theorem meas_cts (s : Side) {K : Set ℝ} (hK : IsCompact K) : MeasurableSet {c : Curve | Disjoint (Cts s c) K} := by
  have h := N19_1Rep.meas_miss (hK.image ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (continuous_const.mul (continuous_id (X := ℝ))) :
    Continuous fun a : ℝ => realPt (s.sign * a))).isClosed
  refine (congrArg MeasurableSet (Set.ext fun c => ?_)).mpr h
  constructor
  · intro h; refine disjoint_left.2 ?_; rintro _ h1 ⟨a, ha, rfl⟩; exact disjoint_left.1 h h1 ha
  · intro h; refine disjoint_left.2 fun a h1 h2 => ?_; exact disjoint_left.1 h h1 ⟨a, h2, rfl⟩

/-- **The law is scale invariant.** -/
theorem law_dil (hk : flowing k) (hw : w.ready) (hm : ∀ x ∈ w.marks, x = 0) {l : ℝ} (hl : 0 < l) {S : Set Curve} (hS : MeasurableSet S) :
    chordal k w {c | c.map (dilation l) ∈ S} = chordal k w S := by
  have h1 : chordal k w = (chordal k w).map fun c => c.map (dilation l) := by
    rw [← chordal_wdil' hk.1 hw.1 hl, wdil_self hm]
  conv_rhs => rw [h1]
  rw [Measure.map_apply (N61_1.measurable_cmap (continuous_dilation hl.ne')) hS]
  rfl

/-- **Contacts are unbounded.** -/
theorem ae_unb (hk : flowing k) (hw : w.ready) (hm : ∀ x ∈ w.marks, x = 0) (s : Side) :
    ∀ᵐ c ∂chordal k w, (∃ a > 0, a ∈ Cts s c) → ∀ R : ℝ, ∃ a > R, a ∈ Cts s c := by
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set μ := chordal k w with hμ
  let A : ℝ → Set Curve := fun r => ⋂ n : ℕ, {c | Disjoint (Cts s c) (Icc r n)}
  have hA : ∀ r, MeasurableSet (A r) := fun r => MeasurableSet.iInter fun n => meas_cts s isCompact_Icc
  have memA : ∀ r c, c ∈ A r ↔ ∀ x ≥ r, x ∉ Cts s c := fun r c => by
    simp only [A, mem_iInter]
    constructor
    · intro h x hx hx'
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact disjoint_left.1 (h n) hx' ⟨hx, hn⟩
    · intro h n
      exact disjoint_left.2 fun p hp hp' => h p hp'.1 hp
  have hsc : ∀ l > 0, μ (A l) = μ (A 1) := fun l hl => by
    rw [← law_dil hk hw hm hl (hA l)]
    congr 1
    ext c
    rw [mem_ofPred_eq, memA, memA]
    constructor
    · intro h x hx hx'
      exact h (l * x) (by nlinarith) ((cts_dil hl x).2 hx')
    · intro h x hx hx'
      refine h (x / l) ((le_div_iff₀ hl).2 (by linarith)) ((cts_dil hl _).1 ?_)
      rwa [mul_div_cancel₀ _ hl.ne']
  have mono : ∀ {r r' : ℝ}, r ≤ r' → A r ⊆ A r' := fun h c hc' => by
    rw [memA] at hc' ⊢; exact fun x hx => hc' x (h.trans hx)
  -- `A₀`: no contact at all
  have h4 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => A (1 / ((n:ℝ) + 1))) (fun n => (hA _).nullMeasurableSet)
    (fun n m hnm => mono (one_div_le_one_div_of_le (by positivity) (by have : (n:ℝ) ≤ m := by exact_mod_cast hnm
                                                                       linarith))) ⟨0, measure_ne_top _ _⟩
  have h5 : μ (⋂ n : ℕ, A (1 / ((n:ℝ) + 1))) = μ (A 1) := by
    refine tendsto_nhds_unique h4 ?_
    simp only [Function.comp_def]
    exact tendsto_const_nhds.congr fun n => (hsc _ (by positivity)).symm
  have h6 : ∀ n : ℕ, ∀ᵐ c ∂μ, c ∈ A ((n:ℝ) + 1) → c ∈ ⋂ n : ℕ, A (1 / ((n:ℝ) + 1)) := fun n => by
    have h7 : (⋂ n : ℕ, A (1 / ((n:ℝ) + 1))) ⊆ A ((n:ℝ) + 1) := (iInter_subset _ 0).trans (mono (by simp))
    have h8 := ae_eq_of_subset_of_measure_ge h7 (by rw [h5, hsc _ (by positivity)]) (MeasurableSet.iInter fun n => hA _).nullMeasurableSet (measure_ne_top _ _)
    exact h8.symm.le
  filter_upwards [ae_all_iff.2 h6] with c hc' ⟨a, ha, hac⟩ R
  obtain ⟨n, hn⟩ := exists_nat_ge R
  by_contra hno
  push Not at hno
  have h9 := hc' n ((memA _ _).2 fun x hx => hno x (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
  exact (memA _ c).1 (mem_iInter.1 h9 m) a hm.le hac

/-! ### The last contact in `[0,x]` -/

/-- The last contact in `[0,x]`. -/
def lst (s : Side) (x : ℝ) (c : Curve) : ℝ := sSup (insert 0 (Cts s c ∩ Icc 0 x))

theorem lst_cpt (x : ℝ) : IsCompact (insert 0 (Cts s c ∩ Icc 0 x)) := (isCompact_Icc.inter_left (cts_closed s c)).insert 0

theorem le_lst {x r : ℝ} (hr : 0 < r) : r ≤ lst s x c ↔ ¬ Disjoint (Cts s c) (Icc r x) := by
  have h1 := (lst_cpt (s := s) (c := c) x).sSup_mem ⟨0, mem_insert _ _⟩
  constructor
  · intro h h2
    rcases h1 with h3 | h3
    · have : lst s x c = 0 := h3
      linarith
    · exact disjoint_left.1 h2 h3.1 ⟨h, h3.2.2⟩
  · intro h
    obtain ⟨a, h2, h3⟩ := not_disjoint_iff.1 h
    exact h3.1.trans (le_csSup (lst_cpt x).bddAbove (.inr ⟨h2, hr.le.trans h3.1, h3.2⟩))

theorem lst_nonneg (x : ℝ) : 0 ≤ lst s x c := le_csSup (lst_cpt x).bddAbove (mem_insert _ _)

theorem meas_lst (s : Side) (x : ℝ) : Measurable (lst s x) := by
  refine measurable_of_Ici fun r => ?_
  by_cases hr : 0 < r
  · have h : lst s x ⁻¹' Ici r = {c | Disjoint (Cts s c) (Icc r x)}ᶜ := by ext c; exact le_lst hr
    rw [h]; exact (meas_cts s isCompact_Icc).compl
  · have h : lst s x ⁻¹' Ici r = univ := eq_univ_of_forall fun c => (not_lt.1 hr).trans (lst_nonneg x)
    rw [h]; exact MeasurableSet.univ

theorem lst_dil {l : ℝ} (hl : 0 < l) : lst s l (c.map (dilation l)) = l * lst s 1 c := by
  unfold lst
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hl.le]
  congr 1
  ext a
  rw [mem_smul_set]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨0, mem_insert _ _, by simp⟩
    · have e : l * (a / l) = a := mul_div_cancel₀ _ hl.ne'
      exact ⟨a / l, .inr ⟨(cts_dil hl _).1 (e.symm ▸ h1), div_nonneg h2 hl.le, (div_le_one hl).2 h3⟩, e⟩
  · rintro ⟨b, rfl | ⟨h1, h2, h3⟩, rfl⟩
    · simp
    · exact .inr ⟨(cts_dil hl _).2 h1, mul_nonneg hl.le h2, by show l * b ≤ l; nlinarith⟩

/-- **The excursions do not start in a null set.** -/
theorem ae_open_off (hk : flowing k) (hw : w.ready) (hm : ∀ x ∈ w.marks, x = 0) (s : Side) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ c ∂chordal k w, ∀ a b : ℝ, 0 < a → a < b → a ∈ Cts s c → (∀ x ∈ Ioo a b, x ∉ Cts s c) → a ∉ N := by
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set μ := chordal k w with hμ
  set B : Set ℝ := toMeasurable volume N \ {0} with hB
  have hBm : MeasurableSet B := (measurableSet_toMeasurable _ _).diff (measurableSet_singleton _)
  have hB0 : volume B = 0 := measure_mono_null sdiff_subset ((measure_toMeasurable _).trans hN)
  have h1 : ∀ᵐ c ∂μ, ∀ᵐ x ∂(volume : Measure ℝ), x * lst s 1 c ∉ B := Eventually.of_forall fun c => by
    by_cases h : lst s 1 c = 0
    · exact Eventually.of_forall fun x hx => hx.2 (by simp [h])
    · refine ae_iff.2 ?_
      have h2 : {x : ℝ | ¬ x * lst s 1 c ∉ B} = (fun x => x * lst s 1 c) ⁻¹' B := by ext x; simp
      rw [h2, Real.volume_preimage_mul_right h, hB0, mul_zero]
  have hjm : MeasurableSet {p : Curve × ℝ | p.2 * lst s 1 p.1 ∉ B} :=
    ((measurable_snd.mul ((meas_lst s 1).comp measurable_fst)) hBm).compl
  have h3 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ c ∂μ, x * lst s 1 c ∉ B := (Measure.ae_ae_comm hjm).1 h1
  have h4 : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → ∀ᵐ c ∂μ, lst s x c ∉ B := by
    filter_upwards [h3] with x hx h0
    have h5 := law_dil hk hw hm h0 ((meas_lst s x) hBm)
    refine measure_eq_zero_iff_ae_notMem.1 (h5.symm.trans ?_)
    have h6 : {c : Curve | c.map (dilation x) ∈ lst s x ⁻¹' B} = {c | ¬ x * lst s 1 c ∉ B} := by
      ext c; show lst s x _ ∈ B ↔ _; rw [lst_dil h0]; simp
    rw [h6]; exact ae_iff.1 hx
  obtain ⟨X, hX1, hX2, hX3⟩ := (Measure.dense_of_ae h4).exists_countable_dense_subset
  have h7 : ∀ᵐ c ∂μ, ∀ x ∈ X, 0 < x → lst s x c ∉ B := (ae_ball_iff hX2).2 fun x hx => by
    by_cases h0 : 0 < x
    · filter_upwards [hX1 hx h0] with c h _ using h
    · exact Eventually.of_forall fun _ h => absurd h h0
  filter_upwards [h7] with c hc a b ha hab hac hgap haN
  obtain ⟨x, hxX, hx⟩ := hX3.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  have h8 : lst s x c = a := by
    refine le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) ((le_lst ha).2 (not_disjoint_iff.2 ⟨a, hac, le_rfl, hx.1.le⟩))
    rintro z (rfl | ⟨h1, h2⟩)
    · exact ha.le
    · by_contra hn
      exact hgap z ⟨not_le.1 hn, h2.2.trans_lt hx.2⟩ h1
  exact hc x hxX (ha.trans hx.1) (h8 ▸ ⟨subset_toMeasurable _ _ haN, ha.ne'⟩)

end IGBlueprint.Lib.N79_1Fed
