import IGBlueprint.Lib.N27_3FinPairDef

/-!
# Node 27.3: codes of curves seen through a chart which depends on a parameter

`kode f D γ`: the code of the curve `γ` of the half-plane seen through the chart `f`, written with countably
many conditions on `f` and on `γ` separately. It is jointly measurable in the parameter of the chart and the
curve (`measurable_kode`), and it is the code of the image path if this path leaves `D` (`kode_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-- Rational points of the plane. -/
def rq (w : ℚ × ℚ) : ℂ := ⟨(w.1 : ℝ), (w.2 : ℝ)⟩

theorem exists_rq {O : Set ℂ} (hO : IsOpen O) (h : O.Nonempty) : ∃ w, rq w ∈ O := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨a, ha⟩ := exists_rat_near z.re (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨b, hb'⟩ := exists_rat_near z.im (show (0 : ℝ) < ε / 2 by positivity)
  refine ⟨(a, b), hb ?_⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [rq, Complex.sub_re, Complex.sub_im]
  linarith

/-- At the rational points of `B` the values are at least `1 / (j + 1)` inside `O`. -/
def Deep (f : ℂ → ℂ) (O B : Set ℂ) (j : ℕ) : Prop :=
  ∀ w : ℚ × ℚ, rq w ∈ B → 1 / ((j : ℝ) + 1) ≤ infDist (f (rq w)) Oᶜ

theorem Deep.at {f : ℂ → ℂ} {O B : Set ℂ} {j : ℕ} (h : Deep f O B j) (hB : IsOpen B) (hf : ContinuousOn f B)
    {w : ℂ} (hw : w ∈ B) : 1 / ((j : ℝ) + 1) ≤ infDist (f w) Oᶜ := by
  by_contra hlt
  have h1 : ContinuousAt (fun w => infDist (f w) Oᶜ) w :=
    (continuous_infDist_pt _).continuousAt.comp (hf.continuousAt (hB.mem_nhds hw))
  have h2 : ∀ᶠ v in 𝓝 w, infDist (f v) Oᶜ < 1 / ((j : ℝ) + 1) ∧ v ∈ B :=
    (h1.eventually (gt_mem_nhds (not_le.1 hlt))).and (hB.mem_nhds hw)
  obtain ⟨V, hV, hVo, hwV⟩ := _root_.eventually_nhds_iff.1 h2
  obtain ⟨q, hq⟩ := exists_rq hVo ⟨w, hwV⟩
  exact absurd (h q (hV _ hq).2) (not_le.2 (hV _ hq).1)

theorem mem_of_deep {O : Set ℂ} {z : ℂ} {j : ℕ} (h : 1 / ((j : ℝ) + 1) ≤ infDist z Oᶜ) : z ∈ O := by
  by_contra hz
  rw [infDist_zero_of_mem (show z ∈ Oᶜ from hz)] at h
  have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  linarith

/-- The curve reaches the ball `c` inside the region `F`. -/
def Seen (F : Rat3) (c : ℚ × ℚ × ℚ) : Set Curve :=
  {γ | ∃ t, γ.rep t ∈ pt '' rb c ∧ ∀ s ≤ t, γ.rep s ∈ pt '' points (Bq F)}

theorem meas_Seen (F : Rat3) (c : ℚ × ℚ × ℚ) : MeasurableSet (Seen F c) :=
  meas_seen (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (Bq F).isOpen)

/-- The code of a curve of the half-plane seen through the chart `f`. -/
def kode (f : ℂ → ℂ) (D : Set ℂ) (γ : Curve) : Cd := fun b =>
  ∃ (F : Rat3) (c : ℚ × ℚ × ℚ) (i j : ℕ), rb c ⊆ H ∧ Deep f D (points (Bq F) ∩ H) i ∧ Deep f (rb b) (rb c) j ∧
    γ ∈ Seen F c

theorem measurable_deep {S : Type} [MeasurableSpace S] {Φ : S → ℂ → ℂ} (hΦ : ∀ u, Measurable fun s => Φ s u)
    (O B : Set ℂ) (j : ℕ) : MeasurableSet {s | Deep (Φ s) O B j} := by
  have : {s | Deep (Φ s) O B j} = ⋂ w : ℚ × ℚ, {s | rq w ∈ B → 1 / ((j : ℝ) + 1) ≤ infDist (Φ s (rq w)) Oᶜ} := by
    ext s; simp [Deep]
  rw [this]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : rq w ∈ B
  · simp only [hw, true_imp_iff]
    exact measurableSet_le measurable_const ((continuous_infDist_pt _).measurable.comp (hΦ _))
  · simp only [hw, false_imp_iff]; exact MeasurableSet.univ

/-- **The code is jointly measurable in the chart and the curve.** -/
theorem measurable_kode {S G : Type} [MeasurableSpace S] [MeasurableSpace G] {Φ : S → ℂ → ℂ}
    (hΦ : ∀ u, Measurable fun s => Φ s u) (D : Set ℂ) {L : G → Curve} (hL : Measurable L) :
    Measurable fun w : S × G => kode (Φ w.1) D (L w.2) := by
  refine measurable_pi_iff.2 fun b => measurableSet_setOfPred.1 ?_
  have : {w : S × G | kode (Φ w.1) D (L w.2) b} = ⋃ (F : Rat3) (c : ℚ × ℚ × ℚ) (i : ℕ) (j : ℕ),
      ({_w : S × G | rb c ⊆ H} ∩ (Prod.fst ⁻¹' {s | Deep (Φ s) D (points (Bq F) ∩ H) i} ∩
        (Prod.fst ⁻¹' {s | Deep (Φ s) (rb b) (rb c) j} ∩ Prod.snd ⁻¹' (L ⁻¹' Seen F c)))) := by
    ext w; simp [kode]
  rw [this]
  exact .iUnion fun F => .iUnion fun c => .iUnion fun i => .iUnion fun j => (MeasurableSet.const _).inter
    ((measurable_fst (measurable_deep hΦ _ _ _)).inter ((measurable_fst (measurable_deep hΦ _ _ _)).inter
      (measurable_snd (hL (meas_Seen F c)))))

theorem exists_level {L O : Set ℂ} (hL : IsCompact L) (hO : IsOpen O) (h : L ⊆ O) (hne : Oᶜ.Nonempty) :
    ∃ j : ℕ, ∀ z ∈ L, 1 / ((j : ℝ) + 1) < infDist z Oᶜ := by
  rcases L.eq_empty_or_nonempty with rfl | hL0
  · exact ⟨0, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hL.exists_isMinOn hL0 (continuous_infDist_pt Oᶜ).continuousOn
  have h0 : 0 < infDist z₀ Oᶜ := by
    refine (hO.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h1 => h1 (h hz₀)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt h0
  exact ⟨j, fun z hz => hj.trans_le (hmin hz)⟩

/-- **The code of the image path.** -/
theorem kode_eq {f : ℂ → ℂ} (hf : ContinuousOn f H) {x : ℝ} {w₀ : ℂ} (h0 : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 w₀))
    {D : Set ℂ} (hD : IsOpen D) (hw : w₀ ∈ D) {γ : Curve} {S : ℝ} (hS : S ∈ Ioo (0 : ℝ) 1)
    (h1 : γ.run 0 = pt x) (hup : ∀ t ∈ Ioc 0 S, value (γ.run t) ∈ H) (hout : f (value (γ.run S)) ∉ D) :
    kode f D γ = cod (fun u => if u ≤ 0 then w₀ else f (value (γ.run u))) 0 D := by
  set p : ℝ → ℂ := fun u => if u ≤ 0 then w₀ else f (value (γ.run u)) with hp
  have hDc : Dᶜ.Nonempty := ⟨_, hout⟩
  have hpt : ∀ t ∈ Icc 0 S, γ.run t = pt (value (γ.run t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h1]; rfl
    · have h2 := hup t ⟨h, ht.2⟩
      induction hr : γ.run t using OnePoint.rec with
      | infty => rw [hr] at h2; exact absurd h2 (lt_irrefl (0 : ℝ))
      | coe z => rfl
  have h1' : value (γ.run 0) = x := by rw [h1]; rfl
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∀ h : t ∈ unitInterval, γ.rep ⟨t, h⟩ = γ.run t := fun t ht h => by
    unfold Curve.run; rw [dite_eq_left h]
  have hcv : ContinuousOn (fun t => value (γ.run t)) (Icc 0 S) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run γ).continuousOn (s := Icc 0 S)).congr fun t ht => (hpt t ht).symm
  -- the path is continuous up to the root
  have hcp : ContinuousOn p (Icc 0 S) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hp0 : p 0 = w₀ := by simp [hp]
      show Tendsto p _ _
      rw [hp0, ← Ioc_insert_left hS.1.le, nhdsWithin_insert, tendsto_sup]
      refine ⟨by rw [← hp0]; exact tendsto_pure_nhds p 0, ?_⟩
      have h2 : Tendsto (fun t => value (γ.run t)) (𝓝[Ioc 0 S] 0) (𝓝[H] (x : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · rw [← h1']; exact (hcv 0 ⟨le_rfl, hS.1.le⟩).mono Ioc_subset_Icc_self
        · filter_upwards [self_mem_nhdsWithin] with t ht using hup t ht
      refine (h0.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      show _ = ite _ _ _
      rw [ite_eq_right (not_le.2 ht.1)]; rfl
    · have h2 : ContinuousWithinAt (fun t => f (value (γ.run t))) (Icc 0 S) t := by
        refine ContinuousAt.comp_continuousWithinAt (f := fun t => value (γ.run t))
          (hf.continuousAt (QuantumZipper.isOpen_H.mem_nhds (hup t ⟨h, ht.2⟩))) (hcv t ht)
      refine h2.congr_of_eventuallyEq ?_ (by show ite _ _ _ = _; rw [ite_eq_right (not_le.2 h)])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu
      show ite _ _ _ = _
      rw [ite_eq_right (not_le.2 hu)]
  have hpS : p S ∉ D := by show ite _ _ _ ∉ D; rwa [ite_eq_right (not_le.2 hS.1)]
  have hp0 : p 0 = w₀ := by simp [hp]
  have hpu : ∀ {u : ℝ}, 0 < u → p u = f (value (γ.run u)) := fun hu => by
    show ite _ _ _ = _; rw [ite_eq_right (not_le.2 hu)]
  funext b
  refine propext ⟨?_, ?_⟩
  · rintro ⟨F, c, i, j, hc, hd1, hd2, ⟨t, ht⟩, ⟨z, hz, hzt⟩, hs⟩
    rw [hrun t ht ht] at hzt
    have hs' : ∀ s ∈ Icc 0 t, ∃ y ∈ points (Bq F), pt y = γ.run s := fun s hs1 => by
      have hs2 : s ∈ unitInterval := ⟨hs1.1, hs1.2.trans ht.2⟩
      have := hs ⟨s, hs2⟩ hs1.2
      rwa [hrun s hs2 hs2] at this
    have hin : ∀ s ∈ Icc 0 t, 0 < s → s ≤ S → p s ∈ D := fun s h2 h3 h4 => by
      obtain ⟨y, hy, he⟩ := hs' s h2
      have h5 : value (γ.run s) = y := by rw [← he]; rfl
      rw [hpu h3, h5]
      refine mem_of_deep (hd1.at ((Bq F).isOpen.inter QuantumZipper.isOpen_H) (hf.mono inter_subset_right)
        ⟨hy, ?_⟩)
      rw [← h5]; exact hup s ⟨h3, h4⟩
    have htS : t < S := by
      by_contra h2
      exact hpS (hin S ⟨hS.1.le, not_lt.1 h2⟩ hS.1 le_rfl)
    have hvt : value (γ.run t) = z := by rw [← hzt]; rfl
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · exfalso
        rw [← h, h1'] at hvt
        have : (0 : ℝ) < z.im := hc hz
        rw [← hvt] at this; simp at this
      · exact h
    refine ⟨t, ht.1, ?_, fun s hs1 => ?_⟩
    · rw [hpu ht0, hvt]
      exact mem_of_deep (hd2.at isOpen_ball (hf.mono hc) hz)
    · rcases eq_or_lt_of_le hs1.1 with h | h
      · rw [← h, hp0]; exact hw
      · exact hin s hs1 h (hs1.2.trans htS.le)
  · rintro ⟨t₁, ht₁, hb₁, hin₁⟩
    have htS₁ : t₁ < S := by
      by_contra h2
      exact hpS (hin₁ S ⟨hS.1.le, not_lt.1 h2⟩)
    -- a positive time
    obtain ⟨t, ht0, htS, hb, hin⟩ : ∃ t, 0 < t ∧ t < S ∧ p t ∈ rb b ∧ ∀ s ∈ Icc 0 t, p s ∈ D := by
      rcases eq_or_lt_of_le ht₁ with h | h
      · subst h
        have h2 : ∀ᶠ s in 𝓝[Icc 0 S] 0, p s ∈ rb b ∩ D :=
          (hcp 0 ⟨le_rfl, hS.1.le⟩) ((isOpen_ball.inter hD).mem_nhds ⟨hb₁, by rw [hp0]; exact hw⟩)
        obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
        have hm : 0 < min (ε / 2) (S / 2) := lt_min (by positivity) (by linarith [hS.1])
        have h4 : ∀ s ∈ Icc 0 (min (ε / 2) (S / 2)), p s ∈ rb b ∩ D := fun s hs => h3 ⟨by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2.trans (min_le_left _ _)], hs.1, by linarith [hs.2.trans (min_le_right _ _), hS.1]⟩
        exact ⟨_, hm, by linarith [min_le_right (ε / 2) (S / 2), hS.1], (h4 _ ⟨hm.le, le_rfl⟩).1, fun s hs => (h4 s hs).2⟩
      · exact ⟨t₁, h, htS₁, hb₁, hin₁⟩
    have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc le_rfl htS.le
    obtain ⟨i, hi⟩ := exists_level (isCompact_Icc.image_of_continuousOn (hcp.mono hsub)) hD
      (by rintro _ ⟨s, hs, rfl⟩; exact hin s hs) hDc
    -- the part of the half-plane where the chart is deep in the region
    set A : Set ℂ := H ∩ (fun w => infDist (f w) Dᶜ) ⁻¹' Ioi (1 / ((i : ℝ) + 1)) with hA
    have hAo : IsOpen A := ((continuous_infDist_pt _).comp_continuousOn hf).isOpen_inter_preimage
      QuantumZipper.isOpen_H isOpen_Ioi
    have hw0 : 1 / ((i : ℝ) + 1) < infDist w₀ Dᶜ := by
      rw [← hp0]; exact hi _ ⟨0, ⟨le_rfl, ht0.le⟩, rfl⟩
    obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ A := by
      have h3 := ((continuous_infDist_pt Dᶜ).tendsto w₀).comp h0 (Ioi_mem_nhds hw0)
      obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
      exact ⟨ε, hε, fun w hw => ⟨hw.2, h4 hw⟩⟩
    obtain ⟨F, hF1, hF2⟩ := exists_Bq (isCompact_Icc.image_of_continuousOn (hcv.mono hsub))
      (hAo.union isOpen_ball) (O := A ∪ ball (x : ℂ) ε) (by
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with h | h
        · right; show value (γ.run s) ∈ _; rw [← h, h1']; exact mem_ball_self hε
        · left
          refine ⟨hup s ⟨h, hs.2.trans htS.le⟩, ?_⟩
          have := hi _ ⟨s, hs, rfl⟩
          rwa [hpu h] at this)
    have hbc : (rb b)ᶜ.Nonempty := by
      by_contra h3
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h3
      exact NormedSpace.unbounded_univ ℝ ℂ (h3 ▸ isBounded_ball)
    have hbt := hb
    rw [hpu ht0] at hbt
    obtain ⟨j, hj⟩ := exists_level (isCompact_singleton (x := f (value (γ.run t)))) isOpen_ball
      (singleton_subset_iff.2 hbt) hbc
    set A₂ : Set ℂ := H ∩ (fun w => infDist (f w) (rb b)ᶜ) ⁻¹' Ioi (1 / ((j : ℝ) + 1)) with hA₂
    have hA₂o : IsOpen A₂ := ((continuous_infDist_pt _).comp_continuousOn hf).isOpen_inter_preimage
      QuantumZipper.isOpen_H isOpen_Ioi
    obtain ⟨c, hc1, hc2⟩ := exists_rb hA₂o (z := value (γ.run t)) ⟨hup t ⟨ht0, htS.le⟩, hj _ rfl⟩
    have hc2' : rb c ⊆ A₂ := subset_closure.trans hc2
    refine ⟨F, c, i, j, fun w hw => (hc2' hw).1, fun w hw => ?_, fun w hw => ?_, ⟨t, ht0.le, (htS.trans hS.2).le⟩,
      ?_, fun s hs => ?_⟩
    · rcases hF2 (subset_closure hw.1) with h3 | h3
      · exact h3.2.le
      · exact (h2 ⟨h3, hw.2⟩).2.le
    · exact (hc2' hw).2.le
    · have ht1 : t ∈ unitInterval := ⟨ht0.le, (htS.trans hS.2).le⟩
      have h3 : γ.rep ⟨t, ht1⟩ = γ.run t := hrun t ht1 ht1
      show γ.rep ⟨t, ht1⟩ ∈ _
      rw [h3, hpt t ⟨ht0.le, htS.le⟩]
      exact ⟨_, hc1, rfl⟩
    · have hs1 : (s : ℝ) ∈ Icc 0 t := ⟨s.2.1, hs⟩
      have h3 : γ.rep s = γ.run s := hrun s s.2 s.2
      rw [h3, hpt s (hsub hs1)]
      exact ⟨_, hF1 ⟨s, hs1, rfl⟩, rfl⟩

end IGBlueprint.Lib.N27_3Fin
