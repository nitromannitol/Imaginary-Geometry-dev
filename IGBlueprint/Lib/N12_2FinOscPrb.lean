import IGBlueprint.Lib.N12_2FinOscRec
import IGBlueprint.Lib.N12_2FinOscTv
import IGBlueprint.Lib.N12_2FinMix
import IGBlueprint.Lib.N12_2FinDom

/-!
# Node 12.2: most updates are good

`tame_ev`: a random chord is tame for a wide band. `good_ev`: the update of a chain is good with high probability.
`bad_set`: a small set of records, off which each record comes from a good update.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- The part of a curve between the two balls. -/
def core (r : ℝ) (c : Curve) : Curve := c.between (c.through (sBall (pt 0) r)ᶜ).finish (c.rev.through (sBall pole r)ᶜ).finish

theorem meas_core (r : ℝ) : Measurable (core r) := 
  N47_2FinLaw.meas_between measurable_id (N1_1.measurable_finish.comp (N2_9.measurable_through (isClosed_out _ _)))
    (N1_1.measurable_finish.comp ((N2_9.measurable_through (isClosed_out _ _)).comp N12_1Fin.measurable_rev))

theorem core_eq {c : Curve} (hc : Good c) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∃ a b, 0 < a ∧ a < b ∧ b < 1 ∧ (core r c).trace = c.run '' Icc a b ∧
    (∀ t, 0 ≤ t → t < a → c.run t ∈ sBall (pt 0) r) ∧ ∀ t, b < t → t ≤ 1 → c.run t ∈ sBall pole r := by
  have h0 : c.start ∈ sBall (pt 0) r := by
    rw [hc.2.1]; show sdist _ _ < r; rw [CurveBorel.sdist_self]; exact hr
  have h1 : c.finish ∈ sBall pole r := by
    rw [hc.2.2.1]; show sdist _ _ < r; rw [CurveBorel.sdist_self]; exact hr
  obtain ⟨a, b, a1, a2, a3, a4, a5, -, a6, a7⟩ := two_times hc.1 hr1 h0 h1
  refine ⟨a, b, a1, a2, a3, ?_, a6, a7⟩
  have ia : a ∈ I := ⟨a1.le, (a2.trans a3).le⟩
  have ib : b ∈ I := ⟨(a1.trans a2).le, a3.le⟩
  unfold core Curve.between
  rw [a4, a5, N1_1J.part_finish, N31_6.finish_rev, N1_1J.part_start, N15_1.firstTime_run hc.1 ia, N15_1.firstTime_run hc.1 ib,
    N15_1.trace_part _ a1.le a2.le a3.le]

theorem tame_core {c : Curve} (hc : Good c) {r H : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (h : (core r c).trace ⊆ band 0 |H|) : Tame r H c := by
  obtain ⟨a, b, a1, a2, a3, a4, a5, a6⟩ := core_eq hc hr hr1
  rw [a4] at h
  intro u hu v hv w hw huv hvw h1 h2
  refine h (mem_image_of_mem _ ⟨?_, ?_⟩)
  · by_contra h3; exact h1 (a5 u hu.1 (huv.trans_lt (not_le.1 h3)))
  · by_contra h3; exact h2 (a6 w ((not_le.1 h3).trans_le hvw) hw.2)

theorem Tame.mono {r H H' : ℝ} {c : Curve} (h0 : 0 < H) (h : H ≤ H') (ht : Tame r H c) : Tame r H' c :=
  fun u hu v hv w hw h1 h2 h3 h4 => N12_1Fin.band_mono h0 h (ht u hu v hv w hw h1 h2 h3 h4)

/-- **A random chord is tame** for a wide band. -/
theorem tame_ev {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → Curve} (hc : AEMeasurable c P)
    (hg : ∀ᵐ X ∂P, Good (c X)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ P {X | ¬ Tame r H (c X)} ≤ ENNReal.ofReal δ := by
  let E : ℕ → Set Curve := fun m => {c | (core r c).trace ⊆ band 0 |(m : ℝ) + 1|}
  have mE : ∀ m, MeasurableSet (E m) := fun m => (N10_3Fin.isClosed_sub (N10_9Fin.isClosed_band _ _)).measurableSet.preimage (meas_core r)
  have p1 : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  have mono : Monotone E := fun m m' h c hc => hc.trans (N12_1Fin.band_mono (p1 m) (by
    have : (m : ℝ) ≤ m' := Nat.cast_le.2 h
    linarith))
  have h1 : Tendsto (fun m => P (c ⁻¹' (E m)ᶜ)) atTop (𝓝 (P (⋂ m, c ⁻¹' (E m)ᶜ))) :=
    tendsto_measure_iInter_atTop (fun m => hc.nullMeasurableSet_preimage (mE m).compl)
      (fun m m' h => preimage_mono (compl_subset_compl.2 (mono h))) ⟨0, measure_ne_top _ _⟩
  have h2 : P (⋂ m, c ⁻¹' (E m)ᶜ) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hg] with X hX hn
    obtain ⟨a, b, a1, a2, a3, a4, -, -⟩ := core_eq hX hr hr1
    obtain ⟨c1, c2, c3⟩ := N12_1Fin.mid_compact hX a1 a3
    obtain ⟨H, hH, h3⟩ := N12_1Fin.exists_band c1 c2 c3
    obtain ⟨m, hm⟩ := exists_nat_ge H
    refine mem_iInter.1 hn m ?_
    show (core r (c X)).trace ⊆ _
    rw [a4]
    exact h3.trans (N12_1Fin.band_mono hH (by linarith))
  rw [h2] at h1
  obtain ⟨m, hm⟩ := ((tendsto_order.1 h1).2 _ (ENNReal.ofReal_pos.2 hδ)).exists
  refine ⟨m + 1, p1 m, le_trans (measure_mono_ae ?_) hm.le⟩
  filter_upwards [hg] with X hX hn
  exact fun h => hn (tame_core hX hr hr1 h)

/-- **Most updates are good.** -/
theorem good_ev (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) {P : Measure Chain} (hP : StripChain p k P) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ H : ℝ, 0 < H ∧ ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → P {X | ¬ GoodU p n H D (Sys.upd k p X)} ≤ ENNReal.ofReal δ := by
  have hPp := hP.1
  have hf := row_facts hk hp hw hP 0
  have mU := upd_aem hk hp hP
  have hr : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hr1 : (1 : ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h7 : 0 < δ / 7 := by positivity
  have ma : ∀ s i, ∃ H : ℝ, 0 < H ∧ P {X | ¬ Tame (1 / (n + 1)) H (walkArc (Sys.upd k p X).draws s i)} ≤ ENNReal.ofReal (δ / 7) := fun s i =>
    tame_ev (((meas_walkArc s i).comp (measurable_fst.comp measurable_snd)).comp_aemeasurable mU)
      (hf.mono fun X hX => ⟨(hX.1.2 s i).1, (hX.1.2 s i).2⟩) hr hr1 h7
  choose H₁ hH₁ h1 using ma
  obtain ⟨H₂, hH₂, h2⟩ := tame_ev (P := P) (c := fun X => (Sys.upd k p X).new) ((measurable_snd.comp measurable_snd).comp_aemeasurable mU)
    (hf.mono fun X hX => by
      have h3 : Middle (X.old 1) := by have := hX.2.2.1.1; rwa [zero_add] at this
      exact ⟨h3.2.1, h3.1⟩) hr hr1 h7
  have hu : ∀ e, ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → P {X | ¬ (Sys.upd k p X).draws.uninterrupted p e (D / 2)} ≤ ENNReal.ofReal (δ / 7) := fun e => by
    obtain ⟨C, c, D₀, hC, hc, -, h3⟩ := S.works e
    have h4 : Tendsto (fun D : ℝ => C * Real.exp (-c * D)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
      rw [mul_zero] at this
      refine this.congr fun D => ?_
      simp [neg_mul]
    obtain ⟨D₁, h5⟩ := eventually_atTop.1 ((tendsto_order.1 h4).2 _ h7)
    refine ⟨max D₀ D₁, fun D hD => ?_⟩
    have h6 := ((h3 D ((le_max_left _ _).trans hD) P hP).2 (0, 0)).2
    have h8 : P {X | BandTests.missing p k e S.L D (0, 0) X} ≤ ENNReal.ofReal (δ / 7) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal (h6.trans ?_)
      simpa using (h5 D ((le_max_right _ _).trans hD)).le
    refine le_trans (measure_mono_ae ?_) h8
    filter_upwards [hf] with X hX hn h9
    refine hn (hX.2.2.2 e (D / 2) ?_)
    simpa using h9
  choose D₁ h3 using hu
  set H := max (max (max (H₁ .left true) (H₁ .left false)) (max (H₁ .right true) (H₁ .right false))) H₂ with hH
  have g1 : ∀ s i, H₁ s i ≤ H := fun s i => by
    refine le_trans ?_ (le_max_left _ _)
    cases s <;> cases i
    exacts [(le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _)]
  refine ⟨H, hH₂.trans_le (le_max_right _ _), max (D₁ .bottom) (D₁ .top), fun D hD => ?_⟩
  let T : Side → Bool → Set Chain := fun s i => {X | ¬ Tame (1 / (n + 1)) (H₁ s i) (walkArc (Sys.upd k p X).draws s i)}
  let U : End → Set Chain := fun e => {X | ¬ (Sys.upd k p X).draws.uninterrupted p e (D / 2)}
  let V : Set Chain := {X | ¬ Tame (1 / (n + 1)) H₂ (Sys.upd k p X).new}
  have hsub : {X | ¬ GoodU p n H D (Sys.upd k p X)} ⊆
      (((T .left true ∪ T .left false) ∪ (T .right true ∪ T .right false)) ∪ V) ∪ (U .bottom ∪ U .top) := by
    intro X hX
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩, a6, a7⟩ := hn
    refine hX ⟨fun s i => ?_, Tame.mono hH₂ (le_max_right _ _) (not_not.1 a5), fun e => ?_⟩
    · refine Tame.mono (hH₁ s i) (g1 s i) ?_
      cases s <;> cases i
      exacts [not_not.1 a2, not_not.1 a1, not_not.1 a4, not_not.1 a3]
    · cases e
      exacts [not_not.1 a6, not_not.1 a7]
  have u1 := h3 .bottom D ((le_max_left _ _).trans hD)
  have u2 := h3 .top D ((le_max_right _ _).trans hD)
  set η := ENNReal.ofReal (δ / 7) with hη
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (((η + η) + (η + η)) + η) + (η + η) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))) ((measure_union_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))))) h2))
          ((measure_union_le _ _).trans (add_le_add u1 u2)))
    _ = ENNReal.ofReal δ := by
        rw [hη]
        simp only [← ENNReal.ofReal_add h7.le h7.le, ← ENNReal.ofReal_add (add_pos h7 h7).le (add_pos h7 h7).le]
        rw [← ENNReal.ofReal_add (by positivity) h7.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **A small set of records** off which each record comes from a good update. -/
theorem bad_set (hk : ordinary k) (hp : p.valid) (S : Sys k p) {P : Measure Chain} (hP : StripChain p k P) {C : Copy S.A} (hC : C.compatible)
    {D : ℝ} (hD : Adm S D) (G : Set Update) : ∃ B : Set Update, MeasurableSet B ∧ Ev S P D C B ≤ P {X | Sys.upd k p X ∉ G} ∧
      ∀ v ∉ B, ∃ u ∈ S.fit D C, u ∈ G ∧ S.obs D C u = v := by
  have hPp := hP.1
  have hH : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hN : Nonempty Chain := nonempty_of_isProbabilityMeasure P
  have mU := upd_aem hk hp hP
  have mo : AEMeasurable (fun X => S.obs D C (Sys.upd k p X)) P := (meas_obs S C D).comp_aemeasurable mU
  set N : Set Chain := {X | X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C} with hNd
  have nN : NullMeasurableSet N P := (past_null S hC hD hk hp hP).inter
    (mU.nullMeasurableSet_preimage ((ms S hC hD _ _).prod (os S hC hD)))
  obtain ⟨B, mB, h1, h2⟩ := rep_set (μ := P.restrict N) mo.measurable_mk
    ({X | Sys.upd k p X ∉ G} ∪ ({X | mo.mk _ X ≠ S.obs D C (Sys.upd k p X)} ∪ Nᶜ))
  have e0 : P {X | mo.mk _ X ≠ S.obs D C (Sys.upd k p X)} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (mo.ae_eq_mk.mono fun X hX h => h hX.symm)
  have e1 : P.restrict N Nᶜ = 0 := by
    rw [Measure.restrict_apply₀' nN, compl_inter_self, measure_empty]
  refine ⟨B, mB, ?_, fun v hv => ?_⟩
  · calc Ev S P D C B = P.restrict N (mo.mk _ ⁻¹' B) := by
          rw [Measure.restrict_apply (mo.measurable_mk mB)]
          refine measure_congr ?_
          filter_upwards [mo.ae_eq_mk] with X hX
          refine propext ?_
          show (X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C ∧ S.obs D C (Sys.upd k p X) ∈ B) ↔ (mo.mk _ X ∈ B ∧ X ∈ S.past D C ∧ Sys.upd k p X ∈ S.fit D C)
          rw [← hX]; tauto
      _ ≤ _ := h1
      _ ≤ P.restrict N {X | Sys.upd k p X ∉ G} + (P.restrict N {X | mo.mk _ X ≠ S.obs D C (Sys.upd k p X)} + P.restrict N Nᶜ) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ P {X | Sys.upd k p X ∉ G} + (0 + 0) :=
          add_le_add (Measure.restrict_apply_le _ _) (add_le_add ((Measure.restrict_apply_le _ _).trans e0.le) e1.le)
      _ = _ := by rw [add_zero, add_zero]
  · obtain ⟨X, hX, he⟩ := h2 v hv
    simp only [mem_union, not_or] at hX
    obtain ⟨a1, a2, a3⟩ := hX
    exact ⟨_, (not_not.1 a3).2, not_not.1 a1, (not_not.1 a2).symm.trans he⟩

end IGBlueprint.Lib.N12_2Fin.Osc
