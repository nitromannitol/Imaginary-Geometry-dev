import IGBlueprint.Lib.N1_1Time
import InteractingSLE.Spec.Sec7.PocketWordLife
import InteractingSLE.Spec.Sec5.TwoMarkFreeze11Mart
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import InteractingSLE.Frozen.Spec.IsContLocalMartingaleBefore

/-! # Node 29.4: optional stopping for conditional means and local martingales

The filtration used is the null augmentation of the given right-continuous filtration.
`expect_local` and `expect_cond` say that the expectation of the process at a stopping time in the
bounded range does not depend on the stopping time. `mart_of_fair` turns this into the martingale
property along any nondecreasing family of stopping times. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}

/-- A finite stopping time. -/
abbrev ST (𝓗 : Filtration ℝ≥0 mΩ) (θ : Ω → ℝ≥0) : Prop :=
  IsStoppingTime 𝓗 fun ω => (θ ω : WithTop ℝ≥0)

theorem stopped_eq (X : ℝ≥0 → Ω → ℝ) (θ : Ω → ℝ≥0) :
    stoppedValue X (fun ω => (θ ω : WithTop ℝ≥0)) = fun ω => X (θ ω) ω := by
  funext ω
  simp only [stoppedValue]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- Measurable functions that agree almost surely with an `F_t`-measurable one. -/
theorem measurable_of_ae {β : Type*} [MeasurableSpace β] {t : ℝ≥0} {f g : Ω → β}
    (hf : Measurable f) (hg : Measurable[F t] g) (h : f =ᵐ[P] g) :
    Measurable[nullAugmented F P t] f := fun B hB => by
  refine Coupling.measurableSet_nullAugmented_of_ae_eq (hf hB) (hg hB) ?_
  filter_upwards [h] with ω hω
  exact propext (by simp only [mem_preimage, hω])

theorem expect_local [IsProbabilityMeasure P] {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContLocalMartingaleBefore F P ζ X) {θ : Ω → ℝ≥0} (hθ : ST (nullAugmented F P) θ)
    (hlt : ∀ᵐ ω ∂P, (θ ω : WithTop ℝ≥0) < ζ ω) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ s ≤ θ ω, |X s ω| ≤ C) :
    ∫ ω, X (θ ω) ω ∂P = ∫ ω, X 0 ω ∂P := by
  classical
  obtain ⟨hc, σ, hσ, hσζ, hex, hm⟩ := hX
  -- a measurable full set of good paths
  have hgood : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) {t | (t : WithTop ℝ≥0) < ζ ω} := hc
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hG : ∀ ω ∉ N, ContinuousOn (fun t => X t ω) {t | (t : WithTop ℝ≥0) < ζ ω} := fun ω hω => by
    by_contra h; exact hω (hNsub h)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hN0
  set Y : ℕ → ℝ≥0 → Ω → ℝ := fun n =>
    stoppedProcess (fun t => {ω | 0 < σ n ω}.indicator (X t)) (σ n) with hY
  set Y' : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => if ω ∈ N then 0 else Y n t ω with hY'
  have hval : ∀ n (t : ℝ≥0) ω, (t : WithTop ℝ≥0) ≤ σ n ω → 0 < σ n ω → Y n t ω = X t ω := by
    intro n t ω h1 h2
    simp only [hY, stoppedProcess_eq_of_le h1]
    exact indicator_of_mem (show ω ∈ {ω | 0 < σ n ω} from h2) _
  have hYm : ∀ n, Martingale (Y' n) (nullAugmented F P) P := fun n => by
    have h1 := Sec5.TwoMark.Freeze11.martingale_nullAugmented (hm n)
    have hNt : ∀ t, MeasurableSet[nullAugmented F P t] N := fun t =>
      measurableSet_nullAugmented_of_null hNm hN0 t
    refine ⟨fun t => (Measurable.ite (hNt t) measurable_const (h1.1 t).measurable).stronglyMeasurable,
      fun s t hst => ?_⟩
    have e : ∀ t, Y' n t =ᵐ[P] Y n t := fun t => by
      filter_upwards [hNae] with ω hω
      simp only [hY', hω, if_false]
    exact ((condExp_congr_ae (e t)).trans (h1.2 s t hst)).trans (e s).symm
  have hYc : ∀ n ω t, ContinuousWithinAt (fun t => Y' n t ω) (Ici t) t := by
    intro n ω t
    refine Continuous.continuousWithinAt ?_
    by_cases hω : ω ∈ N
    · simp only [hY', hω, if_true]; exact continuous_const
    simp only [hY', hω, if_false]
    rcases hσζ n ω with h | h
    · have : (fun t => Y n t ω) = fun _ => 0 := by
        funext t
        simp only [hY, stoppedProcess]
        exact indicator_of_notMem (by simp [h]) _
      rw [this]; exact continuous_const
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
      rcases eq_or_ne r 0 with h0 | h0
      · have : (fun t => Y n t ω) = fun _ => 0 := by
          funext t
          simp only [hY, stoppedProcess]
          exact indicator_of_notMem (by simp [← hr, h0]) _
        rw [this]; exact continuous_const
      have hpos : 0 < σ n ω := by
        rw [← hr]; exact_mod_cast pos_iff_ne_zero.2 h0
      have : (fun t => Y n t ω) = fun t => X (min t r) ω := by
        funext t
        simp only [hY, stoppedProcess, ← hr, ← WithTop.coe_min]
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        exact indicator_of_mem (show ω ∈ {ω | 0 < σ n ω} from hpos) _
      rw [this]
      refine (hG ω hω).comp_continuous (continuous_id.min continuous_const) fun t => ?_
      refine lt_of_le_of_lt ?_ h
      rw [← hr]
      exact_mod_cast min_le_right t r
  have key : ∀ n : ℕ, ∫ ω, Y' n (min (θ ω) n) ω ∂P = ∫ ω, Y' n 0 ω ∂P := by
    intro n
    have hθn : ST (nullAugmented F P) fun ω => min (θ ω) n := by
      have := hθ.min_const n
      convert this using 2 with ω
      exact WithTop.coe_min _ _
    have h0 : ST (nullAugmented F P) fun _ => (0 : ℝ≥0) := isStoppingTime_const _ 0
    have := setIntegral_stoppedValue_eq_of_rightContinuous (hYm n) (hYc n) h0 hθn
      (fun ω => WithTop.coe_le_coe.2 bot_le) (T := n)
      (fun ω => by exact_mod_cast min_le_right _ _) (A := univ) MeasurableSet.univ
    rw [stopped_eq, stopped_eq] at this
    simpa using this.symm
  have hYb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ s ≤ θ ω, |Y' n s ω| ≤ |C| := fun n => by
    filter_upwards [hb] with ω h s hs
    by_cases hω : ω ∈ N
    · simp only [hY', hω, if_true, abs_zero]; exact abs_nonneg _
    simp only [hY', hω, if_false, hY, stoppedProcess]
    by_cases h2 : ω ∈ {ω | 0 < σ n ω}
    · rw [indicator_of_mem h2]
      refine (h _ (le_trans ?_ hs)).trans (le_abs_self C)
      have : ((min (s : WithTop ℝ≥0) (σ n ω)).untopA : WithTop ℝ≥0) ≤ s := by
        rw [WithTop.untopA_eq_untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)),
          WithTop.coe_untop]
        exact min_le_left _ _
      exact_mod_cast this
    · rw [indicator_of_notMem h2, abs_zero]; exact abs_nonneg _
  have hprog : ∀ n, IsStronglyProgressive (nullAugmented F P) (Y' n) := fun n =>
    isStronglyProgressive_of_rightContinuous (hYm n).1 (hYc n)
  have l1 : Tendsto (fun n : ℕ => ∫ ω, Y' n (min (θ ω) n) ω ∂P) atTop (𝓝 (∫ ω, X (θ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |C|) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · have hθn : ST (nullAugmented F P) fun ω => min (θ ω) n := by
        have := hθ.min_const n
        convert this using 2 with ω
        exact WithTop.coe_min _ _
      have := (measurable_stoppedValue (hprog n) hθn).mono hθn.measurableSpace_le le_rfl
      rw [stopped_eq] at this
      exact this.aestronglyMeasurable
    · filter_upwards [hYb n] with ω h
      exact h _ (min_le_left _ _)
    · filter_upwards [hex, hlt, hNae] with ω h1 h2 h3
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (θ ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 (θ ω) h2, eventually_ge_atTop n₀] with n h4 h5
      have h6 : min (θ ω) (n : ℝ≥0) = θ ω := min_eq_left (hn₀.trans (by exact_mod_cast h5))
      simp only [hY', h3, if_false, h6]
      exact (hval n _ ω h4.le (lt_of_le_of_lt bot_le h4)).symm
  have l2 : Tendsto (fun n : ℕ => ∫ ω, Y' n 0 ω ∂P) atTop (𝓝 (∫ ω, X 0 ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |C|)
      (fun n => ((hYm n).integrable 0).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hYb n] with ω h
      exact h _ bot_le
    · filter_upwards [hex, hlt, hNae] with ω h1 h2 h3
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 (θ ω) h2] with n h4
      simp only [hY', h3, if_false]
      exact (hval n _ ω bot_le (lt_of_le_of_lt bot_le h4)).symm
  exact tendsto_nhds_unique l1 (by simpa only [key] using l2)

/-- **Optional stopping for conditional expectations.** -/
theorem expect_cond [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Integrable ξ P) {X : ℝ≥0 → Ω → ℝ}
    {σ θ : Ω → ℝ≥0} (hσ : ST (nullAugmented F P) σ) (hθ : ST (nullAugmented F P) θ)
    (h : ∀ t, ∀ᵐ ω ∂P, t < σ ω → X t ω = condExp (F t) P ξ ω) (hlt : ∀ᵐ ω ∂P, θ ω < σ ω)
    (hc : ∀ᵐ ω ∂P, ∀ t < σ ω, ContinuousWithinAt (X · ω) (Ici t) t) {C : ℝ}
    (hb : ∀ᵐ ω ∂P, ∀ t < σ ω, |X t ω| ≤ C) :
    ∫ ω, X (θ ω) ω ∂P = ∫ ω, ξ ω ∂P := by
  classical
  set g : ℕ → ℕ → ℝ≥0 := fun k j => ((j : ℝ≥0) + 1) / 2 ^ k with hg
  have hup : ∀ k ω, dyadicUp k (θ ω) = g k ⌊(2 : ℝ≥0) ^ k * θ ω⌋₊ := fun k ω => by simp [dyadicUp, hg]
  set A : ℕ → ℕ → Set Ω := fun k j => {ω | ⌊(2 : ℝ≥0) ^ k * θ ω⌋₊ = j ∧ g k j < σ ω} with hA
  set E : ℕ → Set Ω := fun k => {ω | dyadicUp k (θ ω) < σ ω} with hE
  have hAm : ∀ k j, MeasurableSet[nullAugmented F P (g k j)] (A k j) := by
    intro k j
    have h2 : (0 : ℝ≥0) < 2 ^ k := by positivity
    have e : A k j = ({ω | (θ ω : WithTop ℝ≥0) < (g k j : ℝ≥0)} \
        {ω | (θ ω : WithTop ℝ≥0) < ((j : ℝ≥0) / 2 ^ k : ℝ≥0)}) ∩
        {ω | (σ ω : WithTop ℝ≥0) ≤ (g k j : ℝ≥0)}ᶜ := by
      ext ω
      simp only [hA, mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, WithTop.coe_lt_coe,
        WithTop.coe_le_coe, not_lt, not_le]
      refine and_congr ?_ Iff.rfl
      rw [Nat.floor_eq_iff bot_le, and_comm, hg]
      refine and_congr ?_ ?_
      · rw [lt_div_iff₀ h2, mul_comm]
      · rw [div_le_iff₀ h2, mul_comm]
    rw [e]
    refine ((hθ.measurableSet_lt _).diff ((nullAugmented F P).mono ?_ _ (hθ.measurableSet_lt _))).inter
      (hσ.measurableSet_le _).compl
    simp only [hg]; gcongr; exact le_self_add
  have hEA : ∀ k, E k = ⋃ j, A k j := by
    intro k; ext ω
    simp only [hE, hA, mem_ofPred_eq, mem_iUnion, hup]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, h1, h2⟩ => by rw [h1]; exact h2⟩
  have hAd : ∀ k, Pairwise (Function.onFun Disjoint (A k)) := by
    intro k i j hij
    refine Set.disjoint_left.2 fun ω h1 h2 => hij (h1.1.symm.trans h2.1)
  have hAm' : ∀ k j, MeasurableSet (A k j) := fun k j => (nullAugmented F P).le _ _ (hAm k j)
  have hEm : ∀ k, MeasurableSet (E k) := fun k => by
    rw [hEA]; exact MeasurableSet.iUnion (hAm' k)
  have hae : ∀ᵐ ω ∂P, ∀ k j, g k j < σ ω → X (g k j) ω = condExp (F (g k j)) P ξ ω :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => h (g k j)
  have hXA : ∀ k j, ∀ᵐ ω ∂P, ω ∈ A k j →
      X (dyadicUp k (θ ω)) ω = condExp (F (g k j)) P ξ ω := fun k j => by
    filter_upwards [hae] with ω h1 h2
    rw [hup, h2.1]; exact h1 k j h2.2
  have hmeas : ∀ k, AEStronglyMeasurable (fun ω => X (dyadicUp k (θ ω)) ω) (P.restrict (E k)) := by
    intro k
    rw [hEA, aestronglyMeasurable_iUnion_iff]
    intro j
    refine ((stronglyMeasurable_condExp (m := F (g k j)) (μ := P) (f := ξ)).mono
      (F.le _)).aestronglyMeasurable.congr ?_
    exact ((ae_restrict_iff' (hAm' k j)).2 (hXA k j)).mono fun ω h => h.symm
  have hbE : ∀ k, ∀ᵐ ω ∂P.restrict (E k), ‖X (dyadicUp k (θ ω)) ω‖ ≤ |C| := fun k => by
    rw [ae_restrict_iff' (hEm k)]
    filter_upwards [hb] with ω h1 h2
    exact (h1 _ h2).trans (le_abs_self C)
  have key : ∀ k, ∫ ω in E k, X (dyadicUp k (θ ω)) ω ∂P = ∫ ω in E k, ξ ω ∂P := by
    intro k
    have hint : IntegrableOn (fun ω => X (dyadicUp k (θ ω)) ω) (E k) P :=
      Integrable.of_bound (hmeas k) |C| (hbE k)
    rw [hEA] at hint ⊢
    rw [integral_iUnion (hAm' k) (hAd k) hint, integral_iUnion (hAm' k) (hAd k) hξ.integrableOn]
    congr 1; funext j
    rw [setIntegral_congr_ae (hAm' k j) (hXA k j)]
    obtain ⟨A', hA', hAA'⟩ := exists_ae_eq_of_measurableSet_nullAugmented (hAm k j)
    rw [setIntegral_congr_set hAA', setIntegral_congr_set hAA', setIntegral_condExp (F.le _) hξ hA']
  have hev : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ E k := by
    filter_upwards [hlt] with ω h1
    exact ((tendsto_nhdsWithin_iff.1 (tendsto_dyadicUp (θ ω))).1).eventually_lt_const h1
  have l1 : Tendsto (fun k => ∫ ω in E k, X (dyadicUp k (θ ω)) ω ∂P) atTop
      (𝓝 (∫ ω, X (θ ω) ω ∂P)) := by
    simp_rw [← integral_indicator (hEm _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => |C|) (fun k => ?_)
      (integrable_const _) (fun k => ?_) ?_
    · exact (aestronglyMeasurable_indicator_iff (hEm k)).2 (hmeas k)
    · filter_upwards [hb] with ω h1
      by_cases h2 : ω ∈ E k
      · rw [indicator_of_mem h2]; exact (h1 _ h2).trans (le_abs_self C)
      · rw [indicator_of_notMem h2, norm_zero]; exact abs_nonneg _
    · filter_upwards [hev, hlt, hc] with ω h1 h2 h3
      refine (tendsto_comp_dyadicUp (h3 _ h2)).congr' ?_
      filter_upwards [h1] with k hk
      rw [indicator_of_mem hk]
  have l2 : Tendsto (fun k => ∫ ω in E k, ξ ω ∂P) atTop (𝓝 (∫ ω, ξ ω ∂P)) := by
    simp_rw [← integral_indicator (hEm _)]
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖ξ ω‖) (fun k => ?_)
      hξ.norm (fun k => ?_) ?_
    · exact (hξ.indicator (hEm k)).aestronglyMeasurable
    · exact Eventually.of_forall fun ω => norm_indicator_le_norm_self _ _
    · filter_upwards [hev] with ω h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with k hk
      rw [indicator_of_mem hk]
  exact tendsto_nhds_unique l1 (by simpa only [key] using l2)

/-- **From expectations at stopping times to martingales** along a family of stopping times. -/
theorem mart_of_fair [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable[𝓗 t] (X t)) (hXc : ∀ ω, Continuous (X · ω)) {σ : Ω → ℝ≥0}
    (hσ : ST 𝓗 σ) {C : ℝ} (hb : ∀ ω, ∀ t ≤ σ ω, |X t ω| ≤ C) {c₀ : ℝ}
    (fair : ∀ θ : Ω → ℝ≥0, ST 𝓗 θ → (∀ ω, θ ω ≤ σ ω) → ∫ ω, X (θ ω) ω ∂P = c₀)
    {ρ : ℝ≥0 → Ω → ℝ≥0} (hρ : ∀ u, ST 𝓗 (ρ u)) (hmono : ∀ ω, Monotone fun u => ρ u ω) :
    Martingale (fun u ω => X (min (ρ u ω) (σ ω)) ω) (N1_1.tcFilt hρ hmono) P := by
  classical
  have hprog : IsStronglyProgressive 𝓗 X := isStronglyProgressive_of_rightContinuous
    (fun t => (hXm t).stronglyMeasurable) fun ω t => (hXc ω).continuousWithinAt
  have hmin : ∀ u, ST 𝓗 fun ω => min (ρ u ω) (σ ω) := fun u => by
    have := (hρ u).min hσ
    convert this using 2 with ω
    exact WithTop.coe_min _ _
  have hX1 : ∀ u, Measurable[(hmin u).measurableSpace] fun ω => X (min (ρ u ω) (σ ω)) ω := fun u => by
    have := measurable_stoppedValue hprog (hmin u)
    rwa [stopped_eq] at this
  have hX2 : ∀ θ : Ω → ℝ≥0, ST 𝓗 θ → (∀ ω, θ ω ≤ σ ω) → Integrable (fun ω => X (θ ω) ω) P := by
    intro θ hθ hle
    have := (measurable_stoppedValue hprog hθ).mono hθ.measurableSpace_le le_rfl
    rw [stopped_eq] at this
    exact Integrable.of_bound this.aestronglyMeasurable C
      (Eventually.of_forall fun ω => hb ω _ (hle ω))
  have hle1 : ∀ u, (hmin u).measurableSpace ≤ (hρ u).measurableSpace := fun u =>
    (hmin u).measurableSpace_mono (hρ u) fun ω => WithTop.coe_le_coe.2 (min_le_left _ _)
  refine ⟨fun u => ((hX1 u).mono (hle1 u) le_rfl).stronglyMeasurable, fun s t hst => ?_⟩
  have hint := fun u => hX2 _ (hmin u) fun ω => min_le_right _ _
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((hρ s).measurableSpace_le) (hint t)
    (fun A _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    ((hX1 s).mono (hle1 s) le_rfl).aestronglyMeasurable).symm
  -- the part of `A` on which the stop has not yet happened
  set B : Set Ω := A ∩ {ω | (ρ s ω : WithTop ℝ≥0) ≤ σ ω} with hB
  have hBm : MeasurableSet[(hmin s).measurableSpace] B := by
    have := (hρ s).measurableSet_inter_le hσ A hA
    exact this
  have hBmΩ : MeasurableSet B := (hmin s).measurableSpace_le _ hBm
  have hAmΩ : MeasurableSet A := (hρ s).measurableSpace_le _ hA
  have hBt : MeasurableSet[(hmin t).measurableSpace] B := (hmin s).measurableSpace_mono (hmin t)
    (fun ω => WithTop.coe_le_coe.2 (min_le_min_right _ (hmono ω hst))) _ hBm
  have hθ : ST 𝓗 fun ω => if ω ∈ B then min (ρ s ω) (σ ω) else min (ρ t ω) (σ ω) := by
    intro r
    have e : {ω | ((if ω ∈ B then min (ρ s ω) (σ ω) else min (ρ t ω) (σ ω) : ℝ≥0) : WithTop ℝ≥0) ≤ r} =
        (B ∩ {ω | ((min (ρ s ω) (σ ω) : ℝ≥0) : WithTop ℝ≥0) ≤ r}) ∪
          (Bᶜ ∩ {ω | ((min (ρ t ω) (σ ω) : ℝ≥0) : WithTop ℝ≥0) ≤ r}) := by
      ext ω
      show ((if ω ∈ B then min (ρ s ω) (σ ω) else min (ρ t ω) (σ ω) : ℝ≥0) : WithTop ℝ≥0) ≤ r ↔ _
      by_cases h : ω ∈ B
      · rw [if_pos h]
        exact ⟨fun k => Or.inl ⟨h, k⟩, fun k => k.elim (fun k => k.2) fun k => absurd h k.1⟩
      · rw [if_neg h]
        exact ⟨fun k => Or.inr ⟨h, k⟩, fun k => k.elim (fun k => absurd k.1 h) fun k => k.2⟩
    rw [e]
    exact (((hmin s).measurableSet B).1 hBm).2 r |>.union
      ((((hmin t).measurableSet Bᶜ).1 (MeasurableSet.compl hBt)).2 r)
  have f1 := fair _ hθ fun ω => by split_ifs <;> exact min_le_right _ _
  have f2 := fair _ (hmin t) fun ω => min_le_right _ _
  have hpt : ∀ ω, X (if ω ∈ B then min (ρ s ω) (σ ω) else min (ρ t ω) (σ ω)) ω -
      X (min (ρ t ω) (σ ω)) ω = B.indicator (fun ω => X (min (ρ s ω) (σ ω)) ω -
        X (min (ρ t ω) (σ ω)) ω) ω := fun ω => by
    by_cases h : ω ∈ B <;> simp [h]
  have hintθ := hX2 _ hθ fun ω => by split_ifs <;> exact min_le_right _ _
  have h0 : ∫ ω in B, (X (min (ρ s ω) (σ ω)) ω - X (min (ρ t ω) (σ ω)) ω) ∂P = 0 := by
    rw [← integral_indicator hBmΩ, ← integral_congr_ae (Eventually.of_forall hpt),
      integral_sub hintθ (hint t), f1, f2, sub_self]
  have hzero : ∀ ω ∈ A \ B, X (min (ρ s ω) (σ ω)) ω - X (min (ρ t ω) (σ ω)) ω = 0 := by
    intro ω hω
    have h1 : σ ω ≤ ρ s ω := by
      by_contra h
      exact hω.2 ⟨hω.1, by exact_mod_cast (not_le.1 h).le⟩
    rw [min_eq_right h1, min_eq_right (h1.trans (hmono ω hst)), sub_self]
  have hA0 : ∫ ω in A, (X (min (ρ s ω) (σ ω)) ω - X (min (ρ t ω) (σ ω)) ω) ∂P = 0 := by
    rw [← h0]
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero hAmΩ inter_subset_left hzero)
  rw [integral_sub (hint s).integrableOn (hint t).integrableOn] at hA0
  linarith

end IGBlueprint.Lib.N29_4Fin
