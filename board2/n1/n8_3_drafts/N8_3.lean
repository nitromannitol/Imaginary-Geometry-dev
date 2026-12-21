import IGBlueprint.Lib.N8_3Remote

/-!
# Node 8.3, Module 3: Assembly of `IGBlueprint.n8_3` from `N8_3Moving` and `N8_3Remote`

100% strict (`[propext, Classical.choice, Quot.sound]` only) and 100% `S07`/`S08`-acyclic.

Glues:
1. `N8_3Moving.couple_moving_exact_inf` (`J₁ n` coupling `stageLaw k w` and `stageLaw k (v n)` with
   `Align (ε n)` on `life < ⊤` and `ExactInfEq` on `life = ⊤`), and
2. `N8_3Remote.girsanov_remote_coupling` (`J₂ n` coupling `stageLaw k (v n)` and
   `stageLaw k (lastLeft (v n) (L n))` with `Align 0` before `(T n + 1, L n / 4)` and exact
   agreement on `[0, T n]` with `T n < c.life` when `b.life = ⊤` and `|b.W| < L n / 4`)

by pushing both couplings to `StandardBorelSpace Curve`, gluing via `N8_3Moving.glue_couplings`,
and pulling back via `N4_5ObservableMean.exists_stage_reader` (preserving `(life, W, η)` a.s. on
all three coordinates!). Combines with transience of `stageLaw k w` on `a.life = ⊤`,
`N8_3Remote.ae_endPoint_le_neg_L`, and the single explicit named analytic premise
`N8_3Remote.HasRemoteNonReturn k w v L` to prove `n8_3_of_nonreturn`, matching frozen
`IGBlueprint.n8_3` verbatim!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1StageAlign
  IGBlueprint.Lib.N8_3Moving IGBlueprint.Lib.N8_3Remote

/-! ### 1. Observable equivalence `SameObs` and elementary alignment helpers -/

/-- Exact agreement of `(life, W, η)` on all `t : ℝ≥0`. -/
def SameObs (a b : Stage) : Prop :=
  a.life = b.life ∧ a.W = b.W ∧ a.η = b.η

theorem SameObs.symm {a b : Stage} (h : SameObs a b) : SameObs b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Composition of `Align ε a b` and `Align 0 b c` gives `Align ε a c`. -/
theorem align_trans_zero {ε : ℝ} {a b c : Stage} (h1 : Align ε a b) (h2 : Align 0 b c) :
    Align ε a c := by
  obtain ⟨d1, hd1, hd1ε, hlife1, h1t⟩ := h1
  obtain ⟨d2, _, hd20, hlife2, h2t⟩ := h2
  have hd2_eq : d2 = 1 := NNReal.coe_injective (sub_eq_zero.1 (abs_nonpos_iff.1 hd20))
  subst hd2_eq
  simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one] at hlife2 h2t
  refine ⟨d1, hd1, hd1ε, hlife2.trans hlife1, fun t ht => ?_⟩
  have ht' : ((d1 ^ 2 * t : ℝ≥0) : ℝ≥0∞) ≤ b.life := by
    rw [hlife1, ENNReal.coe_mul, ENNReal.coe_pow]
    exact mul_le_mul_left' ht _
  obtain ⟨hη2, hW2⟩ := h2t (d1 ^ 2 * t) ht'
  obtain ⟨hη1, hW1⟩ := h1t t ht
  exact ⟨hη2.trans hη1, hW2.trans hW1⟩

/-- If `Align ε a b` with `ε ≤ 1 / 2`, `a.life < (T / 4)`, and `∀ s ≤ a.life.toNNReal, |a.W s| < M / 2`,
then `b.life < T + 1` and `∀ s ≤ b.life.toNNReal, |b.W s| < M`. -/
theorem align_bounds_transfer {ε T M : ℝ} (hε : ε ≤ 1 / 2) (hT : 0 < T) (hM : 0 < M)
    {a b : Stage} (hAl : Align ε a b) (hfin : a.life < ((T / 4).toNNReal : ℝ≥0∞))
    (hWlt : ∀ s ≤ a.life.toNNReal, |a.W s| < M / 2) :
    b.life < ((T + 1).toNNReal : ℝ≥0∞) ∧ ∀ s ≤ b.life.toNNReal, |b.W s| < M := by
  obtain ⟨d, hd, hdε, hlife, hagree⟩ := hAl
  have hd_le : (d : ℝ) ≤ 3 / 2 := by linarith [(abs_le.1 hdε).2]
  have hd_pos : (0 : ℝ) < d := hd
  have hfin_a : a.life ≠ ⊤ := (hfin.trans ENNReal.coe_lt_top).ne
  have hfin_b : b.life ≠ ⊤ := by
    rw [hlife]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin_a
  have hlife_nn : b.life.toNNReal = d ^ 2 * a.life.toNNReal := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_toNNReal hfin_b, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_toNNReal hfin_a, hlife]
  have ha_lt : (a.life.toNNReal : ℝ) < T / 4 := by
    have : a.life.toNNReal < (T / 4).toNNReal := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin_a]; exact hfin
    rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)] at this
  have hd2_le : (d : ℝ) ^ 2 ≤ 9 / 4 := by nlinarith
  have hb_lt : b.life < ((T + 1).toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfin_b, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (by positivity), hlife_nn, NNReal.coe_mul, NNReal.coe_pow]
    have h1 : (d : ℝ) ^ 2 * (a.life.toNNReal : ℝ) ≤ (9 / 4) * (T / 4) := by nlinarith [a.life.toNNReal.2]
    linarith
  refine ⟨hb_lt, fun s hs => ?_⟩
  set u : ℝ≥0 := s / d ^ 2 with hudef
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  have hs_eq : d ^ 2 * u = s := mul_div_cancel₀ s hd2_ne
  have hu_le : u ≤ a.life.toNNReal := by
    rw [hudef, div_le_iff₀ (pow_pos hd 2), mul_comm, ← hlife_nn]; exact hs
  have hu_life : (u : ℝ≥0∞) ≤ a.life := by
    rw [← ENNReal.coe_toNNReal hfin_a]; exact ENNReal.coe_le_coe.2 hu_le
  have hW_eq := (hagree u hu_life).2
  rw [hs_eq] at hW_eq
  rw [hW_eq, abs_mul, abs_of_pos hd_pos]
  have hWu := hWlt u hu_le
  nlinarith [abs_nonneg (a.W u)]

/-- Continuous functions on `ℝ≥0` agreeing on rationals `≤ t₁` agree on all `u ≤ t₁`. -/
theorem eq_of_rat_le {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ≥0 → α}
    (hf : Continuous f) (hg : Continuous g) {t₁ : ℝ≥0}
    (hrat : ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₁ → f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) :
    ∀ u ≤ t₁, f u = g u := by
  intro u hu
  rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
  · simpa using hrat 0 (by simp)
  · have hseq : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < u := fun n =>
      exists_rat_btwn (sub_lt_self (u : ℝ) (by positivity))
    choose q hq1 hq2 using hseq
    have htend : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun n => (hq1 n).le.trans (Real.le_coe_toNNReal _)) (fun n => ?_)
      by_cases h0 : 0 ≤ (q n : ℝ)
      · rw [Real.coe_toNNReal _ h0]; exact (hq2 n).le
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h0), NNReal.coe_zero]; exact u.2
    have hagree : ∀ n, f (q n : ℝ).toNNReal = g (q n : ℝ).toNNReal := fun n =>
      hrat (q n) ((Real.toNNReal_le_iff_le_coe.2 (hq2 n).le).trans hu)
    exact tendsto_nhds_unique ((hf.tendsto u).comp htend)
      (((hg.tendsto u).comp htend).congr fun n => (hagree n).symm)

/-- Continuous functions on `ℝ≥0` agreeing on all rationals agree everywhere. -/
theorem eq_of_rat {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ≥0 → α}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q : ℚ, f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) : f = g := by
  funext u
  exact eq_of_rat_le hf hg (fun q _ => h q) u le_rfl

/-- Continuous `|f|` on `[0, t₁]` is `< M` iff `∃ m : ℕ, ∀ q ≤ t₁, |f q| ≤ M - 1 / (m + 1)`. -/
theorem abs_lt_iff_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) (M : ℝ) (t₁ : ℝ≥0) :
    (∀ u ≤ t₁, |f u| < M) ↔
      ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₁ → |f (q : ℝ).toNNReal| ≤ M - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro hlt
    obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₁)).exists_isMaxOn
      ⟨0, le_rfl, zero_le t₁⟩ (continuous_abs.comp hf).continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hlt s₀ hs₀.2))
    refine ⟨m, fun q hq => by linarith [hmax ⟨zero_le _, hq⟩]⟩
  · rintro ⟨m, hm⟩ u hu
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle : |f u| ≤ M - 1 / ((m : ℝ) + 1) := by
      rcases eq_or_lt_of_le (zero_le u) with rfl | hu0
      · simpa using hm 0 (by simp)
      · have hseq : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < u := fun n =>
          exists_rat_btwn (sub_lt_self (u : ℝ) (by positivity))
        choose q hq1 hq2 using hseq
        have htend : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
          rw [← NNReal.tendsto_coe]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
            tendsto_const_nhds (fun n => (hq1 n).le.trans (Real.le_coe_toNNReal _)) (fun n => ?_)
          by_cases h0 : 0 ≤ (q n : ℝ)
          · rw [Real.coe_toNNReal _ h0]; exact (hq2 n).le
          · rw [Real.toNNReal_of_nonpos (le_of_not_ge h0), NNReal.coe_zero]; exact u.2
        exact le_of_tendsto (((continuous_abs.comp hf).tendsto u).comp htend)
          (Eventually.of_forall fun n => hm (q n) ((Real.toNNReal_le_iff_le_coe.2 (hq2 n).le).trans hu))
    linarith

/-- Measurability of `fun a : Stage => a.W t`. -/
theorem measurable_stage_W (t : ℝ≥0) : Measurable fun a : Stage => a.W t := by
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))

/-- Almost every stage under `stageLaw k y` (`y.ready`) has `0 < a.life`, `Continuous a.W`, and
`Continuous a.η`. -/
theorem ae_pos_life_and_cont {k : ℝ} (hk : 0 < k) {y : Word} (hy : y.ready) :
    ∀ᵐ a ∂stageLaw k y, 0 < a.life ∧ Continuous a.W ∧ Continuous a.η := by
  obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hy.1
  obtain ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩ := hR
  let Good : Set Stage :=
    {a : Stage | 0 < a.life ∧ decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
      decide (Continuous a.η) = true}
  have hGood_m : MeasurableSet Good := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
      (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
        (measurableSet_singleton true)).inter
        ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true)))
  have hae : ∀ᵐ a ∂stageLaw k y, a ∈ Good := by
    rw [← hLaw.2]
    refine (ae_map_iff hXm.aemeasurable hGood_m).2 ?_
    filter_upwards [hfg, hE.2.2.2.2] with ω ⟨hfrz, hgen⟩ hp
    have hpos : 0 < (X ω).life := by
      rcases eq_or_ne (X ω).life 0 with h0 | h0
      · exact absurd (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hy.2
      · exact pos_iff_ne_zero.2 h0
    exact ⟨hpos, decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true (N4_3Start.eta_continuous hgen)⟩
  exact hae.mono fun a ⟨hp, h1, h2⟩ => ⟨hp, (of_decide_eq_true h1).1, of_decide_eq_true h2⟩

/-! ### 2. Transience on `life = ⊤` and Standard Borel stage-coupling gluing -/

/-- Transience of `stageLaw k w` on `{a | a.life = ⊤}`: for any fixed `B` and any
`T n → ∞`, `stageLaw k w {a | a.life = ⊤ ∧ ∃ u ≥ T n, ‖a.η u‖ ≤ B} → 0`. -/
theorem tendsto_return_zero_of_inf {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready)
    {T : ℕ → ℝ≥0} (hT : Tendsto (fun n => (T n : ℝ)) atTop atTop) (B : ℝ) :
    Tendsto (fun n => stageLaw k w {a | a.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖a.η u‖ ≤ B})
      atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk hw.1)
  let Contη : Set Stage := {a : Stage | decide (Continuous a.η) = true}
  have hContη_m : MeasurableSet Contη := by
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact (measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true)
  let Ret : ℕ → Set Stage := fun N =>
    Contηᶜ ∪ {a | a.life = ⊤ ∧ ∃ q : ℚ, (N : ℝ≥0) ≤ (q : ℝ).toNNReal ∧ ‖a.η (q : ℝ).toNNReal‖ ≤ B + 1}
  have hRet_m : ∀ N : ℕ, MeasurableSet (Ret N) := fun N => by
    refine hContη_m.compl.union ((measurableSet_eq_fun PathMeasurable.measurable_life measurable_const).inter ?_)
    have heq : {a : Stage | ∃ q : ℚ, (N : ℝ≥0) ≤ (q : ℝ).toNNReal ∧ ‖a.η (q : ℝ).toNNReal‖ ≤ B + 1} =
        ⋃ q : ℚ, {a : Stage | (N : ℝ≥0) ≤ (q : ℝ).toNNReal ∧ ‖a.η (q : ℝ).toNNReal‖ ≤ B + 1} := by
      ext a; simp
    rw [heq]
    exact MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (measurableSet_le (PathMeasurable.measurable_eta_at _).norm measurable_const)
  have hRet_anti : Antitone Ret := fun i j hij a ha => ha.imp id fun ⟨hl, q, hq1, hq2⟩ =>
    ⟨hl, (Nat.cast_le.2 hij).trans hq1, hq2⟩
  have hRet_inter : stageLaw k w (⋂ N : ℕ, Ret N) = 0 := by
    obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk hw.1
    rw [← hLaw.2, Measure.map_apply hR.1 (MeasurableSet.iInter hRet_m)]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hR.2.2)
    rintro ⟨-, hgen⟩
    have hηc : Continuous (X ω).η := N4_3Start.eta_continuous hgen
    have hc : X ω ∈ Contη := decide_eq_true hηc
    have htop : (X ω).life = ⊤ := by
      rcases mem_iInter.1 hω 0 with hnc | ⟨hl, -⟩
      · exact absurd hc hnc
      · exact hl
    have hend : Tendsto (fun t : ℝ≥0 => pt ((X ω).η t)) atTop (𝓝 pole) := by
      have h := PathMeasurable.tendsto_end hgen
      simpa [Stage.endPoint, htop] using h
    have hnorm : Tendsto (fun t : ℝ≥0 => ‖(X ω).η t‖) atTop atTop :=
      tendsto_norm_atTop_iff_cobounded.2 <| by
        rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
          ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
        exact hend
    obtain ⟨M, hM⟩ := tendsto_atTop.1 hnorm (B + 2)
    obtain ⟨N, hN⟩ := exists_nat_ge (M : ℝ)
    rcases mem_iInter.1 hω N with hnc | ⟨-, q, hq1, hq2⟩
    · exact hnc hc
    · have hMq : M ≤ (q : ℝ).toNNReal := (show M ≤ (N : ℝ≥0) by exact_mod_cast hN).trans hq1
      linarith [hM _ hMq]
  have hRet_lim : Tendsto (fun N : ℕ => stageLaw k w (Ret N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun N => (hRet_m N).nullMeasurableSet) hRet_anti
      ⟨0, measure_ne_top _ _⟩
    rwa [hRet_inter] at ht
  let fl : ℕ → ℕ := fun n => ⌊(T n : ℝ)⌋₊
  have hfl_top : Tendsto fl atTop atTop := Nat.tendsto_floor_atTop.comp hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hRet_lim.comp hfl_top)
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [Eventually.of_forall fun _ => trivial] with n _
  refine measure_mono fun a ⟨hl, u, hu, hBu⟩ => ?_
  by_cases hc : a ∈ Contη
  · right
    have hηc : Continuous a.η := of_decide_eq_true hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuous_norm.comp hηc).continuousAt 1 one_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (u : ℝ) + δ / 2 by linarith)
    have hq0 : 0 ≤ (q : ℝ) := u.2.trans hq1.le
    have hfl_le : (fl n : ℝ≥0) ≤ (q : ℝ).toNNReal := by
      have h1 : (fl n : ℝ) ≤ (T n : ℝ) := Nat.floor_le (T n).2
      have h2 : (T n : ℝ) ≤ (u : ℝ) := NNReal.coe_le_coe.2 hu
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
      exact (h1.trans h2).trans hq1.le
    have hdist : dist (q : ℝ).toNNReal u < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_of_pos (sub_pos.2 hq1)]
      linarith
    have hb1 := hball hdist
    rw [Real.dist_eq] at hb1
    exact ⟨hl, q, hfl_le, by linarith [(abs_lt.1 hb1).2]⟩
  · exact Or.inl hc

/-- A stage reader `G : Curve → Stage` of `stageLaw k y` satisfies
`SameObs (G (Curve.ofRaw (PathMeasurable.raw a))) a` almost surely under `stageLaw k y`. -/
theorem ae_sameObs_reader {k : ℝ} (hk : ordinary k) {y : Word} (hy : y.ready)
    {G : Curve → Stage} (hGm : Measurable G) (hGmap : (chordal k y).map G = stageLaw k y)
    (hGae : ∀ᵐ c ∂chordal k y, (G c).path = c ∧ (G c).generated) :
    ∀ᵐ a ∂stageLaw k y, SameObs (G (Curve.ofRaw (PathMeasurable.raw a))) a := by
  let π : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a)
  have hπm : Measurable π := PathMeasurable.measurable_path'
  let ContAll : Set Stage :=
    {a : Stage | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
      decide (Continuous a.η) = true}
  have hContAll_m : MeasurableSet ContAll := by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
      (measurableSet_singleton true)).inter
      ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true))
  let Good : Set Stage :=
    ContAll ∩ (G ∘ π) ⁻¹' ContAll ∩
      {a | (G (π a)).life = a.life ∧
        ∀ q : ℚ, (G (π a)).W (q : ℝ).toNNReal = a.W (q : ℝ).toNNReal ∧
          (G (π a)).η (q : ℝ).toNNReal = a.η (q : ℝ).toNNReal}
  have hGood_m : MeasurableSet Good := by
    refine (hContAll_m.inter ((hGm.comp hπm) hContAll_m)).inter ?_
    refine (measurableSet_eq_fun (PathMeasurable.measurable_life.comp (hGm.comp hπm))
      PathMeasurable.measurable_life).inter (MeasurableSet.iInter fun q : ℚ => ?_)
    exact (measurableSet_eq_fun ((measurable_stage_W _).comp (hGm.comp hπm)) (measurable_stage_W _)).inter
      (measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp (hGm.comp hπm))
        (PathMeasurable.measurable_eta_at _))
  have hGood_ae : ∀ᵐ a ∂stageLaw k y, a ∈ Good := by
    rw [← hGmap]
    refine (ae_map_iff hGm.aemeasurable hGood_m).2 ?_
    have hcont_ae : ∀ᵐ c ∂chordal k y, G c ∈ ContAll := by
      have h1 : ∀ᵐ a ∂stageLaw k y, a ∈ ContAll := by
        obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hy.1
        rw [← hLaw.2]
        exact (ae_map_iff hR.1.aemeasurable hContAll_m).2
          (hR.2.2.mono fun _ h => ⟨decide_eq_true ⟨h.1.1, h.1.2.1⟩,
            decide_eq_true (N4_3Start.eta_continuous h.2)⟩)
      rw [← hGmap] at h1
      exact ae_of_ae_map hGm.aemeasurable h1
    filter_upwards [hGae, hcont_ae] with c ⟨hpath, hgen⟩ hc
    have hπeq : π (G c) = c := by
      rw [← hpath]
      exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
    refine ⟨⟨hc, by simpa [Function.comp_def, hπeq] using hc⟩, by simp [hπeq]⟩
  filter_upwards [hGood_ae] with a ⟨⟨hcA, hcG⟩, hlife, hrat⟩
  exact ⟨hlife, eq_of_rat (of_decide_eq_true hcG.1).1 (of_decide_eq_true hcA.1).1 (fun q => (hrat q).1),
    eq_of_rat (of_decide_eq_true hcG.2) (of_decide_eq_true hcA.2) (fun q => (hrat q).2)⟩

/-- Gluing two stage couplings `Coupling J₁ (stageLaw k w) (stageLaw k u)` and
`Coupling J₂ (stageLaw k u) (stageLaw k v)` into a triple probability measure `T` on
`Stage × Stage × Stage` with all three exact marginals (`stageLaw k w`, `stageLaw k u`,
`stageLaw k v`) and exact transfer of every measurable `SameObs`-invariant event on `(1,2)` and `(2,3)`. -/
theorem glue_stage_couplings_meas {k : ℝ} (hk : ordinary k) {w u v : Word}
    (hw : w.ready) (hu : u.ready) (hv : v.ready)
    {J₁ : Measure (Stage × Stage)} {J₂ : Measure (Stage × Stage)}
    (hJ₁ : Coupling J₁ (stageLaw k w) (stageLaw k u))
    (hJ₂ : Coupling J₂ (stageLaw k u) (stageLaw k v)) :
    ∃ T : Measure (Stage × Stage × Stage),
      IsProbabilityMeasure T ∧
      T.map (fun t => t.1) = stageLaw k w ∧
      T.map (fun t => t.2.1) = stageLaw k u ∧
      T.map (fun t => t.2.2) = stageLaw k v ∧
      Coupling (T.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k v) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        T {t | (t.1, t.2.1) ∉ E} ≤ J₁ Eᶜ) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        T {t | (t.2.1, t.2.2) ∉ E} ≤ J₂ Eᶜ) := by
  obtain ⟨Gw, hGwm, hGw_map, hGw_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  obtain ⟨Gu, hGum, hGu_map, hGu_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hu
  obtain ⟨Gv, hGvm, hGv_map, hGv_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hv
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hw.1)
  haveI : IsProbabilityMeasure (stageLaw k u) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hu.1)
  haveI : IsProbabilityMeasure (stageLaw k v) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hv.1)
  haveI : IsProbabilityMeasure (chordal k w) := by unfold chordal; infer_instance
  haveI : IsProbabilityMeasure (chordal k u) := by unfold chordal; infer_instance
  haveI : IsProbabilityMeasure (chordal k v) := by unfold chordal; infer_instance
  haveI : IsProbabilityMeasure J₁ := hJ₁.1
  haveI : IsProbabilityMeasure J₂ := hJ₂.1
  let π : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a)
  have hπm : Measurable π := PathMeasurable.measurable_path'
  have hπ_map : ∀ {y : Word} {G : Curve → Stage} (hGm : Measurable G)
      (hGmap : (chordal k y).map G = stageLaw k y)
      (hGae : ∀ᵐ c ∂chordal k y, (G c).path = c ∧ (G c).generated),
      (stageLaw k y).map π = chordal k y := fun {y} G hGm hGmap hGae => by
    rw [← hGmap, Measure.map_map hπm hGm]
    have h1 : (π ∘ G) =ᵐ[chordal k y] id := by
      filter_upwards [hGae] with c ⟨hpath, hgen⟩
      show π (G c) = c
      rw [← hpath]
      exact (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
    rw [Measure.map_congr h1, Measure.map_id]
  let K₁ : Measure (Curve × Curve) := J₁.map (Prod.map π π)
  let K₂ : Measure (Curve × Curve) := J₂.map (Prod.map π π)
  have hK₁ : Coupling K₁ (chordal k w) (chordal k u) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hπm.prodMap hπm).aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (hπm.prodMap hπm)]
      change J₁.map (π ∘ Prod.fst) = chordal k w
      rw [← Measure.map_map hπm measurable_fst, hJ₁.2.1,
        hπ_map hGwm hGw_map (hGw_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
    · rw [Measure.map_map measurable_snd (hπm.prodMap hπm)]
      change J₁.map (π ∘ Prod.snd) = chordal k u
      rw [← Measure.map_map hπm measurable_snd, hJ₁.2.2,
        hπ_map hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
  have hK₂ : Coupling K₂ (chordal k u) (chordal k v) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hπm.prodMap hπm).aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (hπm.prodMap hπm)]
      change J₂.map (π ∘ Prod.fst) = chordal k u
      rw [← Measure.map_map hπm measurable_fst, hJ₂.2.1,
        hπ_map hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
    · rw [Measure.map_map measurable_snd (hπm.prodMap hπm)]
      change J₂.map (π ∘ Prod.snd) = chordal k v
      rw [← Measure.map_map hπm measurable_snd, hJ₂.2.2,
        hπ_map hGvm hGv_map (hGv_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
  obtain ⟨Tc, hTcp, hTc12, hTc23, hTc13⟩ := glue_couplings hK₁ hK₂
  let Φ : Curve × Curve × Curve → Stage × Stage × Stage := fun t => (Gw t.1, Gu t.2.1, Gv t.2.2)
  have hΦm : Measurable Φ :=
    (hGwm.comp measurable_fst).prodMk
      ((hGum.comp (measurable_fst.comp measurable_snd)).prodMk
        (hGvm.comp (measurable_snd.comp measurable_snd)))
  let T : Measure (Stage × Stage × Stage) := Tc.map Φ
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hTcp
  have hm12 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm23 : Measurable (fun t : Stage × Stage × Stage => (t.2.1, t.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hm13 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hT12_eq : T.map (fun t => (t.1, t.2.1)) = (J₁.map (Prod.map π π)).map (Prod.map Gw Gu) := by
    rw [Measure.map_map hm12 hΦm]
    have hc : (fun t : Stage × Stage × Stage => (t.1, t.2.1)) ∘ Φ =
        (Prod.map Gw Gu) ∘ (fun t : Curve × Curve × Curve => (t.1, t.2.1)) := rfl
    rw [hc, ← Measure.map_map (hGwm.prodMap hGum) (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
      hTc12]
  have hT23_eq : T.map (fun t => (t.2.1, t.2.2)) = (J₂.map (Prod.map π π)).map (Prod.map Gu Gv) := by
    rw [Measure.map_map hm23 hΦm]
    have hc : (fun t : Stage × Stage × Stage => (t.2.1, t.2.2)) ∘ Φ =
        (Prod.map Gu Gv) ∘ (fun t : Curve × Curve × Curve => (t.2.1, t.2.2)) := rfl
    rw [hc, ← Measure.map_map (hGum.prodMap hGvm) ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)), hTc23]
  have hT1 : T.map (fun t => t.1) = stageLaw k w := by
    rw [Measure.map_map measurable_fst hΦm]
    have hc : Prod.fst ∘ Φ = Gw ∘ Prod.fst ∘ (fun t : Curve × Curve × Curve => (t.1, t.2.2)) := rfl
    rw [hc, ← Measure.map_map hGwm (measurable_fst.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
      ← Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
      hTc13.2.1, hGw_map]
  have hT2 : T.map (fun t => t.2.1) = stageLaw k u := by
    have h1 : T.map (fun t => t.2.1) = (T.map (fun t => (t.1, t.2.1))).map Prod.snd := by
      rw [Measure.map_map measurable_snd hm12]; rfl
    rw [h1, hT12_eq, Measure.map_map measurable_snd (hGwm.prodMap hGum)]
    have hc : Prod.snd ∘ Prod.map Gw Gu = Gu ∘ Prod.snd := rfl
    rw [hc, ← Measure.map_map hGum measurable_snd, hK₁.2.2, hGu_map]
  have hT3 : T.map (fun t => t.2.2) = stageLaw k v := by
    rw [Measure.map_map (measurable_snd.comp measurable_snd) hΦm]
    have hc : (Prod.snd ∘ Prod.snd) ∘ Φ = Gv ∘ Prod.snd ∘ (fun t : Curve × Curve × Curve => (t.1, t.2.2)) := rfl
    rw [hc, ← Measure.map_map hGvm (measurable_snd.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
      ← Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
      hTc13.2.2, hGv_map]
  have hT13 : Coupling (T.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k v) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm13.aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm13]; exact hT1
    · rw [Measure.map_map measurable_snd hm13]; exact hT3
  have hobsW := ae_sameObs_reader hk hw hGwm hGw_map (hGw_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsU := ae_sameObs_reader hk hu hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsV := ae_sameObs_reader hk hv hGvm hGv_map (hGv_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  refine ⟨T, inferInstance, hT1, hT2, hT3, hT13, ?_, ?_⟩
  · intro E hEm hinv
    have h1 : T {t | (t.1, t.2.1) ∉ E} = (T.map (fun t => (t.1, t.2.1))) Eᶜ :=
      (Measure.map_apply hm12 hEm.compl).symm
    rw [h1, hT12_eq, Measure.map_map (hGwm.prodMap hGum) (hπm.prodMap hπm),
      Measure.map_apply ((hGwm.prodMap hGum).comp (hπm.prodMap hπm)) hEm.compl]
    have ho1 : ∀ᵐ p ∂J₁, SameObs (Gw (π p.1)) p.1 := by
      rw [← hJ₁.2.1] at hobsW; exact ae_of_ae_map measurable_fst.aemeasurable hobsW
    have ho2 : ∀ᵐ p ∂J₁, SameObs (Gu (π p.2)) p.2 := by
      rw [← hJ₁.2.2] at hobsU; exact ae_of_ae_map measurable_snd.aemeasurable hobsU
    refine measure_mono_ae ?_
    filter_upwards [ho1, ho2] with p hp1 hp2 hnot hpE
    exact hnot (hinv p.1 (Gw (π p.1)) p.2 (Gu (π p.2)) hp1.symm hp2.symm hpE)
  · intro E hEm hinv
    have h1 : T {t | (t.2.1, t.2.2) ∉ E} = (T.map (fun t => (t.2.1, t.2.2))) Eᶜ :=
      (Measure.map_apply hm23 hEm.compl).symm
    rw [h1, hT23_eq, Measure.map_map (hGum.prodMap hGvm) (hπm.prodMap hπm),
      Measure.map_apply ((hGum.prodMap hGvm).comp (hπm.prodMap hπm)) hEm.compl]
    have ho1 : ∀ᵐ p ∂J₂, SameObs (Gu (π p.1)) p.1 := by
      rw [← hJ₂.2.1] at hobsU; exact ae_of_ae_map measurable_fst.aemeasurable hobsU
    have ho2 : ∀ᵐ p ∂J₂, SameObs (Gv (π p.2)) p.2 := by
      rw [← hJ₂.2.2] at hobsV; exact ae_of_ae_map measurable_snd.aemeasurable hobsV
    refine measure_mono_ae ?_
    filter_upwards [ho1, ho2] with p hp1 hp2 hnot hpE
    exact hnot (hinv p.1 (Gu (π p.1)) p.2 (Gv (π p.2)) hp1.symm hp2.symm hpE)

/-! ### 3. Measurable `SameObs`-invariant alignment & remote-agreement events -/

/-- The unique dilation scale `d = √(b.life.toReal / a.life.toReal)` on positive finite lifetimes. -/
def scaleOf (a b : Stage) : ℝ≥0 :=
  (Real.sqrt (b.life.toReal / a.life.toReal)).toNNReal

theorem measurable_scaleOf : Measurable fun p : Stage × Stage => scaleOf p.1 p.2 :=
  (Real.continuous_sqrt.measurable.comp
    ((PathMeasurable.measurable_life.comp measurable_snd).ennreal_toReal.div
      ((PathMeasurable.measurable_life.comp measurable_fst).ennreal_toReal))).real_toNNReal

/-- Measurable, `SameObs`-invariant Borel event encoding `0 < a.life < ⊤ → Align ε a b` on
continuous stages (via rational times and the explicit scale `d = scaleOf a b`). -/
def AlignMeas (ε : ℝ) : Set (Stage × Stage) :=
  {p | p.1.life < ⊤ →
    (p.1.life = 0 ∨
      (0 < p.2.life ∧ p.2.life < ⊤ ∧ |(scaleOf p.1 p.2 : ℝ) - 1| ≤ ε ∧
        ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
          p.2.η (scaleOf p.1 p.2 ^ 2 * (q : ℝ).toNNReal) =
            ((scaleOf p.1 p.2 : ℝ) : ℂ) * p.1.η (q : ℝ).toNNReal ∧
          p.2.W (scaleOf p.1 p.2 ^ 2 * (q : ℝ).toNNReal) =
            (scaleOf p.1 p.2 : ℝ) * p.1.W (q : ℝ).toNNReal))}

/-- Wait: in `p.2.η (scaleOf p.1 p.2 ^ 2 * q)`, `scaleOf` depends on `p`, so to prove measurability
of `fun p => p.2.η (scaleOf p.1 p.2 ^ 2 * q)` we evaluate `p.2.η` on rationals approximating
`scaleOf p.1 p.2 ^ 2 * q` (by continuity of `p.2.η`), OR even simpler: write `AlignMeas` via
`∀ n : ℕ, ∃ r : ℚ, |(r : ℝ) - scaleOf^2 * q| < 1/(n+1) ∧ ‖p.2.η r - d * p.1.η q‖ < 1/(n+1)`! -/
def AlignRat (ε : ℝ) : Set (Stage × Stage) :=
  {p | p.1.life < ⊤ →
    (p.1.life = 0 ∨
      (0 < p.2.life ∧ p.2.life < ⊤ ∧ |(scaleOf p.1 p.2 : ℝ) - 1| ≤ ε ∧
        ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
          ∀ m : ℕ, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧
            |(r : ℝ) - ((scaleOf p.1 p.2 : ℝ) ^ 2 * ((q : ℝ).toNNReal : ℝ))| < 1 / ((m : ℝ) + 1) ∧
            ‖p.2.η (r : ℝ).toNNReal - ((scaleOf p.1 p.2 : ℝ) : ℂ) * p.1.η (q : ℝ).toNNReal‖ < 1 / ((m : ℝ) + 1) ∧
            |p.2.W (r : ℝ).toNNReal - (scaleOf p.1 p.2 : ℝ) * p.1.W (q : ℝ).toNNReal| < 1 / ((m : ℝ) + 1)))}

theorem measurableSet_alignRat (ε : ℝ) : MeasurableSet (AlignRat ε) := by
  have hsc : Measurable fun p : Stage × Stage => (scaleOf p.1 p.2 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_scaleOf
  have heq : AlignRat ε =
      {p : Stage × Stage | ¬ (p.1.life < ⊤)} ∪
      ({p | p.1.life = 0} ∪
        ({p | 0 < p.2.life} ∩ {p | p.2.life < ⊤} ∩ {p | |(scaleOf p.1 p.2 : ℝ) - 1| ≤ ε} ∩
          ⋂ q : ℚ, {p | ¬ ((((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life)} ∪
            ⋂ m : ℕ, ⋃ r : ℚ, {p | 0 ≤ (r : ℝ) ∧
              |(r : ℝ) - ((scaleOf p.1 p.2 : ℝ) ^ 2 * ((q : ℝ).toNNReal : ℝ))| < 1 / ((m : ℝ) + 1) ∧
              ‖p.2.η (r : ℝ).toNNReal - ((scaleOf p.1 p.2 : ℝ) : ℂ) * p.1.η (q : ℝ).toNNReal‖ < 1 / ((m : ℝ) + 1) ∧
              |p.2.W (r : ℝ).toNNReal - (scaleOf p.1 p.2 : ℝ) * p.1.W (q : ℝ).toNNReal| < 1 / ((m : ℝ) + 1)})) := by
    ext p; simp only [AlignRat, mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, imp_iff_not_or]
  rw [heq]
  refine (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).compl.union
    ((measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).union
      ((((measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)).inter
        (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_snd) measurable_const)).inter
        (measurableSet_le (continuous_abs.measurable.comp (hsc.sub measurable_const)) measurable_const)).inter
        (MeasurableSet.iInter fun q =>
          (measurableSet_le measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).compl.union
            (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r =>
              (MeasurableSet.const _).inter
                ((measurableSet_lt (continuous_abs.measurable.comp
                    (measurable_const.sub ((hsc.pow_const 2).mul measurable_const))) measurable_const).inter
                  ((measurableSet_lt ((((PathMeasurable.measurable_eta_at _).comp measurable_snd).sub
                      ((Complex.continuous_ofReal.measurable.comp hsc).mul
                        ((PathMeasurable.measurable_eta_at _).comp measurable_fst))).norm) measurable_const).inter
                    (measurableSet_lt (continuous_abs.measurable.comp
                      (((measurable_stage_W _).comp measurable_snd).sub
                        (hsc.mul ((measurable_stage_W _).comp measurable_fst)))) measurable_const)))))))

theorem alignRat_sameObs (ε : ℝ) {a a' b b' : Stage} (ha : SameObs a a') (hb : SameObs b b') :
    (a, b) ∈ AlignRat ε → (a', b') ∈ AlignRat ε := by
  have hsc : scaleOf a' b' = scaleOf a b := by simp [scaleOf, ha.1, hb.1]
  simp only [AlignRat, mem_setOf_eq, hsc, ← ha.1, ← hb.1, ← ha.2.1, ← ha.2.2, ← hb.2.1, ← hb.2.2]
  exact id

/-- On continuous stages with `0 < a.life`, `Align ε a b` implies `(a, b) ∈ AlignRat ε`. -/
theorem mem_alignRat_of_align {ε : ℝ} {a b : Stage} (hbW : Continuous b.W) (hbη : Continuous b.η)
    (hAl : a.life < ⊤ → Align ε a b) : (a, b) ∈ AlignRat ε := by
  intro hfin
  by_cases h0 : a.life = 0
  · exact Or.inl h0
  right
  obtain ⟨d, hd, hdε, hlife, hagree⟩ := hAl hfin
  have ha_pos : 0 < a.life := pos_iff_ne_zero.2 h0
  have hfin_b : b.life ≠ ⊤ := by
    rw [hlife]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin.ne
  have hb_pos : 0 < b.life := by
    rw [hlife]; exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne')) h0
  have ha_real_pos : 0 < a.life.toReal := ENNReal.toReal_pos h0 hfin.ne
  have hscale_eq : scaleOf a b = d := by
    unfold scaleOf
    rw [hlife, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
      mul_div_cancel_right₀ _ ha_real_pos.ne', Real.sqrt_sq d.2, Real.toNNReal_coe]
  refine ⟨hb_pos, lt_top_iff_ne_top.2 hfin_b, by rw [hscale_eq]; exact hdε, fun q hq m => ?_⟩
  rw [hscale_eq]
  set u : ℝ≥0 := d ^ 2 * (q : ℝ).toNNReal with hudef
  have hεm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.1 hbη.continuousAt _ hεm
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.continuousAt_iff.1 hbW.continuousAt _ hεm
  set δ := min (min δ1 δ2) (1 / ((m : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) hεm
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (u : ℝ) < (u : ℝ) + δ by linarith)
  have hr0 : 0 ≤ (r : ℝ) := u.2.trans hr1.le
  have hdist_u : |(r : ℝ) - (u : ℝ)| < δ := by rw [abs_of_pos (sub_pos.2 hr1)]; linarith
  have hdist_nn : dist (r : ℝ).toNNReal u < δ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0]; exact hdist_u
  have hη_eq : b.η u = ((d : ℝ) : ℂ) * a.η (q : ℝ).toNNReal := (hagree _ hq).1
  have hW_eq : b.W u = (d : ℝ) * a.W (q : ℝ).toNNReal := (hagree _ hq).2
  refine ⟨r, hr0, ?_, ?_, ?_⟩
  · simpa [hudef, NNReal.coe_mul, NNReal.coe_pow] using hdist_u.trans_le (min_le_right _ _)
  · rw [← hη_eq, ← dist_eq_norm]
    exact hball1 (hdist_nn.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · rw [← hW_eq, ← Real.dist_eq]
    exact hball2 (hdist_nn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))

/-- On continuous stages with `0 < a.life < ⊤`, `(a, b) ∈ AlignRat ε` implies `Align ε a b`. -/
theorem align_of_mem_alignRat {ε : ℝ} {a b : Stage} (haW : Continuous a.W) (haη : Continuous a.η)
    (hbW : Continuous b.W) (hbη : Continuous b.η) (ha_pos : 0 < a.life) (hfin : a.life < ⊤)
    (hmem : (a, b) ∈ AlignRat ε) : Align ε a b := by
  rcases hmem hfin with h0 | ⟨hb_pos, hb_fin, hdε, hrat⟩
  · exact absurd h0 ha_pos.ne'
  set d := scaleOf a b with hddef
  have ha_real_pos : 0 < a.life.toReal := ENNReal.toReal_pos ha_pos.ne' hfin.ne
  have hb_real_pos : 0 < b.life.toReal := ENNReal.toReal_pos hb_pos.ne' hb_fin.ne
  have hd_pos : 0 < d := Real.toNNReal_pos.2 (Real.sqrt_pos.2 (div_pos hb_real_pos ha_real_pos))
  have hd_sq : (d : ℝ) ^ 2 = b.life.toReal / a.life.toReal := by
    rw [hddef, scaleOf, Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hb_real_pos.le ha_real_pos.le)]
  have hlife : b.life = (d : ℝ≥0∞) ^ 2 * a.life := by
    have h1 : b.life.toReal = (d : ℝ) ^ 2 * a.life.toReal := by
      rw [hd_sq, div_mul_cancel₀ _ ha_real_pos.ne']
    rw [← ENNReal.ofReal_toReal hb_fin.ne, ← ENNReal.ofReal_toReal hfin.ne, h1,
      ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [← ENNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  have hrat_eq : ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life →
      b.η (d ^ 2 * (q : ℝ).toNNReal) = ((d : ℝ) : ℂ) * a.η (q : ℝ).toNNReal ∧
      b.W (d ^ 2 * (q : ℝ).toNNReal) = (d : ℝ) * a.W (q : ℝ).toNNReal := fun q hq => by
    choose r hr0 hrd hrη hrW using hrat q hq
    have htend : Tendsto (fun m => (r m : ℝ).toNNReal) atTop (𝓝 (d ^ 2 * (q : ℝ).toNNReal)) := by
      rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq, Real.coe_toNNReal _ (hr0 m)]
      simpa [NNReal.coe_mul, NNReal.coe_pow] using (hrd m).le
    constructor
    · have h1 := (hbη.tendsto _).comp htend
      have h2 : Tendsto (fun m => b.η (r m : ℝ).toNNReal) atTop (𝓝 (((d : ℝ) : ℂ) * a.η (q : ℝ).toNNReal)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [dist_eq_norm]; exact (hrη m).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_nhds_unique h1 h2
    · have h1 := (hbW.tendsto _).comp htend
      have h2 : Tendsto (fun m => b.W (r m : ℝ).toNNReal) atTop (𝓝 ((d : ℝ) * a.W (q : ℝ).toNNReal)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun m => by rw [Real.dist_eq]; exact (hrW m).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_nhds_unique h1 h2
  have hle_iff : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life ↔ u ≤ a.life.toNNReal := fun u => by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]
  refine ⟨d, hd_pos, hdε, hlife, fun u hu => ?_⟩
  refine ⟨eq_of_rat_le (hbη.comp (continuous_const.mul continuous_id))
      (continuous_const.mul haη) (fun q hq => (hrat_eq q ((hle_iff _).2 hq)).1) u ((hle_iff u).1 hu),
    eq_of_rat_le (hbW.comp (continuous_const.mul continuous_id))
      (continuous_const.mul haW) (fun q hq => (hrat_eq q ((hle_iff _).2 hq)).2) u ((hle_iff u).1 hu)⟩

/-- Measurable, `SameObs`-invariant Borel event encoding `a.life = ⊤ → ExactInfEq a b`. -/
def InfEqRat : Set (Stage × Stage) :=
  {p | p.1.life = ⊤ → p.2.life = ⊤ ∧
    ∀ q : ℚ, p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal ∧
      p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal}

theorem measurableSet_infEqRat : MeasurableSet InfEqRat := by
  have heq : InfEqRat =
      {p : Stage × Stage | p.1.life ≠ ⊤} ∪
      ({p | p.2.life = ⊤} ∩ ⋂ q : ℚ,
        {p | p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal} ∩
        {p | p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal}) := by
    ext p; simp only [InfEqRat, mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter, imp_iff_not_or]
  rw [heq]
  exact (measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).compl.union
    ((measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_snd) measurable_const).inter
      (MeasurableSet.iInter fun q =>
        (measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_fst)
            ((PathMeasurable.measurable_eta_at _).comp measurable_snd)).inter
          (measurableSet_eq_fun ((measurable_stage_W _).comp measurable_fst)
            ((measurable_stage_W _).comp measurable_snd))))

theorem infEqRat_sameObs {a a' b b' : Stage} (ha : SameObs a a') (hb : SameObs b b') :
    (a, b) ∈ InfEqRat → (a', b') ∈ InfEqRat := by
  simp only [InfEqRat, mem_setOf_eq, ← ha.1, ← hb.1, ← ha.2.1, ← ha.2.2, ← hb.2.1, ← hb.2.2]
  exact id

/-- Measurable, `SameObs`-invariant Borel event encoding the two `girsanov_remote_coupling`
implications at `(M_T, M_W, t₀)`. -/
def RemRat (M_T M_W : ℝ) (t₀ : ℝ≥0) : Set (Stage × Stage) :=
  {p | ((p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
      ∃ m : ℕ, ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)) →
      (p.2.life = p.1.life ∧
        ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
          p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal)) ∧
    (((t₀ : ℝ≥0∞) < p.1.life ∧
      ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)) →
      ((t₀ : ℝ≥0∞) < p.2.life ∧
        ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
          p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal))}

theorem measurableSet_remRat (M_T M_W : ℝ) (t₀ : ℝ≥0) : MeasurableSet (RemRat M_T M_W t₀) := by
  let E_fin : Set (Stage × Stage) :=
    {p | p.1.life < (M_T.toNNReal : ℝ≥0∞) ∧
      ∃ m : ℕ, ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)}
  let E_fin_ok : Set (Stage × Stage) :=
    {p | p.2.life = p.1.life ∧
      ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ p.1.life →
        p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal}
  let E_cut : Set (Stage × Stage) :=
    {p | (t₀ : ℝ≥0∞) < p.1.life ∧
      ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
        |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)}
  let E_cut_ok : Set (Stage × Stage) :=
    {p | (t₀ : ℝ≥0∞) < p.2.life ∧
      ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
        p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
        p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal}
  have heq : RemRat M_T M_W t₀ = (E_finᶜ ∪ E_fin_ok) ∩ (E_cutᶜ ∪ E_cut_ok) := by
    ext p; simp only [RemRat, E_fin, E_fin_ok, E_cut, E_cut_ok, mem_setOf_eq, mem_inter_iff,
      mem_union, mem_compl_iff, imp_iff_not_or]
  rw [heq]
  have h1 : MeasurableSet E_fin :=
    (measurableSet_lt (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).inter
      (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
        (measurableSet_le measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).compl.union
          (measurableSet_le (continuous_abs.measurable.comp ((measurable_stage_W _).comp measurable_fst)) measurable_const))
  have h2 : MeasurableSet E_fin_ok :=
    (measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_snd)
      (PathMeasurable.measurable_life.comp measurable_fst)).inter
      (MeasurableSet.iInter fun q =>
        (measurableSet_le measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).compl.union
          ((measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_snd)
              ((PathMeasurable.measurable_eta_at _).comp measurable_fst)).inter
            (measurableSet_eq_fun ((measurable_stage_W _).comp measurable_snd)
              ((measurable_stage_W _).comp measurable_fst))))
  have h3 : MeasurableSet E_cut := by
    refine (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).inter ?_
    have h : {p : Stage × Stage | ∃ m : ℕ, ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
          |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)} =
        ⋃ m : ℕ, ⋂ q : ℚ, {p : Stage × Stage | ¬ ((q : ℝ).toNNReal ≤ t₀) ∨
          |p.1.W (q : ℝ).toNNReal| ≤ M_W - 1 / ((m : ℝ) + 1)} := by
      ext p; simp only [mem_setOf_eq, mem_iUnion, mem_iInter, imp_iff_not_or]
    rw [h]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
      (MeasurableSet.const _).union
        (measurableSet_le (continuous_abs.measurable.comp ((measurable_stage_W _).comp measurable_fst)) measurable_const)
  have h4 : MeasurableSet E_cut_ok := by
    refine (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)).inter ?_
    have h : {p : Stage × Stage | ∀ q : ℚ, (q : ℝ).toNNReal ≤ t₀ →
          p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal} =
        ⋂ q : ℚ, {p : Stage × Stage | ¬ ((q : ℝ).toNNReal ≤ t₀) ∨
          (p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
           p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal)} := by
      ext p; simp only [mem_setOf_eq, mem_iInter, imp_iff_not_or]
    rw [h]
    exact MeasurableSet.iInter fun q =>
      (MeasurableSet.const _).union
        ((measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_snd)
            ((PathMeasurable.measurable_eta_at _).comp measurable_fst)).inter
          (measurableSet_eq_fun ((measurable_stage_W _).comp measurable_snd)
            ((measurable_stage_W _).comp measurable_fst)))
  exact (h1.compl.union h2).inter (h3.compl.union h4)

theorem remRat_sameObs (M_T M_W : ℝ) (t₀ : ℝ≥0) {a a' b b' : Stage}
    (ha : SameObs a a') (hb : SameObs b b') :
    (a, b) ∈ RemRat M_T M_W t₀ → (a', b') ∈ RemRat M_T M_W t₀ := by
  simp only [RemRat, mem_setOf_eq, ← ha.1, ← hb.1, ← ha.2.1, ← ha.2.2, ← hb.2.1, ← hb.2.2]
  exact id

/-! ### 4. Main Assembly: `n8_3_of_nonreturn` -/

/-- **Node 8.3 from the explicit non-return premise `HasRemoteNonReturn`**:
matches frozen `IGBlueprint.n8_3` verbatim modulo ONLY `HasRemoteNonReturn k w v L`. -/
theorem n8_3_of_nonreturn (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (L : ℕ → ℝ)
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) (ht : ∀ s, -2 < w.total s)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (v n) (L n))
    (hnr : HasRemoteNonReturn k w v L) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w (fun n => lastLeft (v n) (L n)) J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      ∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2) := by
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hw.1.1)
  have hL_pos : ∀ n, 0 < L n := fun n => by
    have h0 : (0 : ℝ) ∈ (v n).marks := by simp [Word.marks]
    simpa using hb n 0 h0
  have hvn_ready : ∀ n, (lastLeft (v n) (L n)).ready := fun n =>
    lastLeft_ready (hw.2.1 n) (hL_pos n) (hb n)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hw.2.1 n).1)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (lastLeft (v n) (L n))) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hvn_ready n).1)
  -- Step 1: Moving-marks exact-infinity coupling `J₁` of `stageLaw k w` and `stageLaw k (v n)`
  obtain ⟨J₁, ε, hJ₁, hε, hHP1_fin, hHP1_inf⟩ := couple_moving_exact_inf k hk w v hw hd
  -- Step 2: Slowly growing cut sequence `T n`
  obtain ⟨T, hTpos, hT_top, hT_ratio, hW_fin, hW_inf⟩ := exists_slow_cut_seq hk.1 hw.1 hL
  have hT_ratio0 : Tendsto (fun n => (T n : ℝ) / (L n) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT_ratio
      (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  -- Step 3: Single-remote-mark Girsanov coupling `J₂ n`
  let e_seq : ℕ → ℝ := fun n => 4 * (-2 - w.total .left) ^ 2 * ((T n : ℝ) + 1) / (k * (L n) ^ 2)
  have hJ₂_ex : ∀ n, ∃ J₂ : Measure (Stage × Stage),
      Coupling J₂ (stageLaw k (v n)) (stageLaw k (lastLeft (v n) (L n))) ∧
      J₂ {p | ¬ (((p.1.life < ((((T n : ℝ) + 1).toNNReal : ℝ≥0) : ℝ≥0∞) ∧
          ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 4) → Align 0 p.1 p.2) ∧
        (((T n : ℝ≥0∞) < p.1.life ∧ ∀ s ≤ T n, |p.1.W s| < L n / 4) →
          (T n : ℝ≥0∞) < p.2.life ∧ ∀ u ≤ T n, p.2.η u = p.1.η u ∧ p.2.W u = p.1.W u))} ≤
      ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n))) := fun n => by
    have h1 := girsanov_remote_coupling (k := k) (L := L n) (M_T := (T n : ℝ) + 1) (M_W := L n / 4)
      hk.1 (hL_pos n) (by positivity) (by linarith [hL_pos n]) (by linarith [hL_pos n])
      (hw.2.1 n) (hb n) (t₀ := T n) (by linarith)
    have htot_eq : (v n).total .left = w.total .left := total_eq_of_moving hw n .left
    simpa only [e_seq, htot_eq] using h1
  choose J₂ hJ₂ hJ₂_err using hJ₂_ex
  -- Step 4: Glue `J₁ n` and `J₂ n` into triple law `μ₃ n`
  have hglue : ∀ n, ∃ μ₃ : Measure (Stage × Stage × Stage),
      IsProbabilityMeasure μ₃ ∧
      μ₃.map (fun t => t.1) = stageLaw k w ∧
      μ₃.map (fun t => t.2.1) = stageLaw k (v n) ∧
      μ₃.map (fun t => t.2.2) = stageLaw k (lastLeft (v n) (L n)) ∧
      Coupling (μ₃.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k (lastLeft (v n) (L n))) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        μ₃ {t | (t.1, t.2.1) ∉ E} ≤ J₁ n Eᶜ) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        μ₃ {t | (t.2.1, t.2.2) ∉ E} ≤ J₂ n Eᶜ) := fun n =>
    glue_stage_couplings_meas hk hw.1 (hw.2.1 n) (hvn_ready n) (hJ₁ n) (hJ₂ n)
  choose μ₃ hμ₃p hμ₃_1 hμ₃_2 hμ₃_3 hμ₃_13 hμ₃_12 hμ₃_23 using hglue
  let J : ℕ → Measure (Stage × Stage) := fun n => (μ₃ n).map (fun t => (t.1, t.2.2))
  have hm13 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  -- Helper: pull any `μ₃ n` a.e. continuity & positive life on all 3 coordinates
  have hGood3 : ∀ n, ∀ᵐ t ∂μ₃ n,
      (0 < t.1.life ∧ Continuous t.1.W ∧ Continuous t.1.η) ∧
      (0 < t.2.1.life ∧ Continuous t.2.1.W ∧ Continuous t.2.1.η) ∧
      (0 < t.2.2.life ∧ Continuous t.2.2.W ∧ Continuous t.2.2.η) := fun n => by
    have h1 := ae_pos_life_and_cont hk.1 hw.1
    have h2 := ae_pos_life_and_cont hk.1 (hw.2.1 n)
    have h3 := ae_pos_life_and_cont hk.1 (hvn_ready n)
    rw [← hμ₃_1 n] at h1; rw [← hμ₃_2 n] at h2; rw [← hμ₃_3 n] at h3
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
      ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h2,
      ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable h3] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  -- Transfer bounds on `AlignRat (ε n)`, `InfEqRat`, `RemRat ((T n : ℝ) + 1) (L n / 4) (T n)`
  have hμ₃_align1 : ∀ n, μ₃ n {t | (t.1, t.2.1) ∉ AlignRat (ε n)} ≤
      J₁ n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} := fun n => by
    refine (hμ₃_12 n (AlignRat (ε n)) (measurableSet_alignRat _) (fun _ _ _ _ => alignRat_sameObs _)).trans ?_
    have hcont2 : ∀ᵐ p ∂J₁ n, Continuous p.2.W ∧ Continuous p.2.η := by
      have h := ae_pos_life_and_cont hk.1 (hw.2.1 n)
      rw [← (hJ₁ n).2.2] at h
      exact (ae_of_ae_map measurable_snd.aemeasurable h).mono fun _ hp => ⟨hp.2.1, hp.2.2⟩
    refine measure_mono_ae ?_
    filter_upwards [hcont2] with p ⟨hW, hη⟩ hnot hAl
    exact hnot (mem_alignRat_of_align hW hη hAl)
  have hμ₃_inf1 : ∀ n, μ₃ n {t | (t.1, t.2.1) ∉ InfEqRat} ≤
      J₁ n {p | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} := fun n => by
    refine (hμ₃_12 n InfEqRat measurableSet_infEqRat (fun _ _ _ _ => infEqRat_sameObs)).trans ?_
    refine measure_mono fun p hnot hInf => hnot fun htop => ?_
    obtain ⟨_, hl, hηW⟩ := hInf htop
    exact ⟨hl, fun q => hηW _⟩
  have hμ₃_rem2 : ∀ n, μ₃ n {t | (t.2.1, t.2.2) ∉ RemRat ((T n : ℝ) + 1) (L n / 4) (T n)} ≤
      ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n))) := fun n => by
    refine (hμ₃_23 n (RemRat ((T n : ℝ) + 1) (L n / 4) (T n)) (measurableSet_remRat _ _ _)
      (fun _ _ _ _ => remRat_sameObs _ _ _)).trans ?_
    have hcont1 : ∀ᵐ p ∂J₂ n, Continuous p.1.W := by
      have h := ae_pos_life_and_cont hk.1 (hw.2.1 n)
      rw [← (hJ₂ n).2.1] at h
      exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun _ hp => hp.2.1
    refine (measure_mono_ae ?_).trans (hJ₂_err n)
    filter_upwards [hcont1] with p hpW hnot ⟨h1, h2⟩
    apply hnot
    refine ⟨?_, ?_⟩
    · rintro ⟨hfin, m, hm⟩
      have hfin_top : p.1.life ≠ ⊤ := (hfin.trans ENNReal.coe_lt_top).ne
      have hle_iff : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ p.1.life ↔ u ≤ p.1.life.toNNReal := fun u => by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin_top]
      have hWlt : ∀ s ≤ p.1.life.toNNReal, |p.1.W s| < L n / 4 :=
        (abs_lt_iff_rat hpW (L n / 4) p.1.life.toNNReal).2 ⟨m, fun q hq => hm q ((hle_iff _).2 hq)⟩
      obtain ⟨d, _, hd0, hlife, hagree⟩ := h1 ⟨hfin, hWlt⟩
      have hd1 : d = 1 := NNReal.coe_injective (sub_eq_zero.1 (abs_nonpos_iff.1 hd0))
      subst hd1
      simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one] at hlife hagree
      exact ⟨hlife, fun q hq => hagree _ hq⟩
    · rintro ⟨htl, m, hm⟩
      have hWlt : ∀ s ≤ T n, |p.1.W s| < L n / 4 := (abs_lt_iff_rat hpW (L n / 4) (T n)).2 ⟨m, hm⟩
      obtain ⟨htl', hagree⟩ := h2 ⟨htl, hWlt⟩
      exact ⟨htl', fun q hq => hagree _ hq⟩
  have he_lim : Tendsto e_seq atTop (𝓝 0) := by
    have hconst : Tendsto (fun n => (4 * (-2 - w.total .left) ^ 2 / k) * (((T n : ℝ) + 1) / (L n) ^ 2))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hT_ratio
    exact hconst.congr fun n => by simp only [e_seq]; ring
  have htv_lim : Tendsto (fun n => ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => √(e_seq n * Real.exp (e_seq n))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => e_seq n * Real.exp (e_seq n)) atTop (𝓝 (0 * Real.exp 0)) :=
        he_lim.mul ((Real.continuous_exp.tendsto 0).comp he_lim)
      simpa using (Real.continuous_sqrt.tendsto 0).comp h2
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  -- Helper: bound `(μ₃ n).map hm13 A` by `μ₃ n (hm13 ⁻¹' A)` using outer measure of measurable supersets
  -- Note: `Measure.map_apply_le` gives `μ (f ⁻¹' A) ≤ (μ.map f) A`, so to upper-bound `(μ.map f) A`,
  -- we show `A ⊆ S` with `MeasurableSet S` OR pass directly to `J n A ≤ J n S = μ₃ n (hm13 ⁻¹' S)`!
  -- Even better: for BOTH HighProb clauses we upper-bound `J n {p | ¬ ...}` by an explicit
  -- measurable superset `S_bad` so `J n {p | ¬ ...} ≤ J n S_bad = μ₃ n (hm13 ⁻¹' S_bad)`!
  refine ⟨J, ε, hμ₃_13, hε, ?_, ?_⟩
  · -- Clause 1: `HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2)`
    -- Use `AlignRat (ε n)` + continuity + `0 < life` (all measurable in `Stage × Stage`!)
    let ContPos : Set Stage :=
      {a : Stage | 0 < a.life ∧ decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
        decide (Continuous a.η) = true}
    have hContPos_m : MeasurableSet ContPos := by
      have hD : Measurable fun d : Drive =>
          (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
        comap_measurable _
      have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
        comap_measurable _
      exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
        (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
          (measurableSet_singleton true)).inter
          ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true)))
    have hCP_sub : ∀ n, {p : Stage × Stage | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ⊆
        (ContPos ×ˢ ContPos)ᶜ ∪ (AlignRat (ε n))ᶜ := by
      intro n ⟨a, b⟩ hnot
      by_cases hc : (a, b) ∈ ContPos ×ˢ ContPos
      · right; intro hrat
        apply hnot; intro hfin
        exact align_of_mem_alignRat (of_decide_eq_true hc.1.2.1).1 (of_decide_eq_true hc.1.2.2)
          (of_decide_eq_true hc.2.2.1).1 (of_decide_eq_true hc.2.2.2) hc.1.1 hfin hrat
      · exact Or.inl hc
    have hCP_zero : ∀ n, J n (ContPos ×ˢ ContPos)ᶜ = 0 := fun n => by
      have h1 : stageLaw k w ContPosᶜ = 0 := by
        obtain ⟨e, X, ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1.1
        rw [← hLaw.2, Measure.map_apply hXm hContPos_m.compl]
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hfg.and hE.2.2.2.2))
        rintro ⟨⟨hfrz, hgen⟩, hp⟩
        apply hω
        have hpos : 0 < (X ω).life := by
          rcases eq_or_ne (X ω).life 0 with h0 | h0
          · exact absurd (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hw.1.2
          · exact pos_iff_ne_zero.2 h0
        exact ⟨hpos, decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true (N4_3Start.eta_continuous hgen)⟩
      have h2 : stageLaw k (lastLeft (v n) (L n)) ContPosᶜ = 0 := by
        obtain ⟨e, X, ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 (hvn_ready n).1
        rw [← hLaw.2, Measure.map_apply hXm hContPos_m.compl]
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hfg.and hE.2.2.2.2))
        rintro ⟨⟨hfrz, hgen⟩, hp⟩
        apply hω
        have hpos : 0 < (X ω).life := by
          rcases eq_or_ne (X ω).life 0 with h0 | h0
          · exact absurd (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) (hvn_ready n).2
          · exact pos_iff_ne_zero.2 h0
        exact ⟨hpos, decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true (N4_3Start.eta_continuous hgen)⟩
      have hsub : (ContPos ×ˢ ContPos)ᶜ ⊆ (ContPosᶜ ×ˢ univ) ∪ (univ ×ˢ ContPosᶜ) := by
        rintro ⟨a, b⟩ h; by_cases ha : a ∈ ContPos
        · right; exact ⟨trivial, fun hb => h ⟨ha, hb⟩⟩
        · left; exact ⟨ha, trivial⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) (zero_le _)
      have ha1 : J n (ContPosᶜ ×ˢ univ) = stageLaw k w ContPosᶜ := by
        rw [← (hμ₃_13 n).2.1, Measure.map_apply measurable_fst hContPos_m.compl]; rfl
      have ha2 : J n (univ ×ˢ ContPosᶜ) = stageLaw k (lastLeft (v n) (L n)) ContPosᶜ := by
        rw [← (hμ₃_13 n).2.2, Measure.map_apply measurable_snd hContPos_m.compl]; rfl
      rw [ha1, ha2, h1, h2, add_zero]
    have hbd_ev : ∀ᶠ n in atTop, J n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ≤
        J₁ n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} +
        ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n))) +
        stageLaw k w {a | a.life < ⊤ ∧ ¬ (a.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
          ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8)} := by
      filter_upwards [(tendsto_order.1 hε).2 (1 / 2) (by norm_num)] with n hεn
      calc J n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)}
          ≤ J n (ContPos ×ˢ ContPos)ᶜ + J n (AlignRat (ε n))ᶜ :=
            (measure_mono (hCP_sub n)).trans (measure_union_le _ _)
        _ = μ₃ n (hm13 ⁻¹' (AlignRat (ε n))ᶜ) := by
            rw [hCP_zero n, zero_add, Measure.map_apply hm13 (measurableSet_alignRat _).compl]
        _ ≤ μ₃ n {t | (t.1, t.2.1) ∉ AlignRat (ε n)} +
            μ₃ n {t | (t.2.1, t.2.2) ∉ RemRat ((T n : ℝ) + 1) (L n / 4) (T n)} +
            μ₃ n {t | t.1.life < ⊤ ∧ ¬ (t.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
              ∀ s ≤ t.1.life.toNNReal, |t.1.W s| < L n / 8)} := by
            refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
            filter_upwards [hGood3 n] with t ⟨⟨hp1, hW1, hη1⟩, ⟨hp2, hW2, hη2⟩, ⟨_, hW3, hη3⟩⟩ ht_bad
            by_cases h1 : (t.1, t.2.1) ∈ AlignRat (ε n)
            · by_cases h2 : (t.2.1, t.2.2) ∈ RemRat ((T n : ℝ) + 1) (L n / 4) (T n)
              · right
                by_contra hok
                apply ht_bad
                refine mem_alignRat_of_align hW3 hη3 fun hfin => ?_
                have hAl1 := align_of_mem_alignRat hW1 hη1 hW2 hη2 hp1 hfin h1
                have hW1_ok : t.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
                    ∀ s ≤ t.1.life.toNNReal, |t.1.W s| < L n / 8 := by
                  by_contra hno; exact hok ⟨hfin, hno⟩
                have htr := align_bounds_transfer hεn.le (NNReal.coe_pos.2 (hTpos n))
                  (by linarith [hL_pos n]) hAl1 hW1_ok.1 (by simpa [div_div] using hW1_ok.2)
                have hfin2 : t.2.1.life ≠ ⊤ := (htr.1.trans ENNReal.coe_lt_top).ne
                have hle2 : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ t.2.1.life ↔ u ≤ t.2.1.life.toNNReal := fun u => by
                  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin2]
                obtain ⟨m, hm⟩ := (abs_lt_iff_rat hW2 (L n / 4) t.2.1.life.toNNReal).1 htr.2
                obtain ⟨hlife32, hrat32⟩ := h2.1 ⟨htr.1, m, fun q hq => hm q ((hle2 _).1 hq)⟩
                have hAl2 : Align 0 t.2.1 t.2.2 := by
                  refine ⟨1, one_pos, by simp, by simp [hlife32], fun u hu => ?_⟩
                  simp only [one_pow, one_mul, NNReal.coe_one, Complex.ofReal_one]
                  exact ⟨eq_of_rat_le hη3 hη2 (fun q hq => (hrat32 q ((hle2 _).2 hq)).1) u ((hle2 u).1 hu),
                    eq_of_rat_le hW3 hW2 (fun q hq => (hrat32 q ((hle2 _).2 hq)).2) u ((hle2 u).1 hu)⟩
                exact align_trans_zero hAl1 hAl2
              · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl h1)
        _ ≤ _ := by
            have h3_eq : μ₃ n {t | t.1.life < ⊤ ∧ ¬ (t.1.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
                ∀ s ≤ t.1.life.toNNReal, |t.1.W s| < L n / 8)} ≤
                stageLaw k w {a | a.life < ⊤ ∧ ¬ (a.life < (((T n : ℝ) / 4).toNNReal : ℝ≥0∞) ∧
                  ∀ s ≤ a.life.toNNReal, |a.W s| < L n / 8)} := by
              rw [← hμ₃_1 n]; exact Measure.le_map_apply measurable_fst _
            exact add_le_add (add_le_add (hμ₃_align1 n) (hμ₃_rem2 n)) h3_eq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hHP1_fin.add htv_lim).add hW_fin)
      (Eventually.of_forall fun _ => zero_le _) hbd_ev
  · -- Clause 2: `∀ B, Beyond w B → HighProb J (fun n p => p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)`
    intro B hBw
    have hB_pos : 0 < B := by
      have h0 : (0 : ℝ) ∈ w.marks := by simp [Word.marks]
      simpa using hBw 0 h0
    have hB_ev : ∀ᶠ n in atTop, Beyond (v n) B ∧ B < L n :=
      (eventually_beyond_of_moving hw hBw).and ((tendsto_atTop.1 hL (B + 1)).mono fun _ h => by linarith)
    -- Measurable superset for `¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)` at witness `t = T n`
    let ContPos : Set Stage :=
      {a : Stage | 0 < a.life ∧ decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧
        decide (Continuous a.η) = true}
    have hContPos_m : MeasurableSet ContPos := by
      have hD : Measurable fun d : Drive =>
          (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
        comap_measurable _
      have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
        comap_measurable _
      exact (measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
        (((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (hD.comp N2_3.measurable_toDrive))))
          (measurableSet_singleton true)).inter
          ((measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true)))
    let CutRat : ℕ → Set (Stage × Stage) := fun n =>
      {p | p.1.life = ⊤ →
        ((T n : ℝ≥0∞) < p.2.life ∧
          (∀ q : ℚ, (q : ℝ).toNNReal ≤ T n →
            p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal ∧
            p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal) ∧
          (∃ m : ℕ, ∀ q : ℚ, T n ≤ (q : ℝ).toNNReal →
            B + 1 / ((m : ℝ) + 1) ≤ ‖p.1.η (q : ℝ).toNNReal‖ ∧
            B + 1 / ((m : ℝ) + 1) ≤ ‖p.2.η (q : ℝ).toNNReal‖) ∧
          (p.2.life < ⊤ → PathMeasurable.endPt p.2 ∈ realPt '' Iic (-(L n))))}
    have hCutRat_m : ∀ n, MeasurableSet (CutRat n) := fun n => by
      have hray : MeasurableSet (realPt '' Iic (-(L n))) := by
        have heq : realPt '' Iic (-(L n)) = ⋃ m : ℕ, realPt '' Icc (-(L n) - (m : ℝ)) (-(L n)) := by
          ext p; simp only [mem_image, mem_Iic, mem_iUnion, mem_Icc]
          constructor
          · rintro ⟨x, hx, rfl⟩; obtain ⟨m, hm⟩ := exists_nat_ge (-(L n) - x); exact ⟨m, x, ⟨by linarith, hx⟩, rfl⟩
          · rintro ⟨m, x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        rw [heq]
        exact MeasurableSet.iUnion fun m =>
          (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.measurableSet
      have heq : CutRat n =
          {p : Stage × Stage | p.1.life ≠ ⊤} ∪
          ({p | (T n : ℝ≥0∞) < p.2.life} ∩
            (⋂ q : ℚ, {p | ¬ ((q : ℝ).toNNReal ≤ T n)} ∪
              ({p | p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal} ∩
               {p | p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal})) ∩
            (⋃ m : ℕ, ⋂ q : ℚ, {p | ¬ (T n ≤ (q : ℝ).toNNReal)} ∪
              ({p | B + 1 / ((m : ℝ) + 1) ≤ ‖p.1.η (q : ℝ).toNNReal‖} ∩
               {p | B + 1 / ((m : ℝ) + 1) ≤ ‖p.2.η (q : ℝ).toNNReal‖})) ∩
            ({p | ¬ (p.2.life < ⊤)} ∪ {p | PathMeasurable.endPt p.2 ∈ realPt '' Iic (-(L n))})) := by
        ext p; simp only [CutRat, mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, imp_iff_not_or]
      rw [heq]
      refine (measurableSet_eq_fun (PathMeasurable.measurable_life.comp measurable_fst) measurable_const).compl.union ?_
      refine (((measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_snd)).inter
        (MeasurableSet.iInter fun q => (MeasurableSet.const _).union
          ((measurableSet_eq_fun ((PathMeasurable.measurable_eta_at _).comp measurable_fst)
              ((PathMeasurable.measurable_eta_at _).comp measurable_snd)).inter
            (measurableSet_eq_fun ((measurable_stage_W _).comp measurable_fst)
              ((measurable_stage_W _).comp measurable_snd))))).inter
        (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => (MeasurableSet.const _).union
          ((measurableSet_le measurable_const (((PathMeasurable.measurable_eta_at _).comp measurable_fst).norm)).inter
            (measurableSet_le measurable_const (((PathMeasurable.measurable_eta_at _).comp measurable_snd).norm))))).inter
        ((measurableSet_lt (PathMeasurable.measurable_life.comp measurable_snd) measurable_const).compl.union
          ((PathMeasurable.measurable_endPt.comp measurable_snd) hray))
    -- Note: on continuous `a, b`, `∀ u ≥ T n, B < ‖a.η u‖` with `a.η u → ∞` (or frozen after finite life)
    -- implies `∃ m, ∀ u ≥ T n, B + 1/(m+1) ≤ ‖a.η u‖`!
    -- Even simpler: check `CutRat n ∩ (ContPos ×ˢ ContPos) ⊆ {p | p.1.life = ⊤ → CommonCut B (L n) p.1 p.2}`!
    have hCut_sub : ∀ n, (ContPos ×ˢ ContPos) ∩ CutRat n ⊆
        {p | p.1.life = ⊤ → CommonCut B (L n) p.1 p.2} := by
      intro n ⟨a, b⟩ ⟨⟨hcA, hcB⟩, hcr⟩ htop
      have haW : Continuous a.W := (of_decide_eq_true hcA.2.1).1
      have haη : Continuous a.η := of_decide_eq_true hcA.2.2
      have hbW : Continuous b.W := (of_decide_eq_true hcB.2.1).1
      have hbη : Continuous b.η := of_decide_eq_true hcB.2.2
      obtain ⟨htb, hagree, ⟨m, hm⟩, hend⟩ := hcr htop
      have hge_of_rat : ∀ {f : ℝ≥0 → ℂ} (hf : Continuous f),
          (∀ q : ℚ, T n ≤ (q : ℝ).toNNReal → B + 1 / ((m : ℝ) + 1) ≤ ‖f (q : ℝ).toNNReal‖) →
          ∀ u : ℝ≥0, T n ≤ u → B < ‖f u‖ := fun {f} hf hrf u hu => by
        have hseq : ∀ j : ℕ, ∃ q : ℚ, (u : ℝ) < q ∧ (q : ℝ) < (u : ℝ) + 1 / ((j : ℝ) + 1) := fun j =>
          exists_rat_btwn (lt_add_of_pos_right (u : ℝ) (by positivity))
        choose q hq1 hq2 using hseq
        have htend : Tendsto (fun j => (q j : ℝ).toNNReal) atTop (𝓝 u) := by
          rw [← NNReal.tendsto_coe]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
            (fun j => by rw [Real.coe_toNNReal _ (u.2.trans (hq1 j).le)]; exact (hq1 j).le)
            (fun j => by rw [Real.coe_toNNReal _ (u.2.trans (hq1 j).le)]; exact (hq2 j).le)
        have hle : B + 1 / ((m : ℝ) + 1) ≤ ‖f u‖ :=
          le_of_tendsto ((continuous_norm.comp hf).tendsto u |>.comp htend)
            (Eventually.of_forall fun j => hrf (q j) (hu.trans (by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (u.2.trans (hq1 j).le)]; exact (hq1 j).le)))
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      refine ⟨T n, hTpos n, htb,
        fun u hu => ⟨eq_of_rat_le haη hbη (fun q hq => (hagree q hq).1) u hu,
          eq_of_rat_le haW hbW (fun q hq => (hagree q hq).2) u hu⟩,
        fun u hu => ⟨hge_of_rat haη (fun q hq => (hm q hq).1) u hu,
          hge_of_rat hbη (fun q hq => (hm q hq).2) u hu⟩,
        fun hfin => ?_⟩
      obtain ⟨x, hxL, hx⟩ := hend hfin
      rw [PathMeasurable.endPt_eq hbη] at hx
      exact ⟨x, hxL, hx.symm⟩
    -- Notice: for `B' := B + 1`, `Beyond w (B + 1)` also holds! Using `B + 1` gives uniform gap `1` (`m = 0`)!
    have hBw1 : Beyond w (B + 1) := fun x hx => (hBw x hx).trans (lt_add_one B)
    have hret_w : Tendsto (fun n => stageLaw k w
        {a | a.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖a.η u‖ ≤ B + 1}) atTop (𝓝 0) :=
      tendsto_return_zero_of_inf hk.1 hw.1 hT_top (B + 1)
    have hret_v : Tendsto (fun n => stageLaw k (lastLeft (v n) (L n))
        {b | (T n : ℝ≥0∞) < b.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖b.η u‖ ≤ B + 1}) atTop (𝓝 0) :=
      hnr T hT_top hT_ratio0 (B + 1) hBw1
    have hCP_zero : ∀ n, J n (ContPos ×ˢ ContPos)ᶜ = 0 := fun n => by
      have h1 : stageLaw k w ContPosᶜ = 0 := by
        obtain ⟨e, X, ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1.1
        rw [← hLaw.2, Measure.map_apply hXm hContPos_m.compl]
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hfg.and hE.2.2.2.2))
        rintro ⟨⟨hfrz, hgen⟩, hp⟩
        apply hω
        have hpos : 0 < (X ω).life := by
          rcases eq_or_ne (X ω).life 0 with h0 | h0
          · exact absurd (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) hw.1.2
          · exact pos_iff_ne_zero.2 h0
        exact ⟨hpos, decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true (N4_3Start.eta_continuous hgen)⟩
      have h2 : stageLaw k (lastLeft (v n) (L n)) ContPosᶜ = 0 := by
        obtain ⟨e, X, ⟨hXm, ⟨F, Bw, hP, hE⟩, hfg⟩, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 (hvn_ready n).1
        rw [← hLaw.2, Measure.map_apply hXm hContPos_m.compl]
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hfg.and hE.2.2.2.2))
        rintro ⟨⟨hfrz, hgen⟩, hp⟩
        apply hω
        have hpos : 0 < (X ω).life := by
          rcases eq_or_ne (X ω).life 0 with h0 | h0
          · exact absurd (hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0) (hvn_ready n).2
          · exact pos_iff_ne_zero.2 h0
        exact ⟨hpos, decide_eq_true ⟨hfrz.1, hfrz.2.1⟩, decide_eq_true (N4_3Start.eta_continuous hgen)⟩
      have hsub : (ContPos ×ˢ ContPos)ᶜ ⊆ (ContPosᶜ ×ˢ univ) ∪ (univ ×ˢ ContPosᶜ) := by
        rintro ⟨a, b⟩ h; by_cases ha : a ∈ ContPos
        · right; exact ⟨trivial, fun hb => h ⟨ha, hb⟩⟩
        · left; exact ⟨ha, trivial⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) (zero_le _)
      have ha1 : J n (ContPosᶜ ×ˢ univ) = stageLaw k w ContPosᶜ := by
        rw [← (hμ₃_13 n).2.1, Measure.map_apply measurable_fst hContPos_m.compl]; rfl
      have ha2 : J n (univ ×ˢ ContPosᶜ) = stageLaw k (lastLeft (v n) (L n)) ContPosᶜ := by
        rw [← (hμ₃_13 n).2.2, Measure.map_apply measurable_snd hContPos_m.compl]; rfl
      rw [ha1, ha2, h1, h2, add_zero]
    have hbd_ev : ∀ᶠ n in atTop, J n {p | ¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)} ≤
        J₁ n {p | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} +
        ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n))) +
        stageLaw k w {a | a.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |a.W s|} +
        stageLaw k w {a | a.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖a.η u‖ ≤ B + 1} +
        stageLaw k (lastLeft (v n) (L n)) {b | (T n : ℝ≥0∞) < b.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖b.η u‖ ≤ B + 1} := by
      filter_upwards [hB_ev] with n ⟨hBvn, hBLn⟩
      have hsub_compl : {p : Stage × Stage | ¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)} ⊆
          (ContPos ×ˢ ContPos)ᶜ ∪ (CutRat n)ᶜ := by
        intro p hp; by_cases hc : p ∈ ContPos ×ˢ ContPos
        · right; intro hcr; exact hp (hCut_sub n ⟨hc, hcr⟩)
        · exact Or.inl hc
      have hae_end : ∀ᵐ t ∂μ₃ n, ∀ s : ℝ≥0, (s : ℝ≥0∞) < t.2.2.life → t.2.2.life < ⊤ →
          (∀ u : ℝ≥0, s ≤ u → B < ‖t.2.2.η u‖) → ∃ x : ℝ, x ≤ -(L n) ∧ t.2.2.endPoint = realPt x := by
        have h := ae_endPoint_le_neg_L hk.1 hB_pos hBLn (hw.2.1 n) hBvn
          (fun s => by rw [total_eq_of_moving hw n s]; exact ht s)
        rw [← hμ₃_3 n] at h
        exact ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable h
      calc J n {p | ¬ (p.1.life = ⊤ → CommonCut B (L n) p.1 p.2)}
          ≤ J n (ContPos ×ˢ ContPos)ᶜ + J n (CutRat n)ᶜ :=
            (measure_mono hsub_compl).trans (measure_union_le _ _)
        _ = μ₃ n (hm13 ⁻¹' (CutRat n)ᶜ) := by
            rw [hCP_zero n, zero_add, Measure.map_apply hm13 (hCutRat_m n).compl]
        _ ≤ μ₃ n {t | (t.1, t.2.1) ∉ InfEqRat} +
            μ₃ n {t | (t.2.1, t.2.2) ∉ RemRat ((T n : ℝ) + 1) (L n / 4) (T n)} +
            μ₃ n {t | t.1.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |t.1.W s|} +
            μ₃ n {t | t.1.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖t.1.η u‖ ≤ B + 1} +
            μ₃ n {t | (T n : ℝ≥0∞) < t.2.2.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖t.2.2.η u‖ ≤ B + 1} := by
            refine (measure_mono_ae ?_).trans ?_
            · filter_upwards [hGood3 n, hae_end] with t ⟨⟨_, hW1, hη1⟩, ⟨_, hW2, hη2⟩, ⟨_, _, hη3⟩⟩ hend ht_bad
              by_cases h1 : (t.1, t.2.1) ∈ InfEqRat
              · by_cases h2 : (t.2.1, t.2.2) ∈ RemRat ((T n : ℝ) + 1) (L n / 4) (T n)
                · by_cases h3 : t.1.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |t.1.W s|
                  · exact Or.inl (Or.inl (Or.inr h3))
                  · by_cases h4 : t.1.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖t.1.η u‖ ≤ B + 1
                    · exact Or.inl (Or.inr h4)
                    · right
                      by_contra h5
                      apply ht_bad
                      intro htop
                      obtain ⟨hl2, hrat12⟩ := h1 htop
                      have hW1_lt : ∀ s ≤ T n, |t.1.W s| < L n / 4 := fun s hs => by
                        by_contra hge; exact h3 ⟨htop, s, hs, le_of_not_gt hge⟩
                      have hW2_eq : t.1.W = t.2.1.W := eq_of_rat hW1 hW2 (fun q => (hrat12 q).2)
                      have hW2_lt : ∀ s ≤ T n, |t.2.1.W s| < L n / 4 := fun s hs => by
                        rw [← hW2_eq]; exact hW1_lt s hs
                      obtain ⟨mW, hmW⟩ := (abs_lt_iff_rat hW2 (L n / 4) (T n)).1 hW2_lt
                      obtain ⟨htb, hrat23⟩ := h2.2 ⟨hl2 ▸ ENNReal.coe_lt_top, mW, hmW⟩
                      have hfar1 : ∀ u : ℝ≥0, T n ≤ u → B + 1 < ‖t.1.η u‖ := fun u hu => by
                        by_contra hle; exact h4 ⟨htop, u, hu, le_of_not_gt hle⟩
                      have hfar3 : ∀ u : ℝ≥0, T n ≤ u → B + 1 < ‖t.2.2.η u‖ := fun u hu => by
                        by_contra hle; exact h5 ⟨htb, u, hu, le_of_not_gt hle⟩
                      refine ⟨htb,
                        fun q hq => ⟨(hrat12 q).1.trans (hrat23 q hq).1.symm,
                          (hrat12 q).2.trans (hrat23 q hq).2.symm⟩,
                        ⟨0, fun q hq => by
                          simp only [Nat.cast_zero, zero_add, div_one]
                          exact ⟨(hfar1 _ hq).le, (hfar3 _ hq).le⟩⟩,
                        fun hfin => ?_⟩
                      obtain ⟨x, hxL, hx⟩ := hend (T n) htb hfin (fun u hu => lt_trans (lt_add_one B) (hfar3 u hu))
                      rw [PathMeasurable.endPt_eq hη3]
                      exact ⟨x, hxL, hx.symm⟩
                · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
              · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
            · exact (measure_union_le _ _).trans (add_le_add_right
                ((measure_union_le _ _).trans (add_le_add_right
                  ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)) _)
        _ ≤ _ := by
            have h3_le : μ₃ n {t | t.1.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |t.1.W s|} ≤
                stageLaw k w {a | a.life = ⊤ ∧ ∃ s ≤ T n, L n / 4 ≤ |a.W s|} := by
              rw [← hμ₃_1 n]; exact Measure.le_map_apply measurable_fst _
            have h4_le : μ₃ n {t | t.1.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖t.1.η u‖ ≤ B + 1} ≤
                stageLaw k w {a | a.life = ⊤ ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖a.η u‖ ≤ B + 1} := by
              rw [← hμ₃_1 n]; exact Measure.le_map_apply measurable_fst _
            have h5_le : μ₃ n {t | (T n : ℝ≥0∞) < t.2.2.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖t.2.2.η u‖ ≤ B + 1} ≤
                stageLaw k (lastLeft (v n) (L n))
                  {b | (T n : ℝ≥0∞) < b.life ∧ ∃ u : ℝ≥0, T n ≤ u ∧ ‖b.η u‖ ≤ B + 1} := by
              rw [← hμ₃_3 n]; exact Measure.le_map_apply (measurable_snd.comp measurable_snd) _
            exact add_le_add (add_le_add (add_le_add (add_le_add (hμ₃_inf1 n) (hμ₃_rem2 n)) h3_le) h4_le) h5_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (((hHP1_inf.add htv_lim).add hW_inf).add hret_w).add hret_v)
      (Eventually.of_forall fun _ => zero_le _) hbd_ev

end IGBlueprint.Lib.N8_3
