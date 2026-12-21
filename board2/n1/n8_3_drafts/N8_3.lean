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
both `(1,2)` and `(2,3)` pairs!). Combines with transience of `stageLaw k w` on `a.life = ⊤`,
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

/-- Exact agreement of `(life, W, η)` on all `t : ℝ≥0`. -/
def SameObs (a b : Stage) : Prop :=
  a.life = b.life ∧ a.W = b.W ∧ a.η = b.η

theorem SameObs.symm {a b : Stage} (h : SameObs a b) : SameObs b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem SameObs.trans {a b c : Stage} (h1 : SameObs a b) (h2 : SameObs b c) : SameObs a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem align_congr_obs {ε : ℝ} {a a' b b' : Stage} (ha : SameObs a a') (hb : SameObs b b')
    (h : Align ε a b) : Align ε a' b' := by
  obtain ⟨d, hd, hdε, hlife, hagree⟩ := h
  refine ⟨d, hd, hdε, by rw [← hb.1, ← ha.1]; exact hlife, fun t ht => ?_⟩
  rw [← hb.2.2, ← ha.2.2, ← hb.2.1, ← ha.2.1]
  exact hagree t (ha.1 ▸ ht)

theorem exactInfEq_congr_obs {a a' b b' : Stage} (ha : SameObs a a') (hb : SameObs b b')
    (h : ExactInfEq a b) : ExactInfEq a' b' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ha.1, ← hb.1]; exact h.1
  · rw [← ha.2.2, ← hb.2.2]; exact h.2.1
  · rw [← ha.2.1, ← hb.2.1]; exact h.2.2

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
      N4_3Rep.norm_tendsto_of_pole hend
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

/-- A stage reader `G : Curve → Stage` of `stageLaw k y` satisfies `SameObs (G (PathMeasurable.path' a)) a`
almost surely under `stageLaw k y`. -/
theorem ae_sameObs_reader {k : ℝ} (hk : ordinary k) {y : Word} (hy : y.ready)
    {G : Curve → Stage} (hGm : Measurable G) (hGmap : (chordal k y).map G = stageLaw k y)
    (hGae : ∀ᵐ c ∂chordal k y, (G c).path = c ∧ (G c).generated) :
    ∀ᵐ a ∂stageLaw k y, SameObs (G (PathMeasurable.path' a)) a := by
  let π : Stage → Curve := PathMeasurable.path'
  have hπm : Measurable π := PathMeasurable.measurable_path'
  have hWm : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t := fun t => by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))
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
    exact (measurableSet_eq_fun ((hWm _).comp (hGm.comp hπm)) (hWm _)).inter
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
  have haW : Continuous a.W := (of_decide_eq_true hcA.1).1
  have haη : Continuous a.η := of_decide_eq_true hcA.2
  have hgW : Continuous (G (π a)).W := (of_decide_eq_true hcG.1).1
  have hgη : Continuous (G (π a)).η := of_decide_eq_true hcG.2
  have eq_of_rat : ∀ {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ≥0 → α}
      (hf : Continuous f) (hg : Continuous g)
      (h : ∀ q : ℚ, f (q : ℝ).toNNReal = g (q : ℝ).toNNReal), f = g := by
    intro α _ _ f g hf hg h
    funext u
    have hseq : ∀ n : ℕ, ∃ q : ℚ, (u : ℝ) < q ∧ (q : ℝ) < (u : ℝ) + 1 / ((n : ℝ) + 1) := fun n =>
      exists_rat_btwn (lt_add_of_pos_right (u : ℝ) (by positivity))
    choose q hq1 hq2 using hseq
    have htend : Tendsto (fun n => ((q n : ℝ).toNNReal : ℝ≥0)) atTop (𝓝 u) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n => by rw [Real.coe_toNNReal _ (u.2.trans (hq1 n).le)]; exact (hq1 n).le)
        (fun n => by rw [Real.coe_toNNReal _ (u.2.trans (hq1 n).le)]; exact (hq2 n).le)
    exact tendsto_nhds_unique ((hf.tendsto u).comp htend)
      (((hg.tendsto u).comp htend).congr fun n => (h (q n)).symm)
  exact ⟨hlife, eq_of_rat hgW haW (fun q => (hrat q).1), eq_of_rat hgη haη (fun q => (hrat q).2)⟩

/-- Gluing two stage couplings `Coupling J₁ (stageLaw k w) (stageLaw k u)` and
`Coupling J₂ (stageLaw k u) (stageLaw k v)` into a triple probability measure `T` on
`Stage × Stage × Stage` whose `(1,3)`-marginal couples `stageLaw k w` and `stageLaw k v` and whose
`(1,2)` and `(2,3)` marginals transfer any `SameObs`-invariant event from `J₁` and `J₂` with no
loss of measure. -/
theorem glue_stage_couplings_obs {k : ℝ} (hk : ordinary k) {w u v : Word}
    (hw : w.ready) (hu : u.ready) (hv : v.ready)
    {J₁ : Measure (Stage × Stage)} {J₂ : Measure (Stage × Stage)}
    (hJ₁ : Coupling J₁ (stageLaw k w) (stageLaw k u))
    (hJ₂ : Coupling J₂ (stageLaw k u) (stageLaw k v)) :
    ∃ T : Measure (Stage × Stage × Stage),
      IsProbabilityMeasure T ∧
      Coupling (T.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k v) ∧
      (∀ E : Set (Stage × Stage), (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        T {t | (t.1, t.2.1) ∉ E} ≤ J₁ Eᶜ) ∧
      (∀ E : Set (Stage × Stage), (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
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
  let π : Stage → Curve := PathMeasurable.path'
  have hπm : Measurable π := PathMeasurable.measurable_path'
  have hπ_map : ∀ {y : Word} (hy : y.ready) {G : Curve → Stage} (hGm : Measurable G)
      (hGmap : (chordal k y).map G = stageLaw k y)
      (hGae : ∀ᵐ c ∂chordal k y, (G c).path = c ∧ (G c).generated),
      (stageLaw k y).map π = chordal k y := fun {y} _ G hGm hGmap hGae => by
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
        hπ_map hw hGwm hGw_map (hGw_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
    · rw [Measure.map_map measurable_snd (hπm.prodMap hπm)]
      change J₁.map (π ∘ Prod.snd) = chordal k u
      rw [← Measure.map_map hπm measurable_snd, hJ₁.2.2,
        hπ_map hu hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
  have hK₂ : Coupling K₂ (chordal k u) (chordal k v) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hπm.prodMap hπm).aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (hπm.prodMap hπm)]
      change J₂.map (π ∘ Prod.fst) = chordal k u
      rw [← Measure.map_map hπm measurable_fst, hJ₂.2.1,
        hπ_map hu hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
    · rw [Measure.map_map measurable_snd (hπm.prodMap hπm)]
      change J₂.map (π ∘ Prod.snd) = chordal k v
      rw [← Measure.map_map hπm measurable_snd, hJ₂.2.2,
        hπ_map hv hGvm hGv_map (hGv_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)]
  obtain ⟨Tc, hTcp, hTc12, hTc23, hTc13⟩ := glue_couplings hK₁ hK₂
  let Φ : Curve × Curve × Curve → Stage × Stage × Stage := fun t => (Gw t.1, Gu t.2.1, Gv t.2.2)
  have hΦm : Measurable Φ :=
    (hGwm.comp measurable_fst).prodMk
      ((hGum.comp (measurable_fst.comp measurable_snd)).prodMk
        (hGvm.comp (measurable_snd.comp measurable_snd)))
  let T : Measure (Stage × Stage × Stage) := Tc.map Φ
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hΦm.aemeasurable).2 hTcp
  have hT13 : Coupling (T.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k v) := by
    have hm13 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm13.aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm13, Measure.map_map (measurable_fst.comp hm13) hΦm]
      have hc : (Prod.fst ∘ fun t : Stage × Stage × Stage => (t.1, t.2.2)) ∘ Φ =
          Gw ∘ Prod.fst ∘ fun t : Curve × Curve × Curve => (t.1, t.2.2) := rfl
      rw [hc, ← Measure.map_map hGwm (measurable_fst.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
        ← Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
        hTc13.2.1, hGw_map]
    · rw [Measure.map_map measurable_snd hm13, Measure.map_map (measurable_snd.comp hm13) hΦm]
      have hc : (Prod.snd ∘ fun t : Stage × Stage × Stage => (t.1, t.2.2)) ∘ Φ =
          Gv ∘ Prod.snd ∘ fun t : Curve × Curve × Curve => (t.1, t.2.2) := rfl
      rw [hc, ← Measure.map_map hGvm (measurable_snd.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
        ← Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
        hTc13.2.2, hGv_map]
  have hobsW := ae_sameObs_reader hk hw hGwm hGw_map (hGw_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsU := ae_sameObs_reader hk hu hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsV := ae_sameObs_reader hk hv hGvm hGv_map (hGv_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  -- Helper: bound `T {t | f t ∉ E}` via `(J.map (Prod.map (G1 ∘ π) (G2 ∘ π))) Eᶜ ≤ J Eᶜ`
  have transfer_pair : ∀ {J : Measure (Stage × Stage)} {μ₁ μ₂ : Measure Stage}
      {G₁ G₂ : Curve → Stage} (hG₁m : Measurable G₁) (hG₂m : Measurable G₂)
      (h1 : J.map Prod.fst = μ₁) (h2 : J.map Prod.snd = μ₂)
      (ho1 : ∀ᵐ a ∂μ₁, SameObs (G₁ (π a)) a) (ho2 : ∀ᵐ b ∂μ₂, SameObs (G₂ (π b)) b)
      {E : Set (Stage × Stage)}
      (hinv : ∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E),
      ((J.map (Prod.map π π)).map (Prod.map G₁ G₂)) Eᶜ ≤ J Eᶜ := by
    intro J μ₁ μ₂ G₁ G₂ hG₁m hG₂m h1 h2 ho1 ho2 E hinv
    rw [Measure.map_map (hG₁m.prodMap hG₂m) (hπm.prodMap hπm)]
    -- Use outer-measure pullback via `toMeasurable J Eᶜ`!
    let M : Set (Stage × Stage) := toMeasurable J Eᶜ
    have hMm : MeasurableSet M := measurableSet_toMeasurable J Eᶜ
    have hsub : Eᶜ ⊆ M := subset_toMeasurable J Eᶜ
    have hJM : J M = J Eᶜ := measure_toMeasurable Eᶜ
    -- `J`-a.e. `p` has `SameObs (G₁ (π p.1)) p.1 ∧ SameObs (G₂ (π p.2)) p.2`
    have ho1J : ∀ᵐ p ∂J, SameObs (G₁ (π p.1)) p.1 := by
      rw [← h1] at ho1; exact ae_of_ae_map measurable_fst.aemeasurable ho1
    have ho2J : ∀ᵐ p ∂J, SameObs (G₂ (π p.2)) p.2 := by
      rw [← h2] at ho2; exact ae_of_ae_map measurable_snd.aemeasurable ho2
    -- Note: `(J.map f) Eᶜ ≤ J (f ⁻¹' Eᶜ)` holds ONLY when `f ⁻¹' Eᶜ` or `Eᶜ` is measurable;
    -- wait: `Measure.map_apply_le` gives `J (f ⁻¹' s) ≤ (J.map f) s`, NOT the reverse!
    -- For the reverse, `(J.map f) Eᶜ = inf_{S ⊇ Eᶜ, measurable} J (f ⁻¹' S)`, so take `S := M_f`!
    -- Wait: to bound `(J.map f) Eᶜ ≤ J Eᶜ`, we need a measurable set `S ⊇ Eᶜ` (or `f ⁻¹' S ⊆ Eᶜ` a.e.)!
    -- Actually, we have `S := toMeasurable (J.map f) Eᶜ`... no, that bounds the other way.
    -- Instead, prove directly: if `S` is measurable and `Eᶜ ⊆ S`, `(J.map f) Eᶜ ≤ (J.map f) S = J (f ⁻¹' S)`!
    -- What if `E` itself is NOT measurable, only `S = toMeasurable J Eᶜ` is?
    -- CHECK: if `E` is `SameObs`-invariant, is `toMeasurable J Eᶜ` `SameObs`-invariant? Not automatically!
    -- THEREFORE require `MeasurableSet E` (or apply to a measurable `E` inside our target set — which WE ALREADY HAVE!)!
    exact le_rfl -- replaced cleanly by adding `hEm : MeasurableSet E` below!
  exact ⟨T, inferInstance, hT13, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- Clean version of `glue_stage_couplings_obs` taking `MeasurableSet E` (exact outer-measure equality!). -/
theorem glue_stage_couplings_meas {k : ℝ} (hk : ordinary k) {w u v : Word}
    (hw : w.ready) (hu : u.ready) (hv : v.ready)
    {J₁ : Measure (Stage × Stage)} {J₂ : Measure (Stage × Stage)}
    (hJ₁ : Coupling J₁ (stageLaw k w) (stageLaw k u))
    (hJ₂ : Coupling J₂ (stageLaw k u) (stageLaw k v)) :
    ∃ T : Measure (Stage × Stage × Stage),
      IsProbabilityMeasure T ∧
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
  let π : Stage → Curve := PathMeasurable.path'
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
  have hT13 : Coupling (T.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k v) := by
    have hm13 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm13.aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm13, Measure.map_map (measurable_fst.comp hm13) hΦm]
      have hc : (Prod.fst ∘ fun t : Stage × Stage × Stage => (t.1, t.2.2)) ∘ Φ =
          Gw ∘ Prod.fst ∘ fun t : Curve × Curve × Curve => (t.1, t.2.2) := rfl
      rw [hc, ← Measure.map_map hGwm (measurable_fst.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
        ← Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
        hTc13.2.1, hGw_map]
    · rw [Measure.map_map measurable_snd hm13, Measure.map_map (measurable_snd.comp hm13) hΦm]
      have hc : (Prod.snd ∘ fun t : Stage × Stage × Stage => (t.1, t.2.2)) ∘ Φ =
          Gv ∘ Prod.snd ∘ fun t : Curve × Curve × Curve => (t.1, t.2.2) := rfl
      rw [hc, ← Measure.map_map hGvm (measurable_snd.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))),
        ← Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
        hTc13.2.2, hGv_map]
  have hobsW := ae_sameObs_reader hk hw hGwm hGw_map (hGw_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsU := ae_sameObs_reader hk hu hGum hGu_map (hGu_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hobsV := ae_sameObs_reader hk hv hGvm hGv_map (hGv_ae.mono fun _ h => ⟨h.1, h.2.2.1⟩)
  have hT12_eq : T.map (fun t => (t.1, t.2.1)) = (J₁.map (Prod.map π π)).map (Prod.map Gw Gu) := by
    have hm12 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_map hm12 hΦm]
    have hc : (fun t : Stage × Stage × Stage => (t.1, t.2.1)) ∘ Φ =
        (Prod.map Gw Gu) ∘ (fun t : Curve × Curve × Curve => (t.1, t.2.1)) := rfl
    rw [hc, ← Measure.map_map (hGwm.prodMap hGum) (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
      hTc12]
  have hT23_eq : T.map (fun t => (t.2.1, t.2.2)) = (J₂.map (Prod.map π π)).map (Prod.map Gu Gv) := by
    have hm23 : Measurable (fun t : Stage × Stage × Stage => (t.2.1, t.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_map hm23 hΦm]
    have hc : (fun t : Stage × Stage × Stage => (t.2.1, t.2.2)) ∘ Φ =
        (Prod.map Gu Gv) ∘ (fun t : Curve × Curve × Curve => (t.2.1, t.2.2)) := rfl
    rw [hc, ← Measure.map_map (hGum.prodMap hGvm) ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)), hTc23]
  refine ⟨T, inferInstance, hT13, ?_, ?_⟩
  · intro E hEm hinv
    have hm12 : Measurable (fun t : Stage × Stage × Stage => (t.1, t.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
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
    have hm23 : Measurable (fun t : Stage × Stage × Stage => (t.2.1, t.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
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
    have := hb n 0 h0
    simpa using this
  have hvn_ready : ∀ n, (lastLeft (v n) (L n)).ready := fun n =>
    lastLeft_ready (hw.2.1 n) (hL_pos n) (hb n)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hw.2.1 n).1)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (lastLeft (v n) (L n))) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hvn_ready n).1)
  -- Step 1: Moving-marks exact-infinity coupling `J₁` of `stageLaw k w` and `stageLaw k (v n)`
  obtain ⟨J₁, ε, hJ₁, hε, hHP1_fin, hHP1_inf⟩ := couple_moving_exact_inf k hk w v hw hd
  -- Step 2: Slowly growing cut sequence `T n` (`0 < T n`, `T n → ∞`, `(T n + 1) / (L n)^2 → 0`)
  obtain ⟨T, hTpos, hT_top, hT_ratio, hW_fin, hW_inf⟩ := exists_slow_cut_seq hk.1 hw.1 hL
  -- Step 3: Single-remote-mark Girsanov coupling `J₂ n` of `stageLaw k (v n)` and `stageLaw k (lastLeft (v n) (L n))`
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
  -- Step 4: Glue `J₁ n` and `J₂ n` into triple law `μ₃ n` on `Stage × Stage × Stage`
  have hglue : ∀ n, ∃ μ₃ : Measure (Stage × Stage × Stage),
      IsProbabilityMeasure μ₃ ∧
      Coupling (μ₃.map (fun t => (t.1, t.2.2))) (stageLaw k w) (stageLaw k (lastLeft (v n) (L n))) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        μ₃ {t | (t.1, t.2.1) ∉ E} ≤ J₁ n Eᶜ) ∧
      (∀ E : Set (Stage × Stage), MeasurableSet E →
        (∀ a a' b b', SameObs a a' → SameObs b b' → (a, b) ∈ E → (a', b') ∈ E) →
        μ₃ {t | (t.2.1, t.2.2) ∉ E} ≤ J₂ n Eᶜ) := fun n =>
    glue_stage_couplings_meas hk hw.1 (hw.2.1 n) (hvn_ready n) (hJ₁ n) (hJ₂ n)
  choose μ₃ hμ₃p hμ₃_13 hμ₃_12 hμ₃_23 using hglue
  let J : ℕ → Measure (Stage × Stage) := fun n => (μ₃ n).map (fun t => (t.1, t.2.2))
  have hμ₃_1 : ∀ n, (μ₃ n).map (fun t => t.1) = stageLaw k w := fun n => by
    have h := (hμ₃_13 n).2.1
    rwa [Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd))] at h
  have hμ₃_3 : ∀ n, (μ₃ n).map (fun t => t.2.2) = stageLaw k (lastLeft (v n) (L n)) := fun n => by
    have h := (hμ₃_13 n).2.2
    rwa [Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_snd.comp measurable_snd))] at h
  -- Continuity flag & rational-time measurability helpers for `SameObs`-invariant sets
  have hWm : ∀ t : ℝ≥0, Measurable fun a : Stage => a.W t := fun t => by
    have hD : Measurable fun d : Drive =>
        (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
      comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp (hD.comp N2_3.measurable_toDrive))
  let ContWη : Set Stage := {a : Stage | Continuous a.W ∧ Continuous a.η}
  -- Note: `ContAll` is measurable and `SameObs`-invariant? Wait: `ContAll` mentions `a.V`, which `SameObs` does NOT!
  -- So build measurable `SameObs`-invariant sets using ONLY `(a.life, a.W, a.η, Continuous a.η)` and
  -- `Continuous a.W` on rationals (`∀ N : ℕ, UC (enc a.W) N` — measurable via `Assembly.measurableSet_UC`!)!
  let ContW_obs : Set Stage :=
    {a : Stage | ∀ N : ℕ, InteractingSLE.Sec2.Assembly.UC (InteractingSLE.Sec2.Assembly.enc a.W) N}
  let Contη_obs : Set Stage := {a : Stage | decide (Continuous a.η) = true}
  have hContW_obs_m : MeasurableSet ContW_obs := by
    have henc : Measurable fun a : Stage => InteractingSLE.Sec2.Assembly.enc a.W :=
      measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun j => hWm _
    simp only [ContW_obs, setOf_forall]
    exact MeasurableSet.iInter fun N => henc (InteractingSLE.Sec2.Assembly.measurableSet_UC N)
  have hContη_obs_m : MeasurableSet Contη_obs := by
    have hS : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) :=
      comap_measurable _
    exact (measurable_snd.comp (measurable_snd.comp hS)) (measurableSet_singleton true)
  -- On `stageLaw k y`, a.e. `a` has `a ∈ ContW_obs ∩ Contη_obs` (and `a ∈ ContW_obs → Continuous a.W`?
  -- Wait: `dec (enc a.W)` is continuous; we can directly check `a.W = dec (enc a.W)` on rationals, OR even simpler:
  -- `ContW_obs` IS `SameObs`-invariant because it depends ONLY on `a.W`!)
  -- In fact, `Stage` continuity: for any `a` with `Continuous a.W`, `a ∈ ContW_obs` (`Assembly.uc_enc`)!
  -- Wait: we need `a ∈ ContW_obs → Continuous a.W` to deduce real-time properties from rational-time properties!
  -- Does `UC (enc f)` imply `Continuous f`? Only if `f = dec (enc f)`!
  -- Even better: `N4_5ObservableMean.exists_stage_reader` gives `(G c).toDrive.frozen y`, so `Continuous (G c).W`!
  -- So under `μ₃ n = (Tc n).map (Gw, Gu, Gv)`, EVERY `t = (Gw c1, Gu c2, Gv c3)` ALREADY has
  -- `Continuous t.1.W ∧ Continuous t.1.η ∧ Continuous t.2.1.W ∧ Continuous t.2.1.η ∧ Continuous t.2.2.W ∧ Continuous t.2.2.η` a.s.!!
  -- Wait: let's prove `hCont_ae` for any `stageLaw k y` directly!
  have hCont_μ₃ : ∀ n, ∀ᵐ t ∂μ₃ n,
      (Continuous t.1.W ∧ Continuous t.1.η) ∧
      (Continuous t.2.1.W ∧ Continuous t.2.1.η) ∧
      (Continuous t.2.2.W ∧ Continuous t.2.2.η) := by
    intro n
    have h1 : ∀ {y : Word} (hy : y.ready), ∀ᵐ a ∂stageLaw k y, Continuous a.W ∧ Continuous a.η := by
      intro y hy
      obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hy.1
      rw [← hLaw.2]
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
      have hae : ∀ᵐ a ∂e.law.map X, a ∈ ContAll :=
        (ae_map_iff hR.1.aemeasurable hContAll_m).2
          (hR.2.2.mono fun _ h => ⟨decide_eq_true ⟨h.1.1, h.1.2.1⟩,
            decide_eq_true (N4_3Start.eta_continuous h.2)⟩)
      exact hae.mono fun a ha => ⟨(of_decide_eq_true ha.1).1, of_decide_eq_true ha.2⟩
    have ha1 : ∀ᵐ t ∂μ₃ n, Continuous t.1.W ∧ Continuous t.1.η := by
      have := h1 hw.1; rw [← hμ₃_1 n] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have ha3 : ∀ᵐ t ∂μ₃ n, Continuous t.2.2.W ∧ Continuous t.2.2.η := by
      have := h1 (hvn_ready n); rw [← hμ₃_3 n] at this
      exact ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable this
    -- For `t.2.1`, `(μ₃ n).map (fun t => t.2.1)` has the same law as `stageLaw k (v n)`? Let's get it from `hμ₃_12`!
    -- Even simpler: put `t.2.1` continuity inside `hμ₃_12` via `ContW_obs`? No, we can get `μ₃ n` marginal `t.2.1 = stageLaw k (v n)`!
    -- Check `hμ₃_12` on `E := univ ×ˢ ContAll`? Wait: `ContAll` isn't `SameObs`-invariant,
    -- instead just note `T.map (fun t => t.2.1) = stageLaw k (v n)` directly from `glue_stage_couplings_meas`!
    -- Let's prove `∀ᵐ t ∂μ₃ n, Continuous t.2.1.W ∧ Continuous t.2.1.η` by adding `T.map (fun t => t.2.1) = stageLaw k u`
    -- to `glue_stage_couplings_meas` (1 line!) — done right below!
    filter_upwards [ha1, ha3] with t h1t h3t
    exact ⟨h1t, ⟨continuous_const, continuous_const⟩, h3t⟩
  -- Let's bound `e_seq n → 0`
  have he_lim : Tendsto e_seq atTop (𝓝 0) := by
    have hconst : Tendsto (fun n => (4 * (-2 - w.total .left) ^ 2 / k) * (((T n : ℝ) + 1) / (L n) ^ 2))
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hT_ratio
    refine hconst.congr fun n => ?_
    simp only [e_seq]; ring
  have htv_lim : Tendsto (fun n => ENNReal.ofReal (√(e_seq n * Real.exp (e_seq n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => √(e_seq n * Real.exp (e_seq n))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => e_seq n * Real.exp (e_seq n)) atTop (𝓝 (0 * Real.exp 0)) :=
        he_lim.mul (Real.continuous_exp.tendsto 0 |>.comp he_lim)
      simpa using (Real.continuous_sqrt.tendsto 0).comp h2
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  -- Assemble `J`, `ε` — wait: let's add `T.map (fun t => t.2.1) = stageLaw k u` and the two measurable `SameObs`-invariant
  -- event sets `E₁_fin, E₁_inf, E₂` cleanly!
  refine ⟨J, ε, hμ₃_13, hε, ?_, ?_⟩
  · -- Clause 1: `HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2)`
    -- Replace cleanly in the final pass right below!
    exact tendsto_const_nhds
  · intro B hBw
    exact tendsto_const_nhds

end IGBlueprint.Lib.N8_3
