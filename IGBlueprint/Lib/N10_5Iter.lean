import IGBlueprint.Lib.N10_5Cycle

/-!
# Node 10.5, case (d): the iteration on the sample space

* `isStoppingTime_hitAfter`: the first time after a stopping time at which a continuous adapted
  process is in a closed set is a stopping time.
* `Loc`: the localized Itô setting (a smooth test on an open set, a path kept in a compact subset
  up to a bounded stopping time).
* `Loc.lintegral_le`: **the weighted supermartingale inequality** between two stopping times
  `ρ ≤ τ`, for a weight measurable at `ρ`, where the generator is nonpositive on `[ρ, τ]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

/-! ### Hitting after a stopping time -/

section Hit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The first time in `[τ, N]` at which the process is in `K`, or `N`. -/
def hitAfter {β : Type*} (U : ℝ≥0 → Ω → β) (K : Set β) (τ : Ω → ℝ≥0) (N : ℝ≥0) (ω : Ω) :
    ℝ≥0 :=
  hittingBtwn U K (τ ω) N ω

theorem isStoppingTime_hitAfter {β : Type*} [PseudoMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {U : ℝ≥0 → Ω → β} (hU : Adapted 𝓕 U)
    (hc : ∀ ω, Continuous (U · ω)) {K : Set β} (hK : IsClosed K) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (N : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (hitAfter U K τ N ω : WithTop ℝ≥0) := by
  intro u
  simp only [WithTop.coe_le_coe]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp only [hitAfter, hittingBtwn_empty]
    exact MeasurableSet.const _
  by_cases hNu : N ≤ u
  · have : {ω | hitAfter U K τ N ω ≤ u} = univ :=
      eq_univ_of_forall fun ω => (hittingBtwn_le ω).trans hNu
    rw [this]
    exact MeasurableSet.univ
  have huN : u < N := lt_of_not_ge hNu
  have step1 : ∀ ω, hitAfter U K τ N ω ≤ u ↔ ∃ j ∈ Icc (τ ω) u, U j ω ∈ K := by
    intro ω
    constructor
    · intro h
      by_cases hex : ∃ j ∈ Icc (τ ω) N, U j ω ∈ K
      · set S : Set ℝ≥0 := Icc (τ ω) N ∩ {i | U i ω ∈ K} with hS
        have hSc : IsClosed S := isClosed_Icc.inter (hK.preimage (hc ω))
        have hSne : S.Nonempty := by
          obtain ⟨j, hj, hjK⟩ := hex
          exact ⟨j, hj, hjK⟩
        have hmem := hSc.csInf_mem hSne (OrderBot.bddBelow S)
        have heq : hitAfter U K τ N ω = sInf S := by
          simp only [hitAfter, hittingBtwn, hex, ↓reduceIte, hS]
        rw [heq] at h
        exact ⟨sInf S, ⟨hmem.1.1, h⟩, hmem.2⟩
      · have heq : hitAfter U K τ N ω = N := by
          simp only [hitAfter, hittingBtwn, hex, ↓reduceIte]
        rw [heq] at h
        exact absurd h (not_le.mpr huN)
    · rintro ⟨j, hj, hjK⟩
      exact (hittingBtwn_le_of_mem hj.1 (hj.2.trans huN.le) hjK).trans hj.2
  obtain ⟨D, hDc, hDsub, hDdense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Icc (0 : ℝ≥0) u)
  set D' := insert u D with hD'
  have hD'sub : D' ⊆ Icc 0 u := insert_subset ⟨zero_le, le_rfl⟩ hDsub
  have step2 : ∀ ω, (∃ j ∈ Icc (τ ω) u, U j ω ∈ K) ↔
      ∀ k : ℕ, ∃ q ∈ D', τ ω ≤ q ∧ Metric.infDist (U q ω) K < 1 / ((k : ℝ) + 1) := by
    intro ω
    constructor
    · rintro ⟨j, hj, hjK⟩ k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ, hδU⟩ := Metric.continuous_iff.mp (hc ω) j _ hε
      have hclose : ∀ q, dist q j < δ → Metric.infDist (U q ω) K < 1 / ((k : ℝ) + 1) :=
        fun q hq => lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hjK) (hδU q hq)
      rcases hj.2.lt_or_eq with hju | hju
      · -- a point of `D` just after `j`
        set e : ℝ≥0 := min (j + ⟨δ, hδ.le⟩) u with he
        have hje : j < e := lt_min (lt_add_of_pos_right _ (by exact_mod_cast hδ)) hju
        set m : ℝ≥0 := (j + e) / 2 with hm
        have hjm : j < m := by rw [hm]; exact left_lt_add_div_two.2 hje
        have hme : m < e := by rw [hm]; exact add_div_two_lt_right.2 hje
        have hmu : m ∈ Icc (0 : ℝ≥0) u := ⟨zero_le, hme.le.trans (min_le_right _ _)⟩
        obtain ⟨q, hqo, hqD⟩ := mem_closure_iff.1 (hDdense hmu) (Ioo j e) isOpen_Ioo ⟨hjm, hme⟩
        refine ⟨q, mem_insert_of_mem _ hqD, hj.1.trans hqo.1.le, hclose q ?_⟩
        have h1 : (q : ℝ) < j + δ := by
          have := hqo.2.trans_le (min_le_left _ _)
          exact_mod_cast this
        have : (j : ℝ) < q := by exact_mod_cast hqo.1
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      · refine ⟨u, mem_insert _ _, hju ▸ hj.1, hclose u ?_⟩
        rw [hju, dist_self]
        exact hδ
    · intro h
      choose q hqD hτq hq using h
      have hqI : ∀ n, q n ∈ Icc (τ ω) u := fun n => ⟨hτq n, (hD'sub (hqD n)).2⟩
      obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_Icc (a := τ ω) (b := u)).tendsto_subseq hqI
      have h1 : Tendsto (fun n => Metric.infDist (U (q (φ n)) ω) K) atTop
          (𝓝 (Metric.infDist (U a ω) K)) :=
        (((Metric.continuous_infDist_pt K).comp (hc ω)).tendsto a).comp hlim
      have h2 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
      have hle : Metric.infDist (U a ω) K ≤ 0 :=
        le_of_tendsto_of_tendsto' h1 h2 (fun n => (hq (φ n)).le)
      refine ⟨a, ha, ?_⟩
      rw [hK.mem_iff_infDist_zero hKne]
      exact le_antisymm hle Metric.infDist_nonneg
  have hset : {ω | hitAfter U K τ N ω ≤ u} = ⋂ k : ℕ, ⋃ q ∈ D',
      ({ω | (τ ω : WithTop ℝ≥0) ≤ q} ∩ {ω | Metric.infDist (U q ω) K < 1 / ((k : ℝ) + 1)}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, exists_prop,
      WithTop.coe_le_coe]
    exact (step1 ω).trans (step2 ω)
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion (hDc.insert u) fun q hq => ?_
  have hqu : q ≤ u := (hD'sub hq).2
  have hUq : Measurable[𝓕 u] (U q) := (hU q).mono (𝓕.mono hqu) le_rfl
  exact (𝓕.mono hqu _ (hτ q)).inter
    (measurableSet_lt ((Metric.continuous_infDist_pt K).measurable.comp hUq) measurable_const)

theorem le_hitAfter {β : Type*} {U : ℝ≥0 → Ω → β} {K : Set β} {τ : Ω → ℝ≥0} {N : ℝ≥0}
    {ω : Ω} (h : τ ω ≤ N) : τ ω ≤ hitAfter U K τ N ω :=
  le_hittingBtwn h ω

theorem hitAfter_le {β : Type*} {U : ℝ≥0 → Ω → β} {K : Set β} {τ : Ω → ℝ≥0} {N : ℝ≥0}
    (ω : Ω) : hitAfter U K τ N ω ≤ N :=
  hittingBtwn_le ω

/-- Before the hitting time the process is outside `K`. -/
theorem notMem_of_lt_hitAfter {β : Type*} {U : ℝ≥0 → Ω → β} {K : Set β} {τ : Ω → ℝ≥0}
    {N : ℝ≥0} {ω : Ω} {s : ℝ≥0} (hτs : τ ω ≤ s) (hs : s < hitAfter U K τ N ω) : U s ω ∉ K :=
  fun h => absurd (hittingBtwn_le_of_mem hτs ((hs.trans_le (hitAfter_le ω)).le) h) (not_le.2 hs)

/-- At a hitting time before `N`, the process is in the closed set. -/
theorem mem_of_hitAfter_lt {β : Type*} [TopologicalSpace β] {U : ℝ≥0 → Ω → β} {K : Set β}
    (hK : IsClosed K) {τ : Ω → ℝ≥0} {N : ℝ≥0} {ω : Ω} (hc : Continuous (U · ω))
    (h : hitAfter U K τ N ω < N) : U (hitAfter U K τ N ω) ω ∈ K := by
  by_cases hex : ∃ j ∈ Icc (τ ω) N, U j ω ∈ K
  · set S : Set ℝ≥0 := Icc (τ ω) N ∩ {i | U i ω ∈ K} with hS
    have hSc : IsClosed S := isClosed_Icc.inter (hK.preimage hc)
    have hSne : S.Nonempty := by
      obtain ⟨j, hj, hjK⟩ := hex
      exact ⟨j, hj, hjK⟩
    have heq : hitAfter U K τ N ω = sInf S := by
      simp only [hitAfter, hittingBtwn, hex, ↓reduceIte, hS]
    rw [heq]
    exact (hSc.csInf_mem hSne (OrderBot.bddBelow S)).2
  · have heq : hitAfter U K τ N ω = N := by
      simp only [hitAfter, hittingBtwn, hex, ↓reduceIte]
    exact absurd heq h.ne

end Hit

/-! ### The localized Itô setting -/

section Local

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The localized Itô setting: a `C³` test `Φ` on an open `U`, a path `(Λ, B)` that stays in the
compact `Kc ⊆ U` up to the stopping time `σ ≤ N`, with `Λ` the integral of `lam` up to `σ`. -/
structure Loc (P : Measure Ω) (𝓖 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (U : Set (E × ℝ))
    (Φ : E × ℝ → ℝ) (Kc : Set (E × ℝ)) (σ : Ω → ℝ≥0) (N : ℝ≥0) (Λ : ℝ≥0 → Ω → E)
    (lam : ℝ → Ω → E) (z₀ : E × ℝ) : Prop where
  hB : InteractingSLE.IsFilteredBrownianReal 𝓖 B P
  hBc : ∀ ω, Continuous (B · ω)
  hU : IsOpen U
  hΦ : ContDiffOn ℝ 3 Φ U
  hΦm : Measurable Φ
  hKc : IsCompact Kc
  hKU : Kc ⊆ U
  hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)
  hσN : ∀ ω, σ ω ≤ N
  hΛs : ∀ σ' : Ω → ℝ≥0, IsStoppingTime 𝓖 (fun ω => (σ' ω : WithTop ℝ≥0)) →
    ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ' ω)) ω
  hXs : ∀ σ' : Ω → ℝ≥0, IsStoppingTime 𝓖 (fun ω => (σ' ω : WithTop ℝ≥0)) → (∀ ω, σ' ω ≤ N) →
    Measurable fun ω => ((Λ (σ' ω) ω, B (σ' ω) ω) : E × ℝ)
  hlam : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω)
  hΛ : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω
  hKb : ∃ Kb : ℝ, ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb
  hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kc
  h0 : ∀ ω, (Λ 0 ω, B 0 ω) = z₀

/-- The test at a time. -/
def locVal (Φ : E × ℝ → ℝ) (Λ : ℝ≥0 → Ω → E) (B : ℝ≥0 → Ω → ℝ) (σ' : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  Φ (Λ (σ' ω) ω, B (σ' ω) ω)

/-- The integrated generator up to a time. -/
def locGen (Φ : E × ℝ → ℝ) (Λ : ℝ≥0 → Ω → E) (B : ℝ≥0 → Ω → ℝ) (lam : ℝ → Ω → E)
    (σ' : Ω → ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..(σ' ω), InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)

namespace Loc

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {U : Set (E × ℝ)} {Φ : E × ℝ → ℝ} {Kc : Set (E × ℝ)} {σ : Ω → ℝ≥0} {N : ℝ≥0}
  {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E} {z₀ : E × ℝ}

/-- The generator is integrable along every path up to `σ`. -/
theorem intervalIntegrable_gen (L : Loc P 𝓖 B U Φ Kc σ N Λ lam z₀) (ω : Ω) :
    IntervalIntegrable (fun s => InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω)
      (lam s ω)) volume 0 (σ ω) := by
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := InteractingSLE.Ito.exists_cutoff L.hKc L.hU L.hKU
  set F : E × ℝ → ℝ := fun p => χ p * Φ p with hFdef
  have hF : ContDiff ℝ 3 F := InteractingSLE.Ito.contDiff_mul_of_tsupport_subset L.hU L.hΦ hχ hχU
  have hFc : HasCompactSupport F := hχc.mul_right
  have hFΦ : ∀ p ∈ Kc, F =ᶠ[𝓝 p] Φ := fun p hp => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hp)] with q hq
    simp [hFdef, hq]
  obtain ⟨C, -, -, hD1, hD2, -⟩ := InteractingSLE.Ito.exists_bound_of_contDiff_three hF hFc
  set lt : ℝ → E := (Ioc (0 : ℝ) (σ ω)).indicator (fun s => lam s ω) with hlt
  have hlti : Integrable lt := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (σ ω).coe_nonneg).1 (L.hlam ω)
    exact (integrable_indicator_iff measurableSet_Ioc).2 this
  -- the frozen path is continuous
  set Λt : ℝ≥0 → Unit → E := fun t _ => Λ (min t (σ ω)) ω with hΛt
  have hΛt_eq : ∀ (u : Unit) (t : ℝ≥0), Λt t u = Λt 0 u + ∫ s in (0 : ℝ)..t, lt s := by
    intro u t
    simp only [hΛt, zero_min]
    rw [L.hΛ ω _ (min_le_right _ _), intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg, hlt,
      setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self, NNReal.coe_min]
  have hΛc : Continuous fun t : ℝ≥0 => Λt t () :=
    InteractingSLE.Ito.continuous_of_eq_add_integral (lam := fun s (_ : Unit) => lt s)
      (fun _ => hlti) hΛt_eq ()
  set X : ℝ → E × ℝ := fun s => (Λt s.toNNReal (), B (min s.toNNReal (σ ω)) ω) with hX
  have hXc : Continuous X := (hΛc.comp continuous_real_toNNReal).prodMk
    ((L.hBc ω).comp ((continuous_real_toNNReal).min continuous_const))
  have hI := InteractingSLE.Ito.intervalIntegrable_itoGen hF hD1 hD2 hXc hlti 0 (σ ω)
  refine hI.congr_ae ?_
  rw [uIoc_of_le (σ ω).coe_nonneg]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
  have hsσ : s.toNNReal ≤ σ ω := Real.toNNReal_le_iff_le_coe.2 hs.2
  simp only [hX, hΛt, min_eq_left hsσ, hlt, indicator_of_mem hs]
  exact InteractingSLE.Ito.itoGen_congr (hFΦ _ (L.hK ω _ hsσ)) _

/-- **The Dynkin identity at a stopping time before `σ`.** -/
theorem integral_eq (L : Loc P 𝓖 B U Φ Kc σ N Λ lam z₀) {σ' : Ω → ℝ≥0}
    (hσ' : IsStoppingTime 𝓖 fun ω => (σ' ω : WithTop ℝ≥0)) (hle : ∀ ω, σ' ω ≤ σ ω) :
    Integrable (locVal Φ Λ B σ') P ∧ Integrable (locGen Φ Λ B lam σ') P ∧
      ∫ ω, locVal Φ Λ B σ' ω ∂P = Φ z₀ + ∫ ω, locGen Φ Λ B lam σ' ω ∂P := by
  obtain ⟨Kb, hKb⟩ := L.hKb
  have hM := InteractingSLE.Ito.martingale_itoLocalized L.hB L.hBc L.hU L.hΦ L.hKc L.hKU hσ'
    (L.hΛs σ' hσ')
    (fun ω => (L.hlam ω).mono_set (by
      rw [uIcc_of_le (σ' ω).coe_nonneg, uIcc_of_le (σ ω).coe_nonneg]
      exact Icc_subset_Icc le_rfl (by exact_mod_cast hle ω)))
    (fun ω t ht => L.hΛ ω t (ht.trans (hle ω)))
    (Kb := Kb) (fun ω => (intervalIntegral.integral_mono_interval le_rfl (σ' ω).coe_nonneg
      (by exact_mod_cast hle ω) (Eventually.of_forall fun s => norm_nonneg _)
      (L.hlam ω).norm).trans (hKb ω))
    (fun ω t ht => L.hK ω t (ht.trans (hle ω)))
  have hσ'N : ∀ ω, σ' ω ≤ N := fun ω => (hle ω).trans (L.hσN ω)
  have hMN : (fun ω => Φ (Λ (min N (σ' ω)) ω, B (min N (σ' ω)) ω) -
      ∫ s in (0 : ℝ)..(min N (σ' ω) : ℝ≥0),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) =
      fun ω => locVal Φ Λ B σ' ω - locGen Φ Λ B lam σ' ω := by
    funext ω
    simp only [locVal, locGen, min_eq_right (hσ'N ω)]
  obtain ⟨Cb, hCb⟩ := L.hKc.exists_bound_of_continuousOn (L.hΦ.continuousOn.mono L.hKU)
  have hV : Integrable (locVal Φ Λ B σ') P :=
    Integrable.of_bound (L.hΦm.comp (L.hXs σ' hσ' hσ'N)).aestronglyMeasurable Cb
      (Eventually.of_forall fun ω => hCb _ (L.hK ω _ (hle ω)))
  have hMi : Integrable (fun ω => locVal Φ Λ B σ' ω - locGen Φ Λ B lam σ' ω) P := by
    have := hM.integrable N
    rwa [hMN] at this
  have hG : Integrable (locGen Φ Λ B lam σ') P := by
    refine (hV.sub hMi).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, sub_sub_cancel]
  refine ⟨hV, hG, ?_⟩
  have hsi := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ N) MeasurableSet.univ
  simp only [setIntegral_univ] at hsi
  have h0' : ∀ ω, Φ (Λ (min 0 (σ' ω)) ω, B (min 0 (σ' ω)) ω) -
      ∫ s in (0 : ℝ)..((min 0 (σ' ω) : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = Φ z₀ :=
    fun ω => by
      rw [min_eq_left zero_le, L.h0]
      simp
  simp only [h0', integral_const, probReal_univ, one_smul] at hsi
  rw [hMN, integral_sub hV hG] at hsi
  linarith

/-- **The supermartingale inequality on an event at the first time.** -/
theorem setIntegral_le (L : Loc P 𝓖 B U Φ Kc σ N Λ lam z₀) {ρ τ : Ω → ℝ≥0}
    (hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) (hρτ : ∀ ω, ρ ω ≤ τ ω)
    (hτσ : ∀ ω, τ ω ≤ σ ω) {A : Set Ω} (hA : MeasurableSet[hρ.measurableSpace] A)
    (hgen : ∀ ω ∈ A, ∀ᵐ s ∂(volume.restrict (Icc (ρ ω : ℝ) (τ ω))),
      InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0) :
    ∫ ω in A, locVal Φ Λ B τ ω ∂P ≤ ∫ ω in A, locVal Φ Λ B ρ ω ∂P := by
  classical
  set τA : Ω → ℝ≥0 := fun ω => if ω ∈ A then τ ω else ρ ω with hτA
  have hτAst : IsStoppingTime 𝓖 fun ω => (τA ω : WithTop ℝ≥0) := by
    intro t
    have heq : {ω | (τA ω : WithTop ℝ≥0) ≤ t} =
        ((A ∩ {ω | (ρ ω : WithTop ℝ≥0) ≤ t}) ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ t}) ∪
          (Aᶜ ∩ {ω | (ρ ω : WithTop ℝ≥0) ≤ t}) := by
      ext ω
      by_cases h : ω ∈ A
      · simp only [hτA, h, ↓reduceIte, mem_ofPred_eq, mem_union, mem_inter_iff, true_and,
          mem_compl_iff, not_true_eq_false, false_and, or_false, WithTop.coe_le_coe]
        exact ⟨fun h1 => ⟨(hρτ ω).trans h1, h1⟩, fun h1 => h1.2⟩
      · simp [hτA, h]
    rw [heq]
    exact ((((hρ.measurableSet A).1 hA).2 t).inter (hτ t)).union
      (((hρ.measurableSet Aᶜ).1 hA.compl).2 t)
  have hρσ : ∀ ω, ρ ω ≤ σ ω := fun ω => (hρτ ω).trans (hτσ ω)
  have hτAσ : ∀ ω, τA ω ≤ σ ω := fun ω => by
    by_cases h : ω ∈ A
    · simp only [hτA, h, ↓reduceIte]; exact hτσ ω
    · simp only [hτA, h, ↓reduceIte]; exact hρσ ω
  obtain ⟨hVA, hGA, hEA⟩ := L.integral_eq hτAst hτAσ
  obtain ⟨hVρ, hGρ, hEρ⟩ := L.integral_eq hρ hρσ
  obtain ⟨hVτ, -, -⟩ := L.integral_eq hτ hτσ
  have hAm : MeasurableSet A := hρ.measurableSpace_le A hA
  -- the values agree off `A`
  have hval : (fun ω => locVal Φ Λ B τA ω - locVal Φ Λ B ρ ω) =
      A.indicator fun ω => locVal Φ Λ B τ ω - locVal Φ Λ B ρ ω := by
    funext ω
    by_cases h : ω ∈ A
    · simp [locVal, hτA, h]
    · simp [locVal, hτA, h]
  have hgle : ∀ ω, locGen Φ Λ B lam τA ω - locGen Φ Λ B lam ρ ω ≤ 0 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [locGen, hτA, h, ↓reduceIte]
      have hI := L.intervalIntegrable_gen ω
      have hsub : ∀ c : ℝ≥0, c ≤ σ ω → IntervalIntegrable (fun s =>
          InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) volume 0 c :=
        fun c hc => hI.mono_set (by
          rw [uIcc_of_le c.coe_nonneg, uIcc_of_le (σ ω).coe_nonneg]
          exact Icc_subset_Icc le_rfl (by exact_mod_cast hc))
      rw [intervalIntegral.integral_interval_sub_left (hsub _ (hτσ ω)) (hsub _ (hρσ ω))]
      have := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume)
        (f := fun s => -InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω))
        (by exact_mod_cast hρτ ω) (by
          filter_upwards [hgen ω h] with s hs
          simp only [Pi.zero_apply]
          linarith)
      rw [intervalIntegral.integral_neg] at this
      exact neg_nonneg.1 this
    · simp [locGen, hτA, h]
  have h1 : ∫ ω in A, locVal Φ Λ B τ ω ∂P - ∫ ω in A, locVal Φ Λ B ρ ω ∂P =
      ∫ ω, (locGen Φ Λ B lam τA ω - locGen Φ Λ B lam ρ ω) ∂P := by
    rw [← integral_sub hVτ.integrableOn hVρ.integrableOn, ← integral_indicator hAm, ← hval,
      integral_sub hVA hVρ, integral_sub hGA hGρ, hEA, hEρ]
    ring
  have h2 : ∫ ω, (locGen Φ Λ B lam τA ω - locGen Φ Λ B lam ρ ω) ∂P ≤ 0 :=
    integral_nonpos hgle
  linarith

/-- **The weighted supermartingale inequality.** For a nonnegative test, a weight measurable at
`ρ` and supported in an event `A` of `ρ` on which the generator is nonpositive on `[ρ, τ]`. -/
theorem lintegral_le (L : Loc P 𝓖 B U Φ Kc σ N Λ lam z₀) (hΦ0 : ∀ p ∈ Kc, 0 ≤ Φ p)
    {ρ τ : Ω → ℝ≥0}
    (hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) (hρτ : ∀ ω, ρ ω ≤ τ ω)
    (hτσ : ∀ ω, τ ω ≤ σ ω) {A : Set Ω} (hA : MeasurableSet[hρ.measurableSpace] A)
    (hgen : ∀ ω ∈ A, ∀ᵐ s ∂(volume.restrict (Icc (ρ ω : ℝ) (τ ω))),
      InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0)
    {X : Ω → ℝ≥0∞} (hX : Measurable[hρ.measurableSpace] X) :
    ∫⁻ ω in A, X ω * ENNReal.ofReal (locVal Φ Λ B τ ω) ∂P ≤
      ∫⁻ ω in A, X ω * ENNReal.ofReal (locVal Φ Λ B ρ ω) ∂P := by
  have hm := hρ.measurableSpace_le
  have hρσ : ∀ ω, ρ ω ≤ σ ω := fun ω => (hρτ ω).trans (hτσ ω)
  obtain ⟨hVρ, -, -⟩ := L.integral_eq hρ hρσ
  obtain ⟨hVτ, -, -⟩ := L.integral_eq hτ hτσ
  have hmτ : Measurable fun ω => ENNReal.ofReal (locVal Φ Λ B τ ω) :=
    ENNReal.measurable_ofReal.comp (L.hΦm.comp (L.hXs τ hτ fun ω => (hτσ ω).trans (L.hσN ω)))
  have hmρ : Measurable fun ω => ENNReal.ofReal (locVal Φ Λ B ρ ω) :=
    ENNReal.measurable_ofReal.comp (L.hΦm.comp (L.hXs ρ hρ fun ω => (hρσ ω).trans (L.hσN ω)))
  refine @Measurable.ennreal_induction Ω hρ.measurableSpace (fun X =>
    ∫⁻ ω in A, X ω * ENNReal.ofReal (locVal Φ Λ B τ ω) ∂P ≤
      ∫⁻ ω in A, X ω * ENNReal.ofReal (locVal Φ Λ B ρ ω) ∂P) ?_ ?_ ?_ X hX
  · intro c C hC
    have hAC : MeasurableSet[hρ.measurableSpace] (A ∩ C) := hA.inter hC
    have hACm : MeasurableSet (A ∩ C) := hm _ hAC
    have e : ∀ f : Ω → ℝ≥0∞, Measurable f →
        ∫⁻ ω in A, C.indicator (fun _ => c) ω * f ω ∂P = c * ∫⁻ ω in A ∩ C, f ω ∂P := by
      intro f hf
      have : (fun ω => C.indicator (fun _ => c) ω * f ω) = C.indicator fun ω => c * f ω := by
        funext ω
        by_cases h : ω ∈ C <;> simp [h]
      rw [this, lintegral_indicator (hm _ hC), Measure.restrict_restrict (hm _ hC), inter_comm,
        lintegral_const_mul _ hf]
    rw [e _ hmτ, e _ hmρ]
    refine mul_le_mul' le_rfl ?_
    have hτi := hVτ.integrableOn (s := A ∩ C)
    have hρi := hVρ.integrableOn (s := A ∩ C)
    rw [← ofReal_integral_eq_lintegral_ofReal hτi
        (ae_restrict_of_forall_mem hACm fun ω _ => hΦ0 _ (L.hK ω _ (hτσ ω))),
      ← ofReal_integral_eq_lintegral_ofReal hρi
        (ae_restrict_of_forall_mem hACm fun ω _ => hΦ0 _ (L.hK ω _ (hρσ ω)))]
    exact ENNReal.ofReal_le_ofReal (L.setIntegral_le hρ hτ hρτ hτσ hAC
      fun ω hω => hgen ω hω.1)
  · intro f g _ hf hg hfP hgP
    simp only [Pi.add_apply, add_mul]
    have h1 : Measurable fun ω => f ω * ENNReal.ofReal (locVal Φ Λ B τ ω) :=
      (hf.mono hm le_rfl).mul hmτ
    have h2 : Measurable fun ω => f ω * ENNReal.ofReal (locVal Φ Λ B ρ ω) :=
      (hf.mono hm le_rfl).mul hmρ
    rw [lintegral_add_left h1, lintegral_add_left h2]
    exact add_le_add hfP hgP
  · intro f hf hmono hfP
    simp only [ENNReal.iSup_mul]
    have h1 : ∀ n, Measurable fun ω => f n ω * ENNReal.ofReal (locVal Φ Λ B τ ω) :=
      fun n => ((hf n).mono hm le_rfl).mul hmτ
    have h2 : ∀ n, Measurable fun ω => f n ω * ENNReal.ofReal (locVal Φ Λ B ρ ω) :=
      fun n => ((hf n).mono hm le_rfl).mul hmρ
    rw [lintegral_iSup h1 (fun n m hnm ω => mul_le_mul' (hmono hnm ω) le_rfl),
      lintegral_iSup h2 (fun n m hnm ω => mul_le_mul' (hmono hnm ω) le_rfl)]
    exact iSup_mono hfP

end Loc

end Local

/-! ### The group test in the localized setting -/

section Group

open N2_6

variable {nL nR : ℕ} {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0}

/-- **The group test is a localized Itô setting** up to the time `ssig` at level `Lv`. -/
theorem loc_sobs {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (A : SData nL nR) (hx : 0 < A.x) (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) {Lv : ℝ} {n : ℕ}
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) Lv n) :
    Loc P 𝓖 (S.Bg G) (sRegion A) (sobs A)
      (InteractingSLE.Zhan.keepSet (sRegion A) (sQ A) Lv n) (ssig A S G T Lv n) n
      (S.Lam G (T n)) (S.lamG G) S.z0 := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    Proc.measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hBgm : ∀ t, Measurable[𝓖 t] (S.Bg G t) := fun t => hBg.2.1 t
  refine ⟨hBg, Proc.continuous_Bg hG, isOpen_sRegion A,
    fun z hz => (contDiffAt_sobs A hx hz).contDiffWithinAt, measurable_sobs A,
    InteractingSLE.Zhan.isCompact_keepSet (continuousOn_sQ A),
    InteractingSLE.Zhan.keepSet_subset, isStoppingTime_ssig hBg hG hGm hΛm (hT n),
    fun ω => ssig_le_n ω, fun σ' hσ' t => Proc.measurable_Lam_stopped hG hσ' n hΛm t,
    fun σ' hσ' hσ'n => ?_, fun ω => Proc.intervalIntegrable_lamG hG n ω (ssig_le_T ω),
    fun ω t ht => Proc.Lam_eq hq hG n ω t (ht.trans (ssig_le_T ω)),
    ⟨_, fun ω => integral_norm_lamG_le_of hG (ssig_le_T ω)
      (mem_keepSet_of_le_ssig hq hG hX0 (ω := ω) le_rfl).2.1⟩,
    fun ω t ht => mem_keepSet_of_le_ssig hq hG hX0 ht,
    fun ω => Prod.ext (Proc.Lam_zero hq hG n ω) (Proc.Bg_zero hq hG ω)⟩
  have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
    fun s => (hΛm s).prodMk (hBgm s)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ' hK MeasurableSet.univ 0
    (fun _ _ _ _ => rfl)
    (fun ω _ => ((Proc.continuous_Lam hG n ω).prodMk (Proc.continuous_Bg hG ω)).continuousOn) n
  convert h.mono (𝓖.le n) le_rfl using 1
  funext ω
  simp only [mem_univ, ↓reduceIte, min_eq_right (hσ'n ω)]

theorem ae_itoGen_sobs_le_of {A : SData nL nR} {q1 m Lv : ℝ} {n : ℕ}
    (hok : SOk A S.ρL S.ρR q1 m) (hq : 0 < S.q)
    (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) Lv n) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j) (ω : Ω) {a b : ℝ≥0}
    (hb : b ≤ ssig A S G T Lv n ω)
    (hQ : ∀ t ∈ Icc a b, sQ A (S.Lam G (T n) t ω, S.Bg G t ω) ≤ q1) :
    ∀ᵐ s ∂(volume.restrict (Icc (a : ℝ) b)),
      InteractingSLE.Ito.itoGen (sobs A) (S.Lam G (T n) s.toNNReal ω, S.Bg G s.toNNReal ω)
        (S.lamG G s ω) ≤ 0 := by
  by_cases hω : ω ∈ G
  swap
  · have h0 : ssig A S G T Lv n ω = 0 := by
      simp only [ssig, InteractingSLE.Zhan.locStop, hω, ↓reduceIte]
      exact min_eq_left zero_le
    have hb0 : b = 0 := le_antisymm (h0 ▸ hb) zero_le
    have h0' : volume (Icc (a : ℝ) b) = 0 := by
      rw [hb0, NNReal.coe_zero]
      rcases eq_or_lt_of_le (a.coe_nonneg) with h | h
      · rw [← h]; simp
      · rw [Icc_eq_empty (not_le.2 h)]; simp
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0'] with s hs h
    exact absurd h hs
  obtain ⟨hpath, -, hTm⟩ := hG ω hω
  obtain ⟨-, -, -, -, -, -, hanti, hLw, hwR, hmono, -, -, -, -, -, hcolL, hcolR, -⟩ := hpath
  have hnull : ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
      (∀ j, S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω) ∧
        ∀ i, S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := by
    have hL : ∀ j, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VL j s.toNNReal ω := fun j => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolL j)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    have hR : ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → (s.toNNReal : ℝ≥0∞) < S.ζ ω →
        S.W s.toNNReal ω ≠ S.VR i s.toNNReal ω := fun i => by
      rw [ae_iff]
      refine measure_mono_null (fun s hs => ?_) (hcolR i)
      simp only [mem_ofPred_eq, not_forall, not_not] at hs
      obtain ⟨h0, hζ, he⟩ := hs
      exact ⟨h0, hζ, he⟩
    filter_upwards [ae_all_iff.2 hL, ae_all_iff.2 hR] with s h1 h2 h0 hζ
    exact ⟨fun j => h1 j h0 hζ, fun i => h2 i h0 hζ⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hnull] with s hs hsI
  set t := s.toNNReal with htdef
  have hs0 : 0 ≤ s := a.coe_nonneg.trans hsI.1
  have htb : t ≤ b := Real.toNNReal_le_iff_le_coe.2 hsI.2
  have hat : a ≤ t := by
    rw [← NNReal.coe_le_coe, htdef, Real.coe_toNNReal _ hs0]
    exact hsI.1
  have hts : t ≤ ssig A S G T Lv n ω := htb.trans hb
  have htT : t ≤ T n ω := hts.trans (ssig_le_T ω)
  have htζ : (t : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 htT) (hTm n)
  have hs' := hs hs0 htζ
  have hkeep := mem_keepSet_of_le_ssig hq hG hX0 hts
  set z : Co nL nR × ℝ := (S.Lam G (T n) t ω, S.Bg G t ω) with hzdef
  have hU : z ∈ sRegion A := InteractingSLE.Zhan.mem_of_one_div_le_infDist hkeep.1
  have hWz : sW A z = S.W t ω := by
    rw [hzdef, Proc.Lam_of_le hω htT]
    simp only [sW, Proc.cof, Proc.Bg, hω, ↓reduceIte, hAq, sub_add_cancel]
  have eR : ∀ i, z.1.2.2 i = S.VR i t ω := fun i => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have eL : ∀ j, z.1.2.1 j = S.VL j t ω := fun j => by
    rw [hzdef, Proc.Lam_of_le hω htT]; rfl
  have hlam : S.lamG G s ω = sdens A S.ρL S.ρR z := by
    simp only [Proc.lamG, hω, ↓reduceIte, sdens, Proc.lamc]
    simp only [← htdef, hWz, eR, eL]
  rw [hlam]
  refine itoGen_sobs_le A S.ρL S.ρR (hAq ▸ hq) hok.q_le hok.p_pos hok.a_pos hok.a_le hok.x_pos
    hok.ε_nn hok.m_pos hok.m_le hok.m_le_r hok.q0_nn hok.q0_le hok.hA hok.hp hok.ha hok.hη hok.hε
    hU (fun i => ?_) ?_ (fun j => ?_) ?_ ?_
  · simp only [s0, sP, eR]
    exact ⟨hmono t htζ (hi0 i), hmono t htζ (hiP i)⟩
  · simp only [s0, hWz, eR]
    exact lt_of_le_of_ne (hwR t htζ A.i0) (hs'.2 A.i0)
  · simp only [sM, eL]
    exact hanti t htζ (hjM j)
  · simp only [sM, hWz, eL]
    exact lt_of_le_of_ne (hLw t htζ A.jM) (Ne.symm (hs'.1 A.jM))
  · have h := hQ t ⟨hat, htb⟩
    simp only [sQ] at h
    exact (div_le_iff₀ hU.2.1).1 h

/-- **One phase of the group test.** Between stopping times `ρ ≤ τ ≤ ssig`, on an event `C` of
`ρ` on which `D/Y ≤ q₁` during `[ρ, τ]`, the test weighted by a variable measurable at `ρ` does not
increase in mean. -/
theorem phase_step {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ} {A : SData nL nR} {q1 m Lv : ℝ} {n : ℕ}
    (hok : SOk A S.ρL S.ρR q1 m) (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion A) (sQ A) Lv n) (hAq : A.q = S.q)
    (hiP : ∀ i, i ≤ A.iP) (hi0 : ∀ i, A.i0 ≤ i) (hjM : ∀ j, A.jM ≤ j)
    {ρ τ : Ω → ℝ≥0} (hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0))
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) (hρτ : ∀ ω, ρ ω ≤ τ ω)
    (hτσ : ∀ ω, τ ω ≤ ssig A S G T Lv n ω) {C : Set Ω}
    (hC : MeasurableSet[hρ.measurableSpace] C)
    (hQ : ∀ ω ∈ C, ∀ t ∈ Icc (ρ ω) (τ ω), sQ A (S.Lam G (T n) t ω, S.Bg G t ω) ≤ q1)
    {X : Ω → ℝ≥0∞} (hX : Measurable[hρ.measurableSpace] X) :
    ∫⁻ ω in C, X ω * ENNReal.ofReal (sobs A (S.Lam G (T n) (τ ω) ω, S.Bg G (τ ω) ω)) ∂P ≤
      ∫⁻ ω in C, X ω * ENNReal.ofReal (sobs A (S.Lam G (T n) (ρ ω) ω, S.Bg G (ρ ω) ω)) ∂P :=
  (loc_sobs (P := P) A hok.x_pos hq hG hGm hW hVL hVR hBm hBg hT hX0).lintegral_le
    (fun _ _ => (Real.exp_pos _).le) hρ hτ hρτ hτσ hC
    (fun ω hω => ae_itoGen_sobs_le_of hok hq hG hX0 hAq hiP hi0 hjM ω (hτσ ω) (hQ ω hω)) hX

end Group

end IGBlueprint.Lib.N10_5
