import InteractingSLE.Spec.Ito.Localize
import InteractingSLE.Frozen.Spec.IsIntegratedSLEPath

/-!
# Node 9.2: optional stopping from a stopping time, and summation by parts

* `integral_le_between`: optional stopping for the localized Itô formula between two bounded
  stopping times `τ ≤ σ`. The observable `Φ` only needs to be `C³` near the state on `[τ, σ]`
  and its Itô drift only needs to be nonpositive there: before `τ` the state may leave the
  smooth region. This is the start "from `s = log(2 + 2B/α)` on" of IG.tex 3637-3642, where the
  observable `Q^a(1/4 + J^α)` is not defined at time `0` (the two opening images coincide).
  Proof: a smooth cutoff makes `Φ` a global compactly supported `C³` function `F` equal to `Φ`
  near the compact set; Leo's `martingale_itoDynkin` gives a continuous martingale for `F`, and
  Leo's optional sampling for right-continuous martingales compares its values at `τ` and `σ`.
* `sum_mul_sub_le`, `sum_mul_div_le`, `le_sum_mul_div`: summation by parts of IG.tex 3579-3582
  without indices. With weights `U/d_i ∈ (0, 1]` decreasing in the distance `d_i`, every
  superlevel set of the weights is a set of marks `{x_j ≤ x_k}`, so cumulative bounds give
  `p ≤ B` and `q ≥ r` (`r ≤ 0`).
* `vR_eq_of_xR_eq`: two right marks at the same place keep the same image along Leo's path
  (`IsIntegratedSLEPath`); this is the tie hypothesis of `sum_mul_div_le`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N9_2Proc

open InteractingSLE InteractingSLE.Ito

/-! ### Optional stopping between two stopping times -/

section Between

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Optional stopping from a stopping time.** -/
theorem integral_le_between [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓖 B P)
    (hBc : ∀ ω, Continuous (B · ω)) {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 3 Φ U) {Kc : Set (E × ℝ)} (hKc : IsCompact Kc) (hKU : Kc ⊆ U)
    {τ σ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0))
    (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)) (hτσ : ∀ ω, τ ω ≤ σ ω)
    {N : ℝ≥0} (hσN : ∀ ω, σ ω ≤ N) {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E}
    (hΛm : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ ω)) ω)
    (hlam : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω))
    (hΛ : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω)
    {Kb : ℝ} (hKb : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb)
    (hK : ∀ ω (t : ℝ≥0), τ ω ≤ t → t ≤ σ ω → (Λ t ω, B t ω) ∈ Kc)
    (hgen : ∀ ω, ∀ᵐ s ∂(volume.restrict (Ioc (τ ω : ℝ) (σ ω))),
      itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0)
    (hmσ : Measurable fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω))
    (hmτ : Measurable fun ω => Φ (Λ (τ ω) ω, B (τ ω) ω)) :
    ∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P ≤ ∫ ω, Φ (Λ (τ ω) ω, B (τ ω) ω) ∂P := by
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := exists_cutoff hKc hU hKU
  set F : E × ℝ → ℝ := fun p => χ p * Φ p with hFdef
  have hF : ContDiff ℝ 3 F := contDiff_mul_of_tsupport_subset hU hΦ hχ hχU
  have hFc : HasCompactSupport F := hχc.mul_right
  have hFΦ : ∀ p ∈ Kc, F =ᶠ[𝓝 p] Φ := fun p hp => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hp)] with q hq
    simp [hFdef, hq]
  obtain ⟨C, -, hF0, hD1, hD2, -, -, -⟩ := exists_bound_of_contDiff_three hF hFc
  -- the frozen path and its density, as in Leo's `martingale_itoLocalized`
  set Λt : ℝ≥0 → Ω → E := fun t ω => Λ (min t (σ ω)) ω with hΛt
  set lt : ℝ → Ω → E := fun s ω => (Ioc (0 : ℝ) (σ ω)).indicator (fun s => lam s ω) s with hlt
  have hlti : ∀ ω, Integrable (fun s => lt s ω) := fun ω => by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (σ ω).coe_nonneg).1 (hlam ω)
    exact (integrable_indicator_iff measurableSet_Ioc).2 this
  have hlt_int : ∀ ω (t : ℝ≥0), ∫ s in (0 : ℝ)..t, lt s ω =
      ∫ s in (0 : ℝ)..(min t (σ ω) : ℝ≥0), lam s ω := by
    intro ω t
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le (min t (σ ω)).coe_nonneg,
      setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self, NNReal.coe_min]
  have hΛt_eq : ∀ ω (t : ℝ≥0), Λt t ω = Λt 0 ω + ∫ s in (0 : ℝ)..t, lt s ω := by
    intro ω t
    simp only [hΛt, zero_min, hlt_int]
    exact hΛ ω _ (min_le_right _ _)
  have hKt : ∀ ω, ∫ s, ‖lt s ω‖ ≤ Kb := by
    intro ω
    have : (fun s => ‖lt s ω‖) = (Ioc (0 : ℝ) (σ ω)).indicator (fun s => ‖lam s ω‖) := by
      funext s; simp only [hlt, norm_indicator_eq_indicator_norm]
    rw [this, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (σ ω).coe_nonneg]
    exact hKb ω
  have hM : Martingale (itoDynkinProcess F Λt lt B) 𝓖 P :=
    martingale_itoDynkin hB hBc hF hFc hΛm hlti hΛt_eq hKt
  have hMc := continuous_itoDynkinProcess hBc hF hFc hlti hΛt_eq
  have hrc : ∀ ω t, ContinuousWithinAt (itoDynkinProcess F Λt lt B · ω) (Ici t) t :=
    fun ω t => (hMc ω).continuousWithinAt
  -- optional sampling between `τ` and `σ`
  have hτ' : ∀ ω, ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((σ ω : ℝ≥0) : WithTop ℝ≥0) :=
    fun ω => WithTop.coe_le_coe.2 (hτσ ω)
  have hσN' : ∀ ω, ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
    fun ω => WithTop.coe_le_coe.2 (hσN ω)
  have hτN' : ∀ ω, ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((N : ℝ≥0) : WithTop ℝ≥0) :=
    fun ω => (hτ' ω).trans (hσN' ω)
  have hopt := setIntegral_stoppedValue_eq_of_rightContinuous hM hrc hτ hσ hτ' hσN'
    MeasurableSet.univ
  have hiσ := (tendsto_lintegral_stoppedValue_dyadicUpperTime hM.supermartingale hrc hσ
    hσN').2.1
  have hiτ := (tendsto_lintegral_stoppedValue_dyadicUpperTime hM.supermartingale hrc hτ
    hτN').2.1
  have hsv : ∀ ρ : Ω → ℝ≥0, stoppedValue (itoDynkinProcess F Λt lt B)
      (fun ω => (ρ ω : WithTop ℝ≥0)) = fun ω => itoDynkinProcess F Λt lt B (ρ ω) ω :=
    fun ρ => by
      funext ω
      show itoDynkinProcess F Λt lt B (WithTop.untopA ((ρ ω : ℝ≥0) : WithTop ℝ≥0)) ω = _
      first
        | rfl
        | simp [WithTop.untopA, WithTop.untopD]
  rw [hsv] at hiσ hiτ
  simp only [setIntegral_univ, hsv] at hopt
  -- pathwise identities on `[τ, σ]`
  have hmin : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λt t ω = Λ t ω := fun ω t ht => by
    simp only [hΛt, min_eq_left ht]
  have hgi : ∀ ω (a b : ℝ), IntervalIntegrable
      (fun s : ℝ => itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) volume a b :=
    fun ω a b => intervalIntegrable_itoGen hF hD1 hD2
      (((continuous_of_eq_add_integral hlti hΛt_eq ω).comp continuous_real_toNNReal).prodMk
        ((hBc ω).comp continuous_real_toNNReal)) (hlti ω) a b
  have hI : ∀ ω, (∫ s in (τ ω : ℝ)..(σ ω),
      itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) ≤ 0 := by
    intro ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 (hτσ ω))]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hgen ω, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    have hs0 : 0 ≤ s := (τ ω).coe_nonneg.trans hsI.1.le
    have hsσ : s.toNNReal ≤ σ ω := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hsI.2
    have hτs : τ ω ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
      exact hsI.1.le
    have hlts : lt s ω = lam s ω := by
      simp only [hlt]
      exact indicator_of_mem (show s ∈ Ioc (0 : ℝ) (σ ω) from
        ⟨lt_of_le_of_lt (τ ω).coe_nonneg hsI.1, hsI.2⟩) _
    show itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω) ≤ 0
    rw [hmin ω _ hsσ, hlts, itoGen_congr (hFΦ _ (hK ω _ hτs hsσ))]
    exact hs
  have hMeq : ∀ ω, itoDynkinProcess F Λt lt B (σ ω) ω - itoDynkinProcess F Λt lt B (τ ω) ω =
      Φ (Λ (σ ω) ω, B (σ ω) ω) - Φ (Λ (τ ω) ω, B (τ ω) ω) -
        ∫ s in (τ ω : ℝ)..(σ ω), itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω) := by
    intro ω
    simp only [itoDynkinProcess]
    rw [hmin ω _ le_rfl, hmin ω _ (hτσ ω), (hFΦ _ (hK ω _ (hτσ ω) le_rfl)).eq_of_nhds,
      (hFΦ _ (hK ω _ le_rfl (hτσ ω))).eq_of_nhds,
      ← intervalIntegral.integral_add_adjacent_intervals (hgi ω 0 (τ ω)) (hgi ω (τ ω) (σ ω))]
    ring
  -- integrability
  have hbd : ∀ ω (t : ℝ≥0), τ ω ≤ t → t ≤ σ ω → |Φ (Λ t ω, B t ω)| ≤ C :=
    fun ω t h1 h2 => by
      rw [← (hFΦ _ (hK ω t h1 h2)).eq_of_nhds]
      exact hF0 _
  have hiΦσ : Integrable (fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω)) P :=
    Integrable.of_bound hmσ.aestronglyMeasurable C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact hbd ω _ (hτσ ω) le_rfl)
  have hiΦτ : Integrable (fun ω => Φ (Λ (τ ω) ω, B (τ ω) ω)) P :=
    Integrable.of_bound hmτ.aestronglyMeasurable C (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact hbd ω _ le_rfl (hτσ ω))
  have hIint : Integrable (fun ω => ∫ s in (τ ω : ℝ)..(σ ω),
      itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) P := by
    refine ((hiΦσ.sub hiΦτ).sub (hiσ.sub hiτ)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    linarith [hMeq ω]
  have e1 : ∫ ω, (itoDynkinProcess F Λt lt B (σ ω) ω - itoDynkinProcess F Λt lt B (τ ω) ω) ∂P =
      (∫ ω, itoDynkinProcess F Λt lt B (σ ω) ω ∂P) -
        ∫ ω, itoDynkinProcess F Λt lt B (τ ω) ω ∂P := integral_sub hiσ hiτ
  have e2 : ∫ ω, (Φ (Λ (σ ω) ω, B (σ ω) ω) - Φ (Λ (τ ω) ω, B (τ ω) ω) -
      ∫ s in (τ ω : ℝ)..(σ ω), itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) ∂P =
      (∫ ω, (Φ (Λ (σ ω) ω, B (σ ω) ω) - Φ (Λ (τ ω) ω, B (τ ω) ω)) ∂P) -
        ∫ ω, (∫ s in (τ ω : ℝ)..(σ ω),
          itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) ∂P :=
    integral_sub (hiΦσ.sub hiΦτ) hIint
  have e3 : ∫ ω, (Φ (Λ (σ ω) ω, B (σ ω) ω) - Φ (Λ (τ ω) ω, B (τ ω) ω)) ∂P =
      (∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P) - ∫ ω, Φ (Λ (τ ω) ω, B (τ ω) ω) ∂P :=
    integral_sub hiΦσ hiΦτ
  have e4 := integral_congr_ae (μ := P) (Eventually.of_forall hMeq)
  have h2 : ∫ ω, (∫ s in (τ ω : ℝ)..(σ ω),
      itoGen F (Λt s.toNNReal ω, B s.toNNReal ω) (lt s ω)) ∂P ≤ 0 := integral_nonpos hI
  linarith [hopt, e1, e2, e3, e4, h2]

end Between

/-! ### Summation by parts without indices -/

/-- Peeling the smallest weight. -/
theorem sum_mul_sub_le {ι : Type*} [DecidableEq ι] (ρ c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (s : Finset ι) : ∀ m M : ℝ, (∀ i ∈ s, m ≤ c i) → (∀ i ∈ s, c i ≤ M) → m ≤ M →
      (∀ i ∈ s, m < c i → ∑ j ∈ s.filter (fun j => c i ≤ c j), ρ j ≤ B) →
      ∑ i ∈ s, ρ i * (c i - m) ≤ B * (M - m) := by
  induction s using Finset.induction_on_min_value (f := c)
  · intro m M _ _ hmM _
    rw [Finset.sum_empty]
    exact mul_nonneg hB (sub_nonneg.2 hmM)
  · rename_i a s ha hmin ih
    intro m M hm hM hmM hS
    have hma : m ≤ c a := hm a (Finset.mem_insert_self a s)
    have haM : c a ≤ M := hM a (Finset.mem_insert_self a s)
    have ih' := ih (c a) M hmin (fun i hi => hM i (Finset.mem_insert_of_mem hi)) haM
      (fun i hi hai => by
        have h := hS i (Finset.mem_insert_of_mem hi) (lt_of_le_of_lt hma hai)
        rwa [Finset.filter_insert, if_neg (not_le.2 hai)] at h)
    have hsplit : ∑ i ∈ insert a s, ρ i * (c i - m) =
        (c a - m) * ∑ i ∈ insert a s, ρ i + ∑ i ∈ s, ρ i * (c i - c a) := by
      have h1 : ∑ i ∈ s, ρ i * (c i - m) =
          ∑ i ∈ s, ((c a - m) * ρ i + ρ i * (c i - c a)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      ring
    have hlast : (c a - m) * ∑ i ∈ insert a s, ρ i ≤ (c a - m) * B := by
      rcases eq_or_lt_of_le hma with h | h
      · rw [← h, sub_self, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hma)
        have h2 := hS a (Finset.mem_insert_self a s) h
        have hf : (insert a s).filter (fun j => c a ≤ c j) = insert a s := by
          refine Finset.filter_true_of_mem fun j hj => ?_
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact le_rfl
          · exact hmin j hj
        rwa [hf] at h2
    rw [hsplit]
    linarith [ih', hlast]

/-- **Summation by parts** (IG.tex 3579-3582): weights `U/d_i ∈ (0, 1]` with `d` monotone along
the marks, and cumulative sums at most `B`, give `∑ ρ_i U/d_i ≤ B`. Marks at the same place must
have the same `d` (`htie`). -/
theorem sum_mul_div_le {n : ℕ} {x ρ d : Fin n → ℝ} (hx : Monotone x) (hd : Monotone d)
    (htie : ∀ i j, x i = x j → d i = d j) {U B : ℝ} (hU : 0 < U) (hUd : ∀ i, U ≤ d i)
    (hB : 0 ≤ B) (hcum : ∀ k, ∑ j ∈ Finset.univ.filter (fun j => x j ≤ x k), ρ j ≤ B) :
    ∑ i, ρ i * (U / d i) ≤ B := by
  have hd0 : ∀ i, 0 < d i := fun i => hU.trans_le (hUd i)
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < U / d i →
      ∑ j ∈ Finset.univ.filter (fun j => U / d i ≤ U / d j), ρ j ≤ B := by
    intro i _ _
    have hset : Finset.univ.filter (fun j => U / d i ≤ U / d j) =
        Finset.univ.filter (fun j => d j ≤ d i) :=
      Finset.filter_congr fun j _ => div_le_div_iff_of_pos_left hU (hd0 i) (hd0 j)
    set T := Finset.univ.filter (fun j => d j ≤ d i) with hT
    have hTne : T.Nonempty := ⟨i, by simp [hT]⟩
    set k := T.max' hTne with hk
    have hkT : d k ≤ d i := by
      have := T.max'_mem hTne
      rw [← hk, hT, Finset.mem_filter] at this
      exact this.2
    have hset2 : T = Finset.univ.filter (fun j => x j ≤ x k) := by
      ext j
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact hx (T.le_max' j (by simp [hT, hj]))
      · intro hj
        rcases le_total j k with hjk | hkj
        · exact (hd hjk).trans hkT
        · have hxe : x j = x k := le_antisymm hj (hx hkj)
          rw [htie j k hxe]
          exact hkT
    rw [hset, hset2]
    exact hcum k
  have h := sum_mul_sub_le ρ (fun i => U / d i) hB Finset.univ 0 1
    (fun i _ => (div_pos hU (hd0 i)).le) (fun i _ => (div_le_one (hd0 i)).2 (hUd i))
    zero_le_one hS
  simpa using h

/-- The lower bound: cumulative sums at least `r ≤ 0` give `r ≤ ∑ ρ_i U/d_i`. -/
theorem le_sum_mul_div {n : ℕ} {x ρ d : Fin n → ℝ} (hx : Monotone x) (hd : Monotone d)
    (htie : ∀ i j, x i = x j → d i = d j) {U r : ℝ} (hU : 0 < U) (hUd : ∀ i, U ≤ d i)
    (hr : r ≤ 0) (hcum : ∀ k, r ≤ ∑ j ∈ Finset.univ.filter (fun j => x j ≤ x k), ρ j) :
    r ≤ ∑ i, ρ i * (U / d i) := by
  have h := sum_mul_div_le (ρ := fun i => -ρ i) hx hd htie hU hUd (neg_nonneg.2 hr)
    (fun k => by
      rw [Finset.sum_neg_distrib]
      exact neg_le_neg (hcum k))
  simp only [neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-! ### Marks at the same place keep the same image -/

theorem two_div_sub (a b : ℝ) : 2 / (a - b) = -2 * (b - a)⁻¹ := by
  rw [← neg_sub b a, div_neg, div_eq_mul_inv]
  ring

/-- Two right marks at the same place keep the same image (`IsIntegratedSLEPath`). -/
theorem vR_eq_of_xR_eq {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath a xL xR ρL ρR w vL vR b ζ) {i j : Fin nR} (hij : i ≤ j)
    (hx : xR i = xR j) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) : vR i t = vR j t := by
  obtain ⟨-, -, -, -, -, -, -, -, hwle, hmono, -, hgapR, -, -, hvR, -, hcolR, -, -, -⟩ := h
  have hle : vR i t ≤ vR j t := hmono t ht hij
  have hint : ∀ k, IntervalIntegrable
      (fun s : ℝ => 2 / (vR k s.toNNReal - w s.toNNReal)) volume 0 t := fun k => by
    have := (hgapR t ht k).const_mul (-2)
    simpa only [two_div_sub] using this
  have hD : vR j t - vR i t = ∫ s in (0 : ℝ)..t,
      (2 / (vR j s.toNNReal - w s.toNNReal) - 2 / (vR i s.toNNReal - w s.toNNReal)) := by
    rw [intervalIntegral.integral_sub (hint j) (hint i), hvR t ht j, hvR t ht i, hx]
    ring
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), ¬ (0 ≤ s ∧ ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ ∧
      w s.toNNReal = vR i s.toNNReal) :=
    ae_iff.2 (by simpa only [not_not] using hcolR i)
  have hf := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume) t.coe_nonneg
    (f := fun s : ℝ =>
      -(2 / (vR j s.toNNReal - w s.toNNReal) - 2 / (vR i s.toNNReal - w s.toNNReal))) (by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
      have hst : s.toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]
        exact hsI.2
      have hsz : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht
      have hne : w s.toNNReal ≠ vR i s.toNNReal := fun he => hs ⟨hsI.1, hsz, he⟩
      have h1 : w s.toNNReal ≤ vR i s.toNNReal := hwle _ hsz i
      have h2 : vR i s.toNNReal ≤ vR j s.toNNReal := hmono _ hsz hij
      have hp : 0 < vR i s.toNNReal - w s.toNNReal := sub_pos.2 (lt_of_le_of_ne h1 hne)
      show (0 : ℝ) ≤ -(2 / (vR j s.toNNReal - w s.toNNReal) -
        2 / (vR i s.toNNReal - w s.toNNReal))
      rw [neg_nonneg, sub_nonpos]
      exact div_le_div_of_nonneg_left zero_le_two hp (by linarith))
  rw [intervalIntegral.integral_neg] at hf
  exact le_antisymm hle (by linarith)

end IGBlueprint.Lib.N9_2Proc
