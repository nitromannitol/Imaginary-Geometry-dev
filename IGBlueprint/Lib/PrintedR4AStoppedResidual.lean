import InteractingSLE.Spec.Ito.Gm2Lifetime
import InteractingSLE.Stochastic.Martingale.OptionalSampling

/-!
# Local martingales stopped at a stopping time before the lifetime

* `martingale_of_tendsto_bounded`: a bounded pointwise limit of martingales is a martingale.
* `isCLMBefore_top_of_martingale_seq`: a continuous adapted process is a local martingale if,
  stopped at times that eventually do not matter, it is a martingale.
* `isCLMBefore_top_residual_stopped`: the mixed Itô formula for a state that is only described up to
  a stopping time.  No announcing times are needed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal ENNReal Topology

namespace IGBlueprint.PrintedIV

open InteractingSLE.Ito.Gm2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}

/-- A bounded pointwise limit of martingales is a martingale. -/
theorem martingale_of_tendsto_bounded [IsFiniteMeasure P] {N : ℕ → ℝ≥0 → Ω → ℝ}
    {Y : ℝ≥0 → Ω → ℝ} (hY : StronglyAdapted 𝓖 Y) (hN : ∀ n, Martingale (N n) 𝓖 P)
    (C : ℝ≥0 → ℝ) (hb : ∀ n t, ∀ᵐ ω ∂P, |N n t ω| ≤ C t)
    (hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => N n t ω) atTop (𝓝 (Y t ω))) :
    Martingale Y 𝓖 P := by
  have hYm : ∀ t, AEStronglyMeasurable (Y t) P := fun t =>
    ((hY t).mono (𝓖.le t)).aestronglyMeasurable
  have hint : ∀ t, Integrable (Y t) P := by
    intro t
    refine Integrable.of_bound (hYm t) (C t) ?_
    filter_upwards [hlim t, ae_all_iff.2 fun n => hb n t] with ω h hC
    rw [Real.norm_eq_abs]
    exact le_of_tendsto h.abs (Eventually.of_forall hC)
  have hset : ∀ (t : ℝ≥0) (s : Set Ω),
      Tendsto (fun n => ∫ ω in s, N n t ω ∂P) atTop (𝓝 (∫ ω in s, Y t ω ∂P)) := by
    intro t s
    refine tendsto_integral_of_dominated_convergence (fun _ => C t)
      (fun n => (((hN n).integrable t).aestronglyMeasurable).restrict) (integrable_const _)
      (fun n => ae_restrict_of_ae ?_) (ae_restrict_of_ae (hlim t))
    filter_upwards [hb n t] with ω h
    rwa [Real.norm_eq_abs]
  refine ⟨hY, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le i) (hint j)
    (fun s _ _ => (hint i).integrableOn) (fun s hs _ => ?_) (hY i).aestronglyMeasurable).symm
  exact tendsto_nhds_unique (hset i s)
    ((hset j s).congr fun n => ((hN n).setIntegral_eq hij hs).symm)

/-- A martingale cut off outside a set known at time `0` is a martingale. -/
theorem martingale_indicator_zero [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓖 P)
    {S : Set Ω} (hS : MeasurableSet[𝓖 0] S) : Martingale (fun t => S.indicator (M t)) 𝓖 P := by
  refine ⟨fun t => (hM.1 t).indicator (𝓖.mono bot_le _ hS), fun i j hij => ?_⟩
  refine (condExp_indicator (hM.integrable j) (𝓖.mono bot_le _ hS)).trans ?_
  filter_upwards [hM.2 i j hij] with ω h
  by_cases hω : ω ∈ S
  · simp only [indicator_of_mem hω, h]
  · simp only [indicator_of_notMem hω]

/-- A continuous adapted process is a local martingale if, stopped at times that eventually do not
matter, it is a martingale. -/
theorem isCLMBefore_top_of_martingale_seq [IsProbabilityMeasure P] {V : ℝ≥0 → Ω → ℝ}
    (hVm : ∀ t, Measurable[𝓖 t] (V t)) (hVc : ∀ ω, Continuous (V · ω)) {r : ℕ → Ω → ℝ≥0}
    {S : ℕ → Set Ω}
    (hM : ∀ k, Martingale (fun t => (S k).indicator fun ω => V (min t (r k ω)) ω) 𝓖 P)
    (hex : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ S k ∧ ∀ t, V (min t (r k ω)) ω = V t ω) :
    IsCLMBefore 𝓖 P ⊤ V := by
  have hVsa : StronglyAdapted 𝓖 V := fun t => (hVm t).stronglyMeasurable
  have hBm : ∀ (n : ℕ) t, Measurable[𝓖 t] fun ω => |V t ω| - n := fun n t =>
    (continuous_abs.measurable.comp (hVm t)).sub measurable_const
  have hBc : ∀ (n : ℕ) ω, Continuous fun t => |V t ω| - n := fun n ω =>
    (hVc ω).abs.sub continuous_const
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω =>
    min (firstNonneg (fun t ω => |V t ω| - n) ω) ((n : ℝ≥0) : WithTop ℝ≥0) with hσdef
  have hσ : ∀ n, IsStoppingTime 𝓖 (σ n) := fun n =>
    (isStoppingTime_firstNonneg (hBm n) (hBc n)).min_const _
  have hσtop : ∀ n ω, σ n ω < ⊤ := fun n ω =>
    lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top _)
  refine ⟨Eventually.of_forall fun ω => (hVc ω).continuousOn, σ, hσ,
    fun n ω => Or.inr (hσtop n ω), Eventually.of_forall fun ω r _ => ?_, fun n => ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).exists_bound_of_continuousOn
      (hVc ω).continuousOn
    obtain ⟨n0, hn0⟩ := exists_nat_gt (max M (r : ℝ))
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hnn : max M (r : ℝ) < n := hn0.trans_le (by exact_mod_cast hn)
    refine lt_min (lt_firstNonneg (hBc n) fun s hs => ?_) (WithTop.coe_lt_coe.2 ?_)
    · have h := hM s ⟨bot_le, hs⟩
      rw [Real.norm_eq_abs] at h
      have := (le_max_left M (r : ℝ)).trans_lt hnn
      linarith
    · have := (le_max_right M (r : ℝ)).trans_lt hnn
      exact_mod_cast this
  set Sp : Set Ω := {ω | 0 < σ n ω} with hSp
  have hS : MeasurableSet[𝓖 0] Sp := (hσ n).measurableSet_gt 0
  have hN : stoppedProcess (fun t => Sp.indicator (V t)) (σ n) =
      fun t => Sp.indicator (stoppedProcess V (σ n) t) := by
    funext t ω; simp only [stoppedProcess_indicator_comm]
  rw [hN]
  set Mk : ℕ → ℝ≥0 → Ω → ℝ := fun k t => (S k).indicator fun ω => V (min t (r k ω)) ω with hMk
  have hMkc : ∀ k ω, Continuous fun t => Mk k t ω := by
    intro k ω
    by_cases h : ω ∈ S k
    · simp only [hMk, indicator_of_mem h]
      exact (hVc ω).comp (continuous_id.min continuous_const)
    · simp only [hMk, indicator_of_notMem h]
      exact continuous_const
  have hNk : ∀ k, Martingale (fun t => Sp.indicator (stoppedProcess (Mk k) (σ n) t)) 𝓖 P := fun k =>
    martingale_indicator_zero (InteractingSLE.Martingale.stoppedProcess_of_rightContinuous (hM k)
      (fun ω t => (hMkc k ω).continuousWithinAt) (hσ n)) hS
  have hVst : StronglyAdapted 𝓖 (stoppedProcess V (σ n)) :=
    (InteractingSLE.isStronglyProgressive_of_rightContinuous hVsa fun ω t =>
      (hVc ω).continuousWithinAt).stronglyAdapted_stoppedProcess (hσ n)
  have htime : ∀ ω, ∃ c : ℝ≥0, σ n ω = (c : WithTop ℝ≥0) := fun ω => by
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (hσtop n ω).ne
    exact ⟨c, hc.symm⟩
  have hsv : ∀ (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) (c : ℝ≥0), σ n ω = (c : WithTop ℝ≥0) → ∀ t,
      stoppedProcess Z (σ n) t ω = Z (min t c) ω := by
    intro Z ω c hc t
    simp only [stoppedProcess, hc]
    rw [← WithTop.coe_min]
    rfl
  have hbdV : ∀ ω ∈ Sp, ∀ c : ℝ≥0, σ n ω = (c : WithTop ℝ≥0) → ∀ s : ℝ≥0, s ≤ c → |V s ω| ≤ n := by
    intro ω hω c hc s hs
    have hpos : 0 < firstNonneg (fun t ω => |V t ω| - n) ω :=
      lt_of_lt_of_le hω (min_le_left _ _)
    have hle : (s : WithTop ℝ≥0) ≤ firstNonneg (fun t ω => |V t ω| - n) ω := by
      refine le_trans ?_ (min_le_left _ ((n : ℝ≥0) : WithTop ℝ≥0))
      change (s : WithTop ℝ≥0) ≤ σ n ω
      rw [hc]; exact WithTop.coe_le_coe.2 hs
    have := le_zero_of_le_firstNonneg (hBc n) hpos hle
    linarith
  refine martingale_of_tendsto_bounded (fun t => (hVst t).indicator (𝓖.mono bot_le _ hS)) hNk
    (fun _ => (n : ℝ)) (fun k t => Eventually.of_forall fun ω => ?_) (fun t => ?_)
  · by_cases hω : ω ∈ Sp
    · rw [indicator_of_mem hω]
      obtain ⟨c, hc⟩ := htime ω
      rw [hsv (Mk k) ω c hc]
      by_cases h : ω ∈ S k
      · simp only [hMk, indicator_of_mem h]
        exact hbdV ω hω c hc _ ((min_le_left _ _).trans (min_le_right _ _))
      · simp only [hMk, indicator_of_notMem h, abs_zero]; positivity
    · rw [indicator_of_notMem hω, abs_zero]; positivity
  · filter_upwards [hex] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with k hk
    obtain ⟨c, hc⟩ := htime ω
    by_cases h : ω ∈ Sp
    · rw [indicator_of_mem h, indicator_of_mem h, hsv V ω c hc, hsv (Mk k) ω c hc]
      simp only [hMk, indicator_of_mem hk.1]
      exact (hk.2 _).symm
    · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- A process adapted and continuous up to `τ`, read at `min t τ`, is adapted. -/
theorem measurable_min_of_continuousOn {G : Type*} [TopologicalSpace G]
    [TopologicalSpace.PseudoMetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    {Z : ℝ≥0 → Ω → G} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hZ : ∀ t, Measurable[𝓖 t] (Z t)) (hc : ∀ ω, ContinuousOn (Z · ω) (Iic (τ ω))) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => Z (min t (τ ω)) ω := by
  set r : Ω → ℝ≥0 := fun ω => min t (τ ω) with hr
  have hrm : Measurable[𝓖 t] r := by
    have h : Measurable[𝓖 t] fun ω => (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA :=
      ((isStronglyProgressive_min_stopping_time hτ).stronglyAdapted t).measurable
    have he : r = fun ω => (min (t : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0)).untopA := by
      funext ω
      rw [← WithTop.coe_min]; rfl
    rw [he]; exact h
  set k : ℕ → Ω → ℕ := fun n ω => ⌊(r ω : ℝ) * 2 ^ n⌋₊ with hk
  set q : ℕ → ℕ → ℝ≥0 := fun n j => min (Real.toNNReal ((j : ℝ) / 2 ^ n)) t with hq
  have hq1 : ∀ n ω, (((k n ω : ℝ) / 2 ^ n) : ℝ) ≤ r ω := fun n ω => by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hqr : ∀ n ω, q n (k n ω) ≤ r ω := fun n ω =>
    (min_le_left _ _).trans (Real.toNNReal_le_iff_le_coe.2 (hq1 n ω))
  have hqv : ∀ n ω, (q n (k n ω) : ℝ) = (k n ω : ℝ) / 2 ^ n := fun n ω => by
    have h0 : (0 : ℝ) ≤ (k n ω : ℝ) / 2 ^ n := by positivity
    have hle : Real.toNNReal ((k n ω : ℝ) / 2 ^ n) ≤ t :=
      (Real.toNNReal_le_iff_le_coe.2 (hq1 n ω)).trans (min_le_left _ _)
    simp only [hq, min_eq_left hle, Real.coe_toNNReal _ h0]
  have hkm : ∀ n, Measurable[𝓖 t] (k n) := fun n =>
    Nat.measurable_floor.comp ((measurable_coe_nnreal_real.comp hrm).mul_const _)
  have hfm : ∀ n, Measurable[𝓖 t] fun ω => Z (q n (k n ω)) ω := by
    intro n A hA
    have he : (fun ω => Z (q n (k n ω)) ω) ⁻¹' A =
        ⋃ j : ℕ, k n ⁻¹' {j} ∩ Z (q n j) ⁻¹' A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ => by rwa [hj]⟩
    rw [he]
    refine MeasurableSet.iUnion fun j => (hkm n (measurableSet_singleton j)).inter ?_
    exact 𝓖.mono (min_le_right _ _) _ (hZ (q n j) hA)
  refine @measurable_of_tendsto_metrizable Ω G (𝓖 t) _ _ _ _ _ _ hfm (tendsto_pi_nhds.2 fun ω => ?_)
  have hqt : Tendsto (fun n => q n (k n ω)) atTop (𝓝[Iic (τ ω)] (r ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      (hqr n ω).trans (min_le_right _ _)⟩
    rw [← NNReal.tendsto_coe]
    simp only [hqv]
    have hlo : ∀ n, (r ω : ℝ) - (1 / 2) ^ n ≤ (k n ω : ℝ) / 2 ^ n := by
      intro n
      have h := Nat.lt_floor_add_one ((r ω : ℝ) * 2 ^ n)
      rw [le_div_iff₀ (by positivity), sub_mul, div_pow, one_pow,
        one_div_mul_cancel (by positivity)]
      simp only [hk]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => (r ω : ℝ) - (1 / 2) ^ n)
      (h := fun _ => (r ω : ℝ)) ?_ tendsto_const_nhds hlo fun n => hq1 n ω
    simpa using (tendsto_const_nhds (x := (r ω : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact Tendsto.comp (hc ω (r ω) (Set.mem_Iic.2 (min_le_right t (τ ω)))) hqt

section Residual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}
  {F : E × ℝ → ℝ} {O : Set (E × ℝ)} {X A : ℝ≥0 → Ω → ℝ}
  {Y : ℝ≥0 → Ω → E} {U : Fin m → Ω → StieltjesFunction ℝ≥0}
  {c : Fin m → ℝ≥0 → Ω → E} {a : Fin m → ℝ≥0 → Ω → ℝ}

/-- **The mixed Itô formula for a state described up to a stopping time.** -/
theorem isCLMBefore_top_residual_stopped [IsProbabilityMeasure P] {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hO : IsOpen O) (hF : ContDiffOn ℝ 3 F O)
    (hX : IsCLMBefore 𝓖 P ⊤ (fun t ω => X (min t (τ ω)) ω))
    (hXA : IsCLMBefore 𝓖 P ⊤ (fun t ω => X (min t (τ ω)) ω ^ 2 - A (min t (τ ω)) ω))
    (hXc : ∀ ω, ContinuousOn (X · ω) (Iic (τ ω)))
    (hYc : ∀ ω, ContinuousOn (Y · ω) (Iic (τ ω)))
    (hcc : ∀ k ω, ContinuousOn (c k · ω) (Iic (τ ω)))
    (hac : ∀ k ω, ContinuousOn (a k · ω) (Iic (τ ω)))
    (ha0 : ∀ k ω (u : ℝ≥0), u ≤ τ ω → 0 ≤ a k u ω)
    (hUc : ∀ k ω, Continuous (U k ω))
    (hY : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      Y t ω = Y 0 ω + ∑ k, ∫ u in Ioc 0 t, c k u ω ∂(U k ω).measure)
    (hA : ∀ ω (t : ℝ≥0), t ≤ τ ω → A t ω = ∑ k, ∫ u in Ioc 0 t, a k u ω ∂(U k ω).measure)
    (hO_path : ∀ ω (t : ℝ≥0), t ≤ τ ω → (Y t ω, X t ω) ∈ O)
    (hYa : ∀ t, Measurable[𝓖 t] (Y t)) (hca : ∀ k t, Measurable[𝓖 t] (c k t))
    (haa : ∀ k t, Measurable[𝓖 t] (a k t)) (hUa : ∀ k t, Measurable[𝓖 t] fun ω => U k ω t) :
    IsCLMBefore 𝓖 P ⊤ (fun t ω => residual F Y X U c a (min t (τ ω)) ω) ∧
      IsCLMBefore 𝓖 P ⊤ (fun t ω => residual F Y X U c a (min t (τ ω)) ω ^ 2 -
        bracket F Y X U a (min t (τ ω)) ω) := by
  have hmin : ∀ ω, Continuous fun t : ℝ≥0 => min t (τ ω) := fun ω =>
    continuous_id.min continuous_const
  have hmaps : ∀ ω (s : Set ℝ≥0), MapsTo (fun t => min t (τ ω)) s (Iic (τ ω)) :=
    fun ω s t _ => Set.mem_Iic.2 (min_le_right t (τ ω))
  have h0 : ∀ ω, min (0 : ℝ≥0) (τ ω) = 0 := fun ω => min_eq_left bot_le
  have hres : ∀ t ω, residual F (fun t ω => Y (min t (τ ω)) ω) (fun t ω => X (min t (τ ω)) ω)
      (fun k ω => stopStieltjes (U k ω) (τ ω)) (fun k t ω => c k (min t (τ ω)) ω)
      (fun k t ω => a k (min t (τ ω)) ω) t ω = residual F Y X U c a (min t (τ ω)) ω := by
    intro t ω
    unfold InteractingSLE.Ito.Gm2.residual
    simp only [h0]
    congr 1
    exact Finset.sum_congr rfl fun k _ => integral_stopStieltjes_comp_min (U k ω) (τ ω) t
      (fun u => driftDensity F Y X c a k u ω)
  have hbr : ∀ t ω, bracket F (fun t ω => Y (min t (τ ω)) ω) (fun t ω => X (min t (τ ω)) ω)
      (fun k ω => stopStieltjes (U k ω) (τ ω)) (fun k t ω => a k (min t (τ ω)) ω) t ω =
        bracket F Y X U a (min t (τ ω)) ω := by
    intro t ω
    unfold bracket
    exact Finset.sum_congr rfl fun k _ => integral_stopStieltjes_comp_min (U k ω) (τ ω) t
      (fun u => InteractingSLE.Ito.partialSnd F (Y u ω, X u ω) ^ 2 * a k u ω)
  obtain ⟨h1, h2⟩ := isCLMBefore_residual_and_bracket (P := P) (𝓕 := 𝓖) (F := F) (O := O)
    (ζ := fun _ => ⊤) (X := fun t ω => X (min t (τ ω)) ω) (A := fun t ω => A (min t (τ ω)) ω)
    (Y := fun t ω => Y (min t (τ ω)) ω) (U := fun k ω => stopStieltjes (U k ω) (τ ω))
    (c := fun k t ω => c k (min t (τ ω)) ω) (a := fun k t ω => a k (min t (τ ω)) ω)
    hO hF hX hXA
    (fun ω => (hXc ω).comp (hmin ω).continuousOn (hmaps ω _))
    (fun ω => (hYc ω).comp (hmin ω).continuousOn (hmaps ω _))
    (fun k ω => (hcc k ω).comp (hmin ω).continuousOn (hmaps ω _))
    (fun k ω => (hac k ω).comp (hmin ω).continuousOn (hmaps ω _))
    (fun k ω u _ => ha0 k ω _ (min_le_right _ _))
    (fun k ω => continuous_stopStieltjes (hUc k ω) _)
    (fun ω t _ => by
      simp only [h0]
      rw [Finset.sum_congr rfl fun k _ =>
        integral_stopStieltjes_comp_min (U k ω) (τ ω) t (fun u => c k u ω)]
      exact hY ω _ (min_le_right _ _))
    (fun ω t _ => by
      rw [Finset.sum_congr rfl fun k _ =>
        integral_stopStieltjes_comp_min (U k ω) (τ ω) t (fun u => a k u ω)]
      exact hA ω _ (min_le_right _ _))
    (fun ω t _ => hO_path ω _ (min_le_right _ _))
    (fun t => measurable_min_of_continuousOn hτ hYa hYc t)
    (fun k t => measurable_min_of_continuousOn hτ (hca k) (hcc k) t)
    (fun k t => measurable_min_of_continuousOn hτ (haa k) (hac k) t)
    (fun k t => measurable_min_of_continuousOn (Z := fun s ω => U k ω s) hτ (hUa k)
      (fun ω => (hUc k ω).continuousOn) t)
  refine ⟨?_, ?_⟩
  · simp only [funext fun t => funext fun ω => hres t ω] at h1
    exact h1
  · simp only [funext fun t => funext fun ω => hbr t ω,
      funext fun t => funext fun ω => hres t ω] at h2
    exact h2

end Residual

end IGBlueprint.PrintedIV

end
