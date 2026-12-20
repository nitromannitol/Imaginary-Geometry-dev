import IGBlueprint.Lib.SemimartIto
import IGBlueprint.Lib.N21_3Mod

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # Node 21.3: one mode as `ItoData` (IG.tex 9190-9215)

The localised mode martingales of N21_3Mod are turned into the data of the Itô formula.

* `flq n u`: the rational `⌊(n+1)u⌋/(n+1)`, in `[0, u]` and tending to `u`.
* `martingale_congr_ae`: a martingale stays one after changing each time slice on a null set, as
  long as the new slices are adapted.
* `integral_indicator_Icc`: `∫₀ᵗ 1_{[0,T]} f = ∫₀^{t∧T} f`.
* `itoData_mode`: let `Y` be continuous with increments bounded by `L` on `[0, T]`, and let its
  variance `V` drop along a density `dens ∈ [0, D]` outside a null set. If `1_B Y_{t∧T}` and
  `1_B (Y_{t∧T}² + W_t)` are martingales, where `W_t = V_{t∧T}` a.e. and `B = {|Y_0| ≤ K, V_0 ≤ K}`,
  then there is a measurable null set `N` such that `1_{B∖N} Y_{t∧T}` with bracket density
  `1_{B∖N} 1_{[0,T]} dens` is `ItoData` with bound `K + L + D`. This needs a filtration in which
  measurable functions that are a.e. adapted are adapted (this holds for the record σ-algebras,
  `measurable_readSigma_of_ae`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint.Lib.Semimart

/-! ### Rational approximation from below -/

/-- `⌊(n+1)u⌋/(n+1)`. -/
def flq (n : ℕ) (u : ℝ) : ℚ := (⌊((n : ℝ) + 1) * u⌋₊ : ℚ) / ((n : ℚ) + 1)

theorem flq_cast (n : ℕ) (u : ℝ) :
    ((flq n u : ℚ) : ℝ) = (⌊((n : ℝ) + 1) * u⌋₊ : ℝ) / ((n : ℝ) + 1) := by
  simp only [flq, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]

theorem flq_nonneg (n : ℕ) (u : ℝ) : 0 ≤ ((flq n u : ℚ) : ℝ) := by
  rw [flq_cast]; positivity

theorem flq_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : ((flq n u : ℚ) : ℝ) ≤ u := by
  rw [flq_cast, div_le_iff₀ (by positivity)]
  have := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hu)
  linarith

theorem lt_flq (u : ℝ) (n : ℕ) : u - 1 / ((n : ℝ) + 1) < ((flq n u : ℚ) : ℝ) := by
  rw [flq_cast, lt_div_iff₀ (by positivity)]
  have h1 := Nat.lt_floor_add_one (((n : ℝ) + 1) * u)
  have h2 : (u - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * u - 1 := by
    field_simp
  linarith

theorem tendsto_flq {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => ((flq n u : ℚ) : ℝ)) atTop (𝓝 u) := by
  have h1 : Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
    have := (tendsto_const_nhds (x := u) (f := (atTop : Filter ℕ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => (lt_flq u n).le) (fun n => flq_le hu n)

/-! ### Two general facts -/

theorem integral_indicator_Icc {f : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hint : ∀ a b, IntervalIntegrable ((Icc 0 T).indicator f) volume a b) :
    ∫ u in (0 : ℝ)..t, (Icc 0 T).indicator f u = ∫ u in (0 : ℝ)..(min t T), f u := by
  have hc : ∀ s, 0 ≤ s → s ≤ T →
      ∫ u in (0 : ℝ)..s, (Icc 0 T).indicator f u = ∫ u in (0 : ℝ)..s, f u := fun s hs hsT =>
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hs] at hu
      exact indicator_of_mem (show u ∈ Icc 0 T from ⟨hu.1, hu.2.trans hsT⟩) f
  rcases le_total t T with h | h
  · rw [min_eq_left h]; exact hc t ht h
  · rw [min_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 T) (hint T t),
      hc T hT le_rfl, intervalIntegral.integral_of_le h,
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => indicator_of_notMem
        (fun h' => absurd h'.2 (not_le.2 hu.1)) f, add_zero]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
theorem martingale_congr_ae {f f' : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P)
    (hm : ∀ t, StronglyMeasurable[𝓕 t] (f' t)) (he : ∀ t, f' t =ᵐ[P] f t) :
    Martingale f' 𝓕 P :=
  ⟨hm, fun s t hst => (condExp_congr_ae (he t)).trans ((hf.2 s t hst).trans (he s).symm)⟩

theorem indicator_diff_ae {B N : Set Ω} (hN : P N = 0) (f : Ω → ℝ) :
    (B \ N).indicator f =ᵐ[P] B.indicator f := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
  by_cases hB : x ∈ B
  · rw [indicator_of_mem (show x ∈ B \ N from ⟨hB, hx⟩), indicator_of_mem hB]
  · rw [indicator_of_notMem (fun h => hB h.1), indicator_of_notMem hB]

/-! ### One mode as `ItoData` -/

/-- **A localised mode is `ItoData`.** -/
theorem itoData_mode
    (hcomp : ∀ (t : ℝ≥0) (f : Ω → ℝ), Measurable f → AEStronglyMeasurable[𝓕 t] f P →
      StronglyMeasurable[𝓕 t] f)
    {T L D K : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K)
    {Y V dens : ℝ → Ω → ℝ} (hYm : ∀ u, Measurable (Y u)) (hYc : ∀ x, Continuous fun u => Y u x)
    (hY0 : AEStronglyMeasurable[𝓕 0] (Y 0) P)
    (hYb : ∀ u ∈ Icc 0 T, ∀ᵐ x ∂P, |Y u x - Y 0 x| ≤ L)
    {G : Set Ω} (hG : ∀ᵐ x ∂P, x ∈ G)
    (hV : ∀ x ∈ G, ∀ s ∈ Icc 0 T, V 0 x - V s x = ∫ u in (0 : ℝ)..s, dens u x)
    (hV0 : ∀ x ∈ G, 0 ≤ V 0 x)
    (hd : ∀ x ∈ G, ∀ u ∈ Icc 0 T, 0 ≤ dens u x ∧ dens u x ≤ D)
    (hdc : ∀ x ∈ G, ContinuousOn (fun u => dens u x) (Icc 0 T))
    {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 0] g) (hge : g =ᵐ[P] V 0)
    {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted 𝓕 W) (hWe : ∀ t, W t =ᵐ[P] V (min (t : ℝ) T))
    (hM1 : Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
      (Y (min (t : ℝ) T))) 𝓕 P)
    (hM2 : Martingale (fun t : ℝ≥0 => ({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K).indicator
      (fun x => Y (min (t : ℝ) T) x ^ 2 + W t x)) 𝓕 P) :
    ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ (∀ x ∉ N, x ∈ G) ∧
      ItoData P 𝓕
        (fun t x (_ : Unit) => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
          (Y (min (t : ℝ) T)) x)
        (fun _ t => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator (Y (min (t : ℝ) T)))
        (fun _ _ _ => 0)
        (fun _ _ u => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
          (fun x => (Icc 0 T).indicator (fun u => dens u x) u))
        (K + L + D) := by
  -- the exceptional set
  set good : Ω → Prop := fun x => x ∈ G ∧ g x = V 0 x ∧
    (∀ q : ℚ, W (q : ℝ).toNNReal x = V (min (((q : ℝ).toNNReal : ℝ≥0) : ℝ) T) x) ∧
    ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → |Y q x - Y 0 x| ≤ L with hgood
  have hae : ∀ᵐ x ∂P, good x := by
    filter_upwards [hG, hge, ae_all_iff.2 fun q : ℚ => hWe (q : ℝ).toNNReal,
      ae_all_iff.2 fun q : ℚ => (show ∀ᵐ x ∂P, (q : ℝ) ∈ Icc 0 T → |Y q x - Y 0 x| ≤ L by
        by_cases hq : (q : ℝ) ∈ Icc 0 T
        · filter_upwards [hYb _ hq] with x hx _ using hx
        · exact Eventually.of_forall fun x h => absurd h hq)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hEN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hgN : ∀ x ∉ N, good x := fun x hx => by
    by_contra h; exact hx (hEN h)
  set B := {x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K with hB
  set S := B \ N with hS
  have hY0s : StronglyMeasurable[𝓕 0] (Y 0) := hcomp 0 _ (hYm 0) hY0
  have hB0 : MeasurableSet[𝓕 0] B :=
    ((continuous_abs.measurable.comp hY0s.measurable) measurableSet_Iic).inter
      (hg.measurable measurableSet_Iic)
  have hBm : MeasurableSet B := (𝓕.le 0) _ hB0
  have hSm : MeasurableSet S := hBm.diff hNm
  have hgm : Measurable g := hg.measurable.mono (𝓕.le 0) le_rfl
  -- facts on `S`
  have hSG : ∀ x ∈ S, x ∈ G := fun x hx => (hgN x hx.2).1
  have hpath : ∀ x ∈ S, ∀ u ∈ Icc 0 T, |Y u x - Y 0 x| ≤ L := by
    intro x hx u hu
    have ht : Tendsto (fun n => |Y (flq n u) x - Y 0 x|) atTop (𝓝 |Y u x - Y 0 x|) :=
      (((hYc x).tendsto u).comp (tendsto_flq hu.1)).sub_const _ |>.abs
    exact le_of_tendsto' ht fun n => (hgN x hx.2).2.2.2 _
      ⟨flq_nonneg n u, (flq_le hu.1 n).trans hu.2⟩
  have hmin : ∀ t : ℝ≥0, min (t : ℝ) T ∈ Icc 0 T := fun t => ⟨le_min t.2 hT, min_le_right _ _⟩
  have hYS : ∀ x ∈ S, ∀ t : ℝ≥0, |Y (min (t : ℝ) T) x| ≤ K + L := fun x hx t => by
    have h1 := hpath x hx _ (hmin t)
    have h2 : |Y 0 x| ≤ K := hx.1.1
    calc |Y (min (t : ℝ) T) x| = |(Y (min (t : ℝ) T) x - Y 0 x) + Y 0 x| := by ring_nf
      _ ≤ |Y (min (t : ℝ) T) x - Y 0 x| + |Y 0 x| := abs_add_le _ _
      _ ≤ K + L := by linarith
  -- the cut density
  set a0 : ℝ → Ω → ℝ := fun u x => (Icc 0 T).indicator (fun u => dens u x) u with ha0
  have ha0b : ∀ x ∈ G, ∀ u, 0 ≤ a0 u x ∧ a0 u x ≤ D := fun x hx u => by
    by_cases hu : u ∈ Icc 0 T
    · simp only [ha0, indicator_of_mem hu]; exact hd x hx u hu
    · simp only [ha0, indicator_of_notMem hu]; exact ⟨le_rfl, hD⟩
  have ha0m : ∀ x ∈ G, Measurable fun u => a0 u x := fun x hx => by
    have := (hdc x hx).measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
      measurableSet_Icc
    convert this using 1
    funext u
    by_cases hu : u ∈ Icc 0 T <;> simp [ha0, hu]
  have ha0i : ∀ x ∈ G, ∀ p q, IntervalIntegrable (fun u => a0 u x) volume p q := fun x hx =>
    intervalIntegrable_of_bdd (ha0m x hx) (K := D) fun u => by
      rw [abs_of_nonneg (ha0b x hx u).1]; exact (ha0b x hx u).2
  have hVint : ∀ x ∈ G, ∀ s, 0 ≤ s →
      ∫ u in (0 : ℝ)..s, a0 u x = V 0 x - V (min s T) x := fun x hx s hs => by
    rw [hV x hx _ ⟨le_min hs hT, min_le_right _ _⟩]
    exact integral_indicator_Icc hT hs (ha0i x hx)
  -- the processes
  set M : ℝ≥0 → Ω → ℝ := fun t => S.indicator (Y (min (t : ℝ) T)) with hM
  have hMm : ∀ t, Measurable (M t) := fun t => (hYm _).indicator hSm
  have hMe : ∀ t, M t =ᵐ[P] B.indicator (Y (min (t : ℝ) T)) := fun t =>
    indicator_diff_ae hN0 _
  have hMa : ∀ t, StronglyMeasurable[𝓕 t] (M t) := fun t =>
    hcomp t _ (hMm t) ((hM1.1 t).aestronglyMeasurable.congr (hMe t).symm)
  have hMart : Martingale M 𝓕 P := martingale_congr_ae hM1 hMa hMe
  set a : Unit → Unit → ℝ → Ω → ℝ := fun _ _ u => S.indicator (fun x => a0 u x) with ha
  -- the bracket process, pointwise
  have hQ : ∀ (t : ℝ≥0) (x : Ω), M t x * M t x - Semimart.Ab a () () t x =
      S.indicator (fun x => Y (min (t : ℝ) T) x ^ 2 - (V 0 x - V (min (t : ℝ) T) x)) x := by
    intro t x
    by_cases hx : x ∈ S
    · have hAb : Semimart.Ab a () () t x = ∫ u in (0 : ℝ)..t, a0 u x :=
        intervalIntegral.integral_congr fun u _ => by simp only [ha, indicator_of_mem hx]
      rw [hAb, hVint x (hSG x hx) t t.2]
      simp only [hM, indicator_of_mem hx]
      ring
    · have hAb : Semimart.Ab a () () t x = 0 := by
        unfold Semimart.Ab
        simp only [ha, indicator_of_notMem hx, intervalIntegral.integral_zero]
      simp only [hM, indicator_of_notMem hx, hAb]
      ring
  have hQm : ∀ t : ℝ≥0, Measurable fun x => M t x * M t x - Semimart.Ab a () () t x := by
    intro t
    simp_rw [hQ]
    refine measurable_of_tendsto_metrizable (f := fun n => S.indicator (fun x =>
      Y (min (t : ℝ) T) x ^ 2 - g x + W ((flq n t : ℝ)).toNNReal x)) (fun n => ?_) ?_
    · exact ((((hYm _).pow_const 2).sub hgm).add
        ((hW _).measurable.mono (𝓕.le _) le_rfl)).indicator hSm
    · refine tendsto_pi_nhds.2 fun x => ?_
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx]
        have hgx := hgN x hx.2
        have hc : Continuous fun s => ∫ u in (0 : ℝ)..s, a0 u x :=
          intervalIntegral.continuous_primitive (ha0i x (hSG x hx)) 0
        have hlim := (hc.tendsto (t : ℝ)).comp (tendsto_flq t.2)
        have e : ∀ n, Y (min (t : ℝ) T) x ^ 2 - g x + W ((flq n t : ℝ)).toNNReal x =
            Y (min (t : ℝ) T) x ^ 2 - ((fun s => ∫ u in (0 : ℝ)..s, a0 u x) ∘
              fun n => ((flq n t : ℚ) : ℝ)) n := fun n => by
          simp only [Function.comp, hVint x (hSG x hx) _ (flq_nonneg n t), hgx.2.1,
            hgx.2.2.1, Real.coe_toNNReal _ (flq_nonneg n t)]
          ring
        simp_rw [e]
        rw [← hVint x (hSG x hx) t t.2]
        exact tendsto_const_nhds.sub hlim
      · simp only [indicator_of_notMem hx]
        exact tendsto_const_nhds
  have hgi : Integrable (B.indicator g) P := by
    refine Integrable.of_bound ((hg.indicator hB0).mono (𝓕.le 0)).aestronglyMeasurable K ?_
    filter_upwards [hG, hge] with x hx hgx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hV0 x hx, hgx], hxB.2⟩
    · rw [indicator_of_notMem hxB, norm_zero]; exact hK
  have hconst : Martingale (fun _ : ℝ≥0 => B.indicator g) 𝓕 P :=
    martingale_const_fun 𝓕 P (hg.indicator hB0) hgi
  have hQe : ∀ t : ℝ≥0, (fun x => M t x * M t x - Semimart.Ab a () () t x) =ᵐ[P]
      (fun t : ℝ≥0 => B.indicator (fun x => Y (min (t : ℝ) T) x ^ 2 + W t x) -
        B.indicator g) t := by
    intro t
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, hWe t, hge] with x hxN hw hgx
    simp only [hQ, Pi.sub_apply]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem (show x ∈ S from ⟨hxB, hxN⟩), indicator_of_mem hxB,
        indicator_of_mem hxB, hw, hgx]
      ring
    · rw [indicator_of_notMem (fun h => hxB h.1), indicator_of_notMem hxB,
        indicator_of_notMem hxB, sub_zero]
  have hBr : Martingale (fun t x => M t x * M t x - Semimart.Ab a () () t x) 𝓕 P :=
    martingale_congr_ae (hM2.sub hconst)
      (fun t => hcomp t _ (hQm t) (((hM2.sub hconst).1 t).aestronglyMeasurable.congr
        (hQe t).symm)) hQe
  refine ⟨N, hNm, hN0, fun x hx => (hgN x hx).1, ?_⟩
  exact {
    K_nonneg := by linarith
    mart := fun _ => hMart
    bdd := fun _ t x => by
      show |M t x| ≤ K + L + D
      by_cases hx : x ∈ S
      · simp only [hM, indicator_of_mem hx]; linarith [hYS x hx t]
      · simp only [hM, indicator_of_notMem hx, abs_zero]; linarith
    cont := fun _ x => by
      show Continuous fun t => M t x
      by_cases hx : x ∈ S
      · simp only [hM, indicator_of_mem hx]
        exact (hYc x).comp (continuous_subtype_val.min continuous_const)
      · simp only [hM, indicator_of_notMem hx]; exact continuous_const
    bracket := fun _ _ => hBr
    a_bdd := fun _ _ u x => by
      show |S.indicator (fun x => a0 u x) x| ≤ K + L + D
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, abs_of_nonneg (ha0b x (hSG x hx) u).1]
        linarith [(ha0b x (hSG x hx) u).2]
      · rw [indicator_of_notMem hx, abs_zero]; linarith
    a_nonneg := fun _ u x => by
      show 0 ≤ S.indicator (fun x => a0 u x) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]; exact (ha0b x (hSG x hx) u).1
      · rw [indicator_of_notMem hx]
    a_meas := fun _ _ x => by
      show Measurable fun u => S.indicator (fun x => a0 u x) x
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx]; exact ha0m x (hSG x hx)
      · simp only [indicator_of_notMem hx]; exact measurable_const
    b_bdd := fun _ _ _ => by rw [abs_zero]; linarith
    b_meas := fun _ _ => measurable_const
    eq := fun t x => by
      funext i
      show _ = _ + ∫ u in (0 : ℝ)..(t : ℝ), (0 : ℝ)
      rw [intervalIntegral.integral_zero, add_zero]
      rfl
    adapted := fun t =>
      (continuous_pi fun _ => continuous_id).comp_stronglyMeasurable (hMa t) }

/-! ### The cosine and sine modes -/

open IGBlueprint InteractingSLE QuantumZipper.CA.Koebe Metric

/-- The mode density `(eᵘ · trg(W_u) · C)²` of a ray. -/
def modeDens (trg : ℝ → ℝ) (C : ℝ) (e : PlaneRay) (u : ℝ) : ℝ :=
  (Real.exp u * trg ((e.inward 0).W u.toNNReal) * C) ^ 2

theorem modeDens_bounds {trg : ℝ → ℝ} (htrg : ∀ y, |trg y| ≤ 1) (C : ℝ) (e : PlaneRay)
    {T u : ℝ} (hu : u ≤ T) :
    0 ≤ modeDens trg C e u ∧ modeDens trg C e u ≤ (Real.exp T * |C|) ^ 2 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold modeDens
  rw [← sq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc Real.exp u * |trg _| ≤ Real.exp u * 1 :=
        mul_le_mul_of_nonneg_left (htrg _) (Real.exp_pos _).le
    _ ≤ Real.exp T := by rw [mul_one]; exact Real.exp_le_exp.2 hu

theorem continuousOn_modeDens {trg : ℝ → ℝ} (htc : Continuous trg) (C : ℝ) {e : PlaneRay}
    (he : e.admissible) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun u => modeDens trg C e u) (Icc 0 T) := by
  obtain ⟨-, -, hW⟩ := flow_of_geometricTo (he.2 T).1 (s := 0) (t := T.toNNReal)
    (by rw [Real.coe_toNNReal _ hT, zero_add])
  rw [Real.coe_toNNReal _ hT] at hW
  exact ((Real.continuous_exp.continuousOn.mul (htc.comp_continuousOn hW)).mul
    continuousOn_const).pow 2

/-- **The cosine-mode variance is the integral of its density.** -/
theorem planeVar_sub_eq_re {e : PlaneRay} (he : e.admissible) {s T' δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T') (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.re) :
    planeVar e 0 f - planeVar e s f =
      ∫ u in (0 : ℝ)..s, modeDens Real.cos (∫ z, b z * ‖z‖ ^ 2) e u := by
  set τ : ℝ≥0 := s.toNNReal with hτ
  have hτt : (0 : ℝ) + (τ : ℝ) = s := by rw [hτ, Real.coe_toNNReal _ hs0, zero_add]
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T').1 (s := 0) (t := τ)
    (by rw [hτt]; exact hsT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (0 + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact hsT)
  have h := greenCov_mode_sub_re hs hgen hW (isClosed_trace_of_admissible he 0)
    (isClosed_trace_of_admissible he (0 + τ)) hδ0 hB hbc hsupp hrad f hf
  unfold planeVar modeDens
  rw [← hτt, h]
  simp only [zero_add]

/-- **The sine-mode variance is the integral of its density.** -/
theorem planeVar_sub_eq_im {e : PlaneRay} (he : e.admissible) {s T' δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T') (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.im) :
    planeVar e 0 f - planeVar e s f =
      ∫ u in (0 : ℝ)..s, modeDens Real.sin (∫ z, b z * ‖z‖ ^ 2) e u := by
  set τ : ℝ≥0 := s.toNNReal with hτ
  have hτt : (0 : ℝ) + (τ : ℝ) = s := by rw [hτ, Real.coe_toNNReal _ hs0, zero_add]
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T').1 (s := 0) (t := τ)
    (by rw [hτt]; exact hsT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (0 + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact hsT)
  have h := greenCov_mode_sub_im hs hgen hW (isClosed_trace_of_admissible he 0)
    (isClosed_trace_of_admissible he (0 + τ)) hδ0 hB hbc hsupp hrad f hf
  unfold planeVar modeDens
  rw [← hτt, h]
  simp only [zero_add]

section Plane

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

/-- The record filtration is complete for measurable functions. -/
theorem stronglyMeasurable_recFiltNN (t : ℝ≥0) {f : PlanePair p → ℝ} (hf : Measurable f)
    (hfa : AEStronglyMeasurable[recFiltNN J p.ρ t] f J) :
    StronglyMeasurable[recFiltNN J p.ρ t] f :=
  (measurable_readSigma_of_ae J _ hf hfa).stronglyMeasurable

include hJ in
/-- **A plane mode as `ItoData`** (general form): the mode `m` of a mass-zero test with
conditionally Gaussian characters, a continuous adapted version `Y`, increments bounded by `L`,
and a variance that drops along `modeDens trg C`. -/
theorem itoData_plane [IsProbabilityMeasure J] {φ : PlaneTest} (hφ : mass φ = 0) {T L C : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) {trg : ℝ → ℝ} (htrg : ∀ y, |trg y| ≤ 1) (htc : Continuous trg)
    {m Y : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * modeVar p φ u x))
    (hYm : ∀ u, Measurable (Y u)) (hYe : ∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] m u)
    (hYa : ∀ u, 0 ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J)
    (hYc : ∀ x, Continuous fun u => Y u x)
    (hbd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ᵐ x ∂J, |m t x - m s x| ≤ L)
    (hdrop : ∀ᵐ x ∂J, ∀ s, 0 ≤ s → s ≤ T → |modeVar p φ s x| ≤ modeVar p φ 0 x)
    (hV : ∀ x : PlanePair p, x.1.admissible → ∀ s ∈ Icc 0 T,
      modeVar p φ 0 x - modeVar p φ s x = ∫ u in (0 : ℝ)..s, modeDens trg C x.1 u) :
    ∃ g : PlanePair p → ℝ, StronglyMeasurable[recFilt J p.ρ 0] g ∧ g =ᵐ[J] modeVar p φ 0 ∧
      ∀ K : ℝ, 0 ≤ K → ∃ N : Set (PlanePair p), MeasurableSet N ∧ J N = 0 ∧
        (∀ x ∉ N, x.1.admissible) ∧
        ItoData J (recFiltNN J p.ρ)
          (fun t x (_ : Unit) => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
            (Y (min (t : ℝ) T)) x)
          (fun _ t => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator (Y (min (t : ℝ) T)))
          (fun _ _ _ => 0)
          (fun _ _ u => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
            (fun x => (Icc 0 T).indicator (fun u => modeDens trg C x.1 u) u))
          (K + L + (Real.exp T * |C|) ^ 2) := by
  obtain ⟨g, W, hgs, hge, hWa, hWe, hmart⟩ := exists_mode_mart hJ hφ hT hchar hYm hYe hYa hbd hdrop
  refine ⟨g, hgs, hge, fun K hK => ?_⟩
  have hG : ∀ᵐ x ∂J, x ∈ {x : PlanePair p | x.1.admissible ∧ 0 ≤ modeVar p φ 0 x} := by
    filter_upwards [hJ.2.2.1, hdrop] with x he hd
    exact ⟨he, (abs_nonneg _).trans (hd 0 le_rfl hT)⟩
  have hYb : ∀ u ∈ Icc 0 T, ∀ᵐ x ∂J, |Y u x - Y 0 x| ≤ L := fun u hu => by
    filter_upwards [hYe u hu.1 hu.2, hYe 0 le_rfl hT, hbd 0 u le_rfl hu.1 hu.2] with x h1 h2 h3
    rwa [h1, h2]
  obtain ⟨N, hNm, hN0, hNG, hI⟩ := itoData_mode (𝓕 := recFiltNN J p.ρ)
    (fun t f hf hfa => stronglyMeasurable_recFiltNN t hf hfa) hT hL (by positivity) hK hYm hYc
    (hYa 0 le_rfl hT) hYb hG (fun x hx s hs => hV x hx.1 s hs) (fun x hx => hx.2)
    (fun x _ u hu => modeDens_bounds htrg C x.1 hu.2)
    (fun x hx => continuousOn_modeDens htc C hx.1 hT) hgs hge hWa hWe (hmart K).1 (hmart K).2
  exact ⟨N, hNm, hN0, fun x hx => (hNG x hx).1, hI⟩

variable {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The cosine mode as `ItoData`** (IG.tex 9190-9215): a continuous version `Y` of the cosine
mode on `[0, T]`, an `𝓡_0` version `g` of its variance, and for each `K ≥ 0` a null set `N`
off which `1_{|Y_0| ≤ K, g ≤ K} Y_{t∧T}` is `ItoData` with bracket density
`(eᵘ cos W_u ∫ a|z|²)²` on `[0, T]`. -/
theorem itoData_modeRe [IsProbabilityMeasure J] (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.re) (hT : 0 ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] modeRe p a u) ∧ (∀ x, Continuous fun u => Y u x) ∧
      ∃ g : PlanePair p → ℝ, StronglyMeasurable[recFilt J p.ρ 0] g ∧
        g =ᵐ[J] modeVar p (planeTest bP) 0 ∧
        ∀ K : ℝ, 0 ≤ K → ∃ N : Set (PlanePair p), MeasurableSet N ∧ J N = 0 ∧
          (∀ x ∉ N, x.1.admissible) ∧
          ItoData J (recFiltNN J p.ρ)
            (fun t x (_ : Unit) => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
              (Y (min (t : ℝ) T)) x)
            (fun _ t => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator (Y (min (t : ℝ) T)))
            (fun _ _ _ => 0)
            (fun _ _ u => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
              (fun x => (Icc 0 T).indicator
                (fun u => modeDens Real.cos (∫ z, a z * ‖z‖ ^ 2) x.1 u) u))
            (K + firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| +
              (Real.exp T * |∫ z, a z * ‖z‖ ^ 2|) ^ 2) := by
  obtain ⟨Y, hYm, hYe, hYa, hYc⟩ := exists_continuous_modeRe hJ hδ0 hδ hac hsupp hrad bP hb hT
  refine ⟨Y, hYm, hYe, hYc, itoData_plane hJ (mass_planeTest_re hrad bP hb) hT
    (by have := firstIncr_nonneg p T; positivity) Real.abs_cos_le_one Real.continuous_cos
    (fun ξ u hu => ?_) hYm hYe hYa hYc (fun s t _ h2 h3 => ?_)
    (modeVar_drop_re hJ hδ0 hδ hac hsupp hrad bP hb) (fun x he s hs => ?_)⟩
  · filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeRe_sub_le he a h2 h3
  · exact planeVar_sub_eq_re he hs.1 hs.2 hδ0 hδ hac hsupp hrad bP hb

include hJ hδ0 hδ hac hsupp hrad in
/-- **The sine mode as `ItoData`**, with bracket density `(eᵘ sin W_u ∫ a|z|²)²` on `[0, T]`. -/
theorem itoData_modeIm [IsProbabilityMeasure J] (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.im) (hT : 0 ≤ T) :
    ∃ Y : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] modeIm p a u) ∧ (∀ x, Continuous fun u => Y u x) ∧
      ∃ g : PlanePair p → ℝ, StronglyMeasurable[recFilt J p.ρ 0] g ∧
        g =ᵐ[J] modeVar p (planeTest bP) 0 ∧
        ∀ K : ℝ, 0 ≤ K → ∃ N : Set (PlanePair p), MeasurableSet N ∧ J N = 0 ∧
          (∀ x ∉ N, x.1.admissible) ∧
          ItoData J (recFiltNN J p.ρ)
            (fun t x (_ : Unit) => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
              (Y (min (t : ℝ) T)) x)
            (fun _ t => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator (Y (min (t : ℝ) T)))
            (fun _ _ _ => 0)
            (fun _ _ u => (({x | |Y 0 x| ≤ K} ∩ g ⁻¹' Iic K) \ N).indicator
              (fun x => (Icc 0 T).indicator
                (fun u => modeDens Real.sin (∫ z, a z * ‖z‖ ^ 2) x.1 u) u))
            (K + firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| +
              (Real.exp T * |∫ z, a z * ‖z‖ ^ 2|) ^ 2) := by
  obtain ⟨Y, hYm, hYe, hYa, hYc⟩ := exists_continuous_modeIm hJ hδ0 hδ hac hsupp hrad bP hb hT
  refine ⟨Y, hYm, hYe, hYc, itoData_plane hJ (mass_planeTest_im hrad bP hb) hT
    (by have := firstIncr_nonneg p T; positivity) Real.abs_sin_le_one Real.continuous_sin
    (fun ξ u hu => ?_) hYm hYe hYa hYc (fun s t _ h2 h3 => ?_)
    (modeVar_drop_im hJ hδ0 hδ hac hsupp hrad bP hb) (fun x he s hs => ?_)⟩
  · filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
      greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [hJ.2.2.1] with x he using abs_modeIm_sub_le he a h2 h3
  · exact planeVar_sub_eq_im he hs.1 hs.2 hδ0 hδ hac hsupp hrad bP hb

end Plane

end IGBlueprint.Lib.N21_3
