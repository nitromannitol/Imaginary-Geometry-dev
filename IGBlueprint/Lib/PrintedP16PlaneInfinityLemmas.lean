import IGBlueprint.Lib.PrintedP16PlaneInfinityDef
import IGBlueprint.Lib.N21_2FinLocal
import IGBlueprint.Lib.N21_2FinTime
import IGBlueprint.Lib.N21_2FinTests
import IGBlueprint.Lib.N25_2FieldBasics
import BrownianMotion.StochasticIntegral.DoobLp

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.PlaneInf
open IGBlueprint IGBlueprint.Lib LQGMetric

/-! # The conditional mean at the time infinity: the analysis

Along times going to infinity the exponential of a tested mean converges because it is a
normalised martingale; continuity in time then gives the convergence of the tested mean, and the
uniform Lipschitz bound gives the convergence of the mean itself. -/

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by
  simp only [cis, Complex.norm_exp_ofReal_mul_I]

/-- A continuous function on a ray whose exponential converges, converges. -/
theorem tendsto_of_tendsto_cis {f : ℝ → ℝ} {u : ℝ} (hu : u ≠ 0) (hf : ContinuousOn f (Ici 0))
    {ℓ : ℂ} (h : Tendsto (fun t => cis (u * f t)) atTop (𝓝 ℓ)) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (1 / 4) (by norm_num)
  set T := max N 0 with hT
  set g : ℝ → ℝ := fun t => u * (f t - f T) with hg
  have hcis (t : ℝ) : cis (g t) = cis (u * f t) * cis (-(u * f T)) := by
    rw [← cis_add]
    congr 1
    simp only [hg]
    ring
  have hnear (t : ℝ) (ht : T ≤ t) : ‖cis (g t) - 1‖ ≤ 1 / 2 := by
    have h1 := hN t ((le_max_left _ _).trans ht)
    have h2 := hN T (le_max_left _ _)
    rw [dist_eq_norm] at h1 h2
    have e : cis (g t) - 1 = (cis (u * f t) - cis (u * f T)) * cis (-(u * f T)) := by
      have e1 : cis (u * f T) * cis (-(u * f T)) = 1 := by
        rw [← cis_add, add_neg_cancel]
        simp [cis]
      rw [hcis, sub_mul, e1]
    rw [e, norm_mul, norm_cis, mul_one]
    calc ‖cis (u * f t) - cis (u * f T)‖
        = ‖(cis (u * f t) - ℓ) - (cis (u * f T) - ℓ)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖cis (u * f t) - ℓ‖ + ‖cis (u * f T) - ℓ‖ := norm_sub_le _ _
      _ ≤ 1 / 2 := by linarith
  have hre (z : ℂ) (hz : ‖z - 1‖ ≤ 1 / 2) : 1 / 2 ≤ z.re := by
    have h1 := (Complex.abs_re_le_norm (z - 1)).trans hz
    rw [Complex.sub_re, Complex.one_re, abs_le] at h1
    linarith [h1.1]
  have hcos (t : ℝ) (ht : T ≤ t) : Real.cos (g t) ≠ 0 := by
    have h1 := hre _ (hnear t ht)
    have e : (cis (g t)).re = Real.cos (g t) := by
      simp only [cis, Complex.exp_ofReal_mul_I_re]
    rw [e] at h1
    intro h0
    rw [h0] at h1
    norm_num at h1
  have hgc : ContinuousOn g (Ici 0) := (hf.sub continuousOn_const).const_smul u
  have hgT : g T = 0 := by simp only [hg, sub_self, mul_zero]
  have hsmall (t : ℝ) (ht : T ≤ t) : g t ∈ Ioc (-π) π := by
    have hc : ContinuousOn g (Icc T t) :=
      hgc.mono fun x hx => (le_max_right N 0).trans hx.1
    have h1 : g t < π / 2 := by
      by_contra h1
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht hc
        (show π / 2 ∈ Icc (g T) (g t) from ⟨by rw [hgT]; positivity, not_lt.1 h1⟩)
      exact hcos s hs.1 (by rw [hs', Real.cos_pi_div_two])
    have h2 : -(π / 2) < g t := by
      by_contra h2
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' ht hc
        (show -(π / 2) ∈ Icc (g t) (g T) from
          ⟨not_lt.1 h2, by rw [hgT]; linarith [Real.pi_pos]⟩)
      exact hcos s hs.1 (by rw [hs', Real.cos_neg, Real.cos_pi_div_two])
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set m : ℂ := ℓ * cis (-(u * f T)) with hm
  have hlim : Tendsto (fun t => cis (g t)) atTop (𝓝 m) := by
    refine (h.mul_const (cis (-(u * f T)))).congr fun t => ?_
    rw [hcis]
  have hmre : 1 / 2 ≤ m.re :=
    hre m (le_of_tendsto (hlim.sub_const 1).norm ((eventually_ge_atTop T).mono hnear))
  have hslit : m ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by norm_num) hmre))
  have harg : Tendsto g atTop (𝓝 (Complex.arg m)) := by
    refine ((Complex.continuousAt_arg hslit).tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    change Complex.arg (cis (g t)) = g t
    unfold cis
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I (hsmall t ht)]
  refine ⟨Complex.arg m / u + f T, ?_⟩
  refine ((harg.div_const u).add_const (f T)).congr fun t => ?_
  simp only [hg]
  field_simp
  ring

/-- A limit along the rational times of a continuous function is a limit along all times. -/
theorem tendsto_atTop_of_rat {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) {ℓ : ℂ}
    (h : Tendsto (fun q : ℚ≥0 => g (q : ℝ)) atTop (𝓝 ℓ)) : Tendsto g atTop (𝓝 ℓ) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  refine ⟨(Q : ℝ) + 1, fun t ht => ?_⟩
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := NNRat.cast_nonneg Q
  have ht0 : (0 : ℝ) < t := by linarith
  have hr (k : ℕ) : ∃ q : ℚ≥0, t - 1 / ((k : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < t := by
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (max_lt (show t - 1 / ((k : ℝ) + 1) < t by linarith) ht0)
    have hr0 : (0 : ℚ) ≤ r := by
      have : (0 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) h1
      exact_mod_cast this.le
    have e : ((r.toNNRat : ℚ≥0) : ℝ) = (r : ℝ) := by
      rw [← Rat.cast_nnratCast, Rat.coe_toNNRat r hr0]
    exact ⟨r.toNNRat, by rw [e]; exact (le_max_left _ _).trans_lt h1, by rw [e]; exact h2⟩
  choose q hq1 hq2 using hr
  have hqt : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun k : ℕ => t - 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun k => (hq1 k).le) (fun k => (hq2 k).le)
  have hat : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds ht0)
  have hle : dist (g t) ℓ ≤ ε / 2 := by
    refine le_of_tendsto ((hat.tendsto.comp hqt).dist tendsto_const_nhds)
      (Eventually.of_forall fun k => (hQ (q k) ?_).le)
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (Q : ℝ) ≤ (q k : ℝ) := by linarith [hq1 k]
    exact_mod_cast h2
  linarith

local instance : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})

/-- **Convergence of conditional expectations along the rational times.** -/
theorem ae_tendsto_condExp_rat {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℚ≥0 mΩ) {Y : Ω → ℂ} (hY : Integrable Y P)
    (hb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℚ≥0 => (P[Y | 𝓕 q]) ω) atTop
      (𝓝 ((P[Y | ⨆ n : ℕ, 𝓕 (n : ℚ≥0)]) ω)) := by
  set G : ℕ → MeasurableSpace Ω := fun n => 𝓕 (n : ℚ≥0) with hG
  have hmono : Monotone G := fun a b hab => 𝓕.mono (by exact_mod_cast hab)
  have hle : ∀ n, G n ≤ mΩ := fun n => 𝓕.le _
  set Z : ℕ → Ω → ℂ := fun n => P[Y | G n] with hZ
  set Zi : Ω → ℂ := P[Y | ⨆ n, G n] with hZi
  have hlevy : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Zi ω)) :=
    IGBlueprint.Lib.N29_7Fin.tendsto_condExp_complex hmono hle hY
  have hZb (n : ℕ) : ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hb
  have hZib : ∀ᵐ ω ∂P, ‖Zi ω‖ ≤ 1 := ae_bdd_norm_condExp_of_ae_bdd_norm hb
  have hZint (n : ℕ) : Integrable (Z n) P := integrable_condExp
  have hZiint : Integrable Zi P := integrable_condExp
  set δ : ℕ → ℝ := fun n => ∫ ω, ‖Z n ω - Zi ω‖ ∂P with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => ‖Z n ω - Zi ω‖) (f := fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))
      (fun n => ((hZint n).sub hZiint).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => by
        filter_upwards [hZb n, hZib] with ω h1 h2
        rw [Real.norm_eq_abs, abs_norm]
        exact (norm_sub_le _ _).trans (by linarith))
      (by
        filter_upwards [hlevy] with ω h
        simpa using (h.sub_const (Zi ω)).norm)
    simpa only [integral_zero] using h
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ q : ℚ≥0, (m : ℚ≥0) ≤ q →
      ‖(P[Y | 𝓕 q]) ω - Z m ω‖ ≤ ε := by
    set B : ℕ → ℕ → Set Ω := fun m n =>
      {ω | ∃ q : ℚ≥0, (m : ℚ≥0) ≤ q ∧ q ≤ (n : ℚ≥0) ∧ ε < ‖(P[Y | 𝓕 q]) ω - Z m ω‖} with hB
    have hmonoB (m : ℕ) : Monotone (B m) := by
      rintro a b hab ω ⟨q, h1, h2, h3⟩
      exact ⟨q, h1, h2.trans (by exact_mod_cast hab), h3⟩
    have hbound (m n : ℕ) (hmn : m ≤ n) : P (B m n) ≤ ENNReal.ofReal ((δ n + δ m) / ε) := by
      set X : ℚ≥0 → Ω → ℂ := fun q => P[Z n - Z m | 𝓕 q] with hX
      have hmar : Martingale X 𝓕 P := martingale_condExp _ _ _
      have hXv : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, (m : ℚ≥0) ≤ q → q ≤ (n : ℚ≥0) →
          X q ω = (P[Y | 𝓕 q]) ω - Z m ω := by
        refine ae_all_iff.2 fun q => ?_
        by_cases h1 : (m : ℚ≥0) ≤ q
        swap
        · exact ae_of_all _ fun _ h => absurd h h1
        by_cases h2 : q ≤ (n : ℚ≥0)
        swap
        · exact ae_of_all _ fun _ _ h => absurd h h2
        have e1 : P[Z n | 𝓕 q] =ᵐ[P] P[Y | 𝓕 q] :=
          condExp_condExp_of_le (𝓕.mono h2) (𝓕.le _)
        have e2 : P[Z m | 𝓕 q] = Z m :=
          condExp_of_stronglyMeasurable (𝓕.le q)
            (stronglyMeasurable_condExp.mono (𝓕.mono h1)) (hZint m)
        filter_upwards [condExp_sub (hZint n) (hZint m) (𝓕 q), e1] with ω h3 h4 _ _
        simp only [hX]
        rw [h3, Pi.sub_apply, h4, e2]
      have hXb : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, ‖X q ω‖ ≤ 2 := by
        refine ae_all_iff.2 fun q => ae_bdd_norm_condExp_of_ae_bdd_norm ?_
        filter_upwards [hZb n, hZb m] with ω h1 h2
        exact (norm_sub_le _ _).trans (by linarith)
      set ε' : ℝ≥0 := ⟨ε, hε.le⟩ with hε'
      have hmax := maximal_ineq_norm_countable hmar ε' (n : ℚ≥0)
      set S : Set Ω := {ω | (ε' : ℝ) ≤ ⨆ i : Set.Iic (n : ℚ≥0), ‖X i ω‖} with hS
      have hsub : B m n ≤ᵐ[P] S := by
        filter_upwards [hXv, hXb] with ω h1 h2
        rintro ⟨q, h3, h4, h5⟩
        have hbdd : BddAbove (range fun i : Set.Iic (n : ℚ≥0) => ‖X i ω‖) :=
          ⟨2, by rintro _ ⟨i, rfl⟩; exact h2 _⟩
        refine le_trans ?_ (le_ciSup hbdd ⟨q, h4⟩)
        change ε ≤ ‖X q ω‖
        rw [h1 q h3 h4]
        exact h5.le
      have hXn : ∫ ω, ‖X (n : ℚ≥0) ω‖ ∂P ≤ δ n + δ m := by
        have hnn : (m : ℚ≥0) ≤ (n : ℚ≥0) := by exact_mod_cast hmn
        have e : (fun ω => ‖X (n : ℚ≥0) ω‖) =ᵐ[P] fun ω => ‖Z n ω - Z m ω‖ := by
          filter_upwards [hXv] with ω h
          rw [h _ hnn le_rfl]
        rw [integral_congr_ae e]
        have i1 := ((hZint n).sub hZiint).norm
        have i2 := ((hZint m).sub hZiint).norm
        refine (integral_mono ((hZint n).sub (hZint m)).norm (i1.add i2) fun ω => ?_).trans_eq
          (integral_add i1 i2)
        change ‖Z n ω - Z m ω‖ ≤ ‖Z n ω - Zi ω‖ + ‖Z m ω - Zi ω‖
        rw [norm_sub_rev (Z m ω)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hS' : P.real S ≤ (δ n + δ m) / ε := by
        have h1 : ∫ ω in S, ‖X (n : ℚ≥0) ω‖ ∂P ≤ ∫ ω, ‖X (n : ℚ≥0) ω‖ ∂P :=
          setIntegral_le_integral ((hmar.integrable _).norm)
            (Eventually.of_forall fun _ => norm_nonneg _)
        have h2 : ε * P.real S ≤ δ n + δ m := (hmax.trans h1).trans hXn
        rw [le_div_iff₀ hε, mul_comm]
        exact h2
      refine (measure_mono_ae hsub).trans ?_
      rw [← ofReal_measureReal (measure_ne_top P S)]
      exact ENNReal.ofReal_le_ofReal hS'
    have hU (m : ℕ) : P (⋃ n, B m n) ≤ ENNReal.ofReal (δ m / ε) := by
      rw [(hmonoB m).measure_iUnion]
      refine iSup_le fun n => ?_
      have ht : Tendsto (fun k => ENNReal.ofReal ((δ k + δ m) / ε)) atTop
          (𝓝 (ENNReal.ofReal (δ m / ε))) := by
        have h1 := (hδ0.add_const (δ m)).div_const ε
        rw [zero_add] at h1
        exact ENNReal.tendsto_ofReal h1
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop (max n m)] with k hk
      exact (measure_mono (hmonoB m ((le_max_left _ _).trans hk))).trans
        (hbound m k ((le_max_right _ _).trans hk))
    have h0 : P (⋂ m, ⋃ n, B m n) = 0 := by
      have ht : Tendsto (fun m => ENNReal.ofReal (δ m / ε)) atTop (𝓝 0) := by
        have h1 := hδ0.div_const ε
        rw [zero_div] at h1
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun m =>
        (measure_mono (iInter_subset _ m)).trans (hU m))) zero_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    rw [mem_iInter, not_forall] at hω
    obtain ⟨m, hm⟩ := hω
    refine ⟨m, fun q hq => not_lt.1 fun h => hm (mem_iUnion.2 ?_)⟩
    obtain ⟨n, hn⟩ := exists_nat_ge q
    exact ⟨n, q, hq, hn, h⟩
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ m : ℕ, ∀ q : ℚ≥0, (m : ℚ≥0) ≤ q →
      ‖(P[Y | 𝓕 q]) ω - Z m ω‖ ≤ 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => key _ (by positivity)
  filter_upwards [hall, hlevy] with ω h1 h2
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hη)
  obtain ⟨m, hm⟩ := h1 k
  refine ⟨(m : ℚ≥0), fun q hq => ?_⟩
  have h3 : ‖Zi ω - Z m ω‖ ≤ 1 / ((k : ℝ) + 1) := by
    refine le_of_tendsto (h2.sub_const (Z m ω)).norm ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm (n : ℚ≥0) (by exact_mod_cast hn)
  have h4 := hm q hq
  rw [dist_eq_norm]
  have h5 := norm_sub_le_norm_sub_add_norm_sub ((P[Y | 𝓕 q]) ω) (Z m ω) (Zi ω)
  rw [norm_sub_rev (Z m ω)] at h5
  linarith

end IGBlueprint.PrintedIV.PlaneInf
