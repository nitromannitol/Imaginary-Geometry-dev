import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QuantumZipper.Proofs.Thm11.AddendumLeftLimit2Max

/-!
# Continuation past the lifetime

Bounded continuous martingales `N n`, each stopped at a stopping time `S n`, with
`(N n)^2 - κ (t ∧ S n)` a martingale and `N m = N n` before `S n` for `m ≥ n`, are the stopped
versions of one adapted process with continuous paths on all of `ℝ≥0`
(`exists_continuous_limit_of_stopped`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace IGBlueprint.PrintedIV

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}

/-- Two bounded continuous martingales that agree up to the stopping time `S`, the first one
stopped at `S`, have orthogonal difference and first term. -/
lemma integral_mul_sub_eq_zero [IsProbabilityMeasure P] {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓖 (fun ω => (S ω : WithTop ℝ≥0))) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X 𝓖 P) (hY : Martingale Y 𝓖 P)
    (hXc : ∀ ω, Continuous fun t => X t ω) (hYc : ∀ ω, Continuous fun t => Y t ω)
    {CX CY : ℝ} (hXb : ∀ t ω, |X t ω| ≤ CX) (hYb : ∀ t ω, |Y t ω| ≤ CY)
    (hstop : ∀ t ω, X t ω = X (min t (S ω)) ω)
    (hcons : ∀ᵐ ω ∂P, ∀ t ≤ S ω, Y t ω = X t ω) (K : ℝ≥0) :
    ∫ ω, X K ω * (Y K ω - X K ω) ∂P = 0 := by
  classical
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω - X t ω with hZdef
  have hZ : Martingale Z 𝓖 P := hY.sub hX
  have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω => (hYc ω).sub (hXc ω)
  have hZm : ∀ t, StronglyMeasurable (Z t) := fun t => (hZ.1 t).mono (𝓖.le t)
  have hXm : ∀ t, StronglyMeasurable (X t) := fun t => (hX.1 t).mono (𝓖.le t)
  have hZu : StronglyMeasurable (Function.uncurry Z) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hZc hZm
  have hZb : ∀ t ω, |Z t ω| ≤ CY + CX := fun t ω =>
    (abs_sub _ _).trans (add_le_add (hYb t ω) (hXb t ω))
  set σ : Ω → ℝ≥0 := fun ω => min (S ω) K with hσdef
  have hSlt : ∀ a : ℝ≥0, MeasurableSet[𝓖 a] {ω | S ω < a} := fun a => by
    have h := hS.measurableSet_lt a
    simpa only [WithTop.coe_lt_coe] using h
  have hσlt : ∀ a : ℝ≥0, MeasurableSet[𝓖 (min a K)] {ω | σ ω < a} := by
    intro a
    rcases le_or_gt a K with h | h
    · have he : {ω | σ ω < a} = {ω | S ω < a} := by
        ext ω
        simp only [mem_setOf_eq, hσdef, min_lt_iff, not_lt.2 h, or_false]
      rw [he, min_eq_left h]
      exact hSlt a
    · have he : {ω | σ ω < a} = univ := by
        ext ω
        simp only [mem_setOf_eq, mem_univ, iff_true]
        exact lt_of_le_of_lt (min_le_right _ _) h
      rw [he]
      exact MeasurableSet.univ
  have hXY : ∀ (t : ℝ≥0) ω, σ ω ≤ t → t ≤ K → X t ω = X (σ ω) ω := by
    intro t ω h1 h2
    have hmin : min t (S ω) = σ ω := by
      rcases le_total (S ω) K with h | h
      · have hs : σ ω = S ω := min_eq_left h
        rw [hs] at h1 ⊢
        exact min_eq_right h1
      · have hs : σ ω = K := min_eq_right h
        rw [hs] at h1 ⊢
        have ht : t = K := le_antisymm h2 h1
        rw [ht]
        exact min_eq_left h
    rw [hstop t ω, hmin]
  set k : ℕ → Ω → ℕ := fun j ω => ⌊(σ ω : ℝ) * 2 ^ j⌋₊ + 1 with hkdef
  set q : ℕ → ℕ → ℝ≥0 := fun j i => min (Real.toNNReal ((i : ℝ) / 2 ^ j)) K with hqdef
  have hk_iff : ∀ (j i : ℕ) ω, k j ω = i + 1 ↔
      σ ω < Real.toNNReal (((i + 1 : ℕ) : ℝ) / 2 ^ j) ∧
        ¬ σ ω < Real.toNNReal ((i : ℝ) / 2 ^ j) := by
    intro j i ω
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have h0 : 0 ≤ (σ ω : ℝ) * 2 ^ j := by positivity
    rw [Real.lt_toNNReal_iff_coe_lt, Real.lt_toNNReal_iff_coe_lt, not_lt, lt_div_iff₀ h2,
      div_le_iff₀ h2]
    simp only [hkdef, add_left_inj]
    rw [Nat.floor_eq_iff h0]
    push_cast
    exact and_comm
  have hAm : ∀ j i, MeasurableSet[𝓖 (q j i)] (k j ⁻¹' {i}) := by
    intro j i
    cases i with
    | zero =>
      have he : k j ⁻¹' {0} = ∅ := by
        ext ω
        simp [hkdef]
      rw [he]
      exact @MeasurableSet.empty _ (𝓖 _)
    | succ i =>
      have he : k j ⁻¹' {i + 1}
          = {ω | σ ω < Real.toNNReal (((i + 1 : ℕ) : ℝ) / 2 ^ j)}
            ∩ {ω | σ ω < Real.toNNReal ((i : ℝ) / 2 ^ j)}ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
        exact hk_iff j i ω
      rw [he]
      refine (hσlt _).inter (𝓖.mono (min_le_min ?_ le_rfl) _ (hσlt _)).compl
      refine Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast Nat.le_succ i
  have hkm : ∀ j, Measurable (k j) := fun j =>
    measurable_to_countable' fun i => 𝓖.le _ _ (hAm j i)
  have hσq : ∀ j ω, σ ω ≤ q j (k j ω) := by
    intro j ω
    refine le_min ?_ (min_le_right _ _)
    refine (Real.le_toNNReal_iff_coe_le (by positivity)).2 ?_
    rw [le_div_iff₀ (by positivity)]
    simp only [hkdef]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  set τ : ℕ → Ω → ℝ≥0 := fun j ω => q j (k j ω) with hτdef
  have hτm : ∀ j, Measurable (τ j) := fun j =>
    (measurable_from_nat (f := q j)).comp (hkm j)
  have hZτm : ∀ j, StronglyMeasurable fun ω => Z (τ j ω) ω := fun j =>
    hZu.comp_measurable ((hτm j).prodMk measurable_id)
  have hbdd : ∀ {f : Ω → ℝ}, StronglyMeasurable f → ∀ c : ℝ, (∀ ω, |f ω| ≤ c) →
      Integrable f P := fun hf c hc =>
    Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hc ω)
  have hCX : ∀ ω : Ω, 0 ≤ CX := fun ω => (abs_nonneg _).trans (hXb 0 ω)
  have hmulb : ∀ (t : ℝ≥0) (u : ℝ≥0) ω, |X t ω * Z u ω| ≤ CX * (CY + CX) := fun t u ω => by
    rw [abs_mul]
    exact mul_le_mul (hXb t ω) (hZb u ω) (abs_nonneg _) (hCX ω)
  have heq : ∀ j, ∫ ω, X K ω * Z K ω ∂P = ∫ ω, X K ω * Z (τ j ω) ω ∂P := by
    intro j
    set A : ℕ → Set Ω := fun i => k j ⁻¹' {i} with hAdef
    have hA : ∀ i, MeasurableSet (A i) := fun i => 𝓖.le _ _ (hAm j i)
    have hd : Pairwise (Function.onFun Disjoint A) := fun a b hab =>
      Set.disjoint_left.2 fun ω ha hb => hab (ha.symm.trans hb)
    have hU : ⋃ i, A i = univ := by
      ext ω
      simp [hAdef]
    have h1 : Integrable (fun ω => X K ω * Z K ω) P :=
      hbdd ((hXm K).mul (hZm K)) _ (hmulb K K)
    have h2 : Integrable (fun ω => X K ω * Z (τ j ω) ω) P :=
      hbdd ((hXm K).mul (hZτm j)) (CX * (CY + CX)) (fun ω => hmulb K (τ j ω) ω)
    have key : ∀ i, ∫ ω in A i, X K ω * Z K ω ∂P = ∫ ω in A i, X K ω * Z (τ j ω) ω ∂P := by
      intro i
      set g : Ω → ℝ := (A i).indicator (X (q j i)) with hgdef
      have hgm : StronglyMeasurable[𝓖 (q j i)] g := (hX.1 (q j i)).indicator (hAm j i)
      have hXq : ∀ ω ∈ A i, X (q j i) ω = X K ω := by
        intro ω hω
        have hqK : q j i ≤ K := min_le_right _ _
        have hσqi : σ ω ≤ q j i := by
          have h := hσq j ω
          rwa [show k j ω = i from hω] at h
        rw [hXY _ ω hσqi hqK, hXY K ω (min_le_right _ _) le_rfl]
      have hgZ : ∀ u : ℝ≥0, Integrable (g * Z u) P := by
        intro u
        refine hbdd ((hgm.mono (𝓖.le _)).mul (hZm u)) (CX * (CY + CX)) fun ω => ?_
        simp only [Pi.mul_apply, hgdef]
        by_cases hω : ω ∈ A i
        · rw [indicator_of_mem hω]
          exact hmulb _ _ ω
        · rw [indicator_of_notMem hω, zero_mul, abs_zero]
          exact mul_nonneg (hCX ω) ((abs_nonneg _).trans (hZb 0 ω))
      have hZi : Integrable (Z K) P := hZ.integrable K
      have hce : P[g * Z K | 𝓖 (q j i)] =ᵐ[P] g * Z (q j i) := by
        have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hgm (hgZ K) hZi
        refine h.trans ?_
        filter_upwards [hZ.condExp_ae_eq (show q j i ≤ K from min_le_right _ _)] with ω hω
        rw [Pi.mul_apply, Pi.mul_apply, hω]
      have hint : ∫ ω, (g * Z K) ω ∂P = ∫ ω, (g * Z (q j i)) ω ∂P := by
        rw [← integral_condExp (μ := P) (f := g * Z K) (𝓖.le (q j i))]
        exact integral_congr_ae hce
      have hL : ∫ ω in A i, X K ω * Z K ω ∂P = ∫ ω, (g * Z K) ω ∂P := by
        rw [← integral_indicator (hA i)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ A i
        · simp only [hgdef, Pi.mul_apply, indicator_of_mem hω, hXq ω hω]
        · simp only [hgdef, Pi.mul_apply, indicator_of_notMem hω, zero_mul]
      have hR : ∫ ω in A i, X K ω * Z (τ j ω) ω ∂P = ∫ ω, (g * Z (q j i)) ω ∂P := by
        rw [← integral_indicator (hA i)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ A i
        · have hτi : τ j ω = q j i := by
            rw [hτdef]
            dsimp only
            rw [show k j ω = i from hω]
          simp only [hgdef, Pi.mul_apply, indicator_of_mem hω, hXq ω hω, hτi]
        · simp only [hgdef, Pi.mul_apply, indicator_of_notMem hω, zero_mul]
      rw [hL, hR]
      exact hint
    have s1 := integral_iUnion hA hd h1.integrableOn
    have s2 := integral_iUnion hA hd h2.integrableOn
    rw [hU, setIntegral_univ] at s1 s2
    rw [s1, s2]
    exact tsum_congr key
  have hlim : Tendsto (fun j => ∫ ω, X K ω * Z (τ j ω) ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => CX * (CY + CX))
      (fun j => ((hXm K).mul (hZτm j)).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hmulb K (τ j ω) ω) ?_
    filter_upwards [hcons] with ω hω
    have hZσ : Z (σ ω) ω = 0 := by
      simp only [hZdef, hω (σ ω) (min_le_left _ _), sub_self]
    have hup : ∀ j, (τ j ω : ℝ) ≤ (σ ω : ℝ) + (1 / 2) ^ j := by
      intro j
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have h3 : (τ j ω : ℝ) ≤ (k j ω : ℝ) / 2 ^ j := by
        have h4 : τ j ω ≤ Real.toNNReal ((k j ω : ℝ) / 2 ^ j) := min_le_left _ _
        have h5 := NNReal.coe_le_coe.2 h4
        rwa [Real.coe_toNNReal _ (by positivity)] at h5
      refine h3.trans ?_
      rw [div_le_iff₀ h2, add_mul, one_div_pow, one_div_mul_cancel h2.ne']
      simp only [hkdef]
      push_cast
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    have hτσ : Tendsto (fun j => τ j ω) atTop (𝓝 (σ ω)) := by
      refine NNReal.tendsto_coe.1 ?_
      have hu : Tendsto (fun j : ℕ => (σ ω : ℝ) + (1 / 2) ^ j) atTop (𝓝 ((σ ω : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [add_zero] at hu
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun j => NNReal.coe_le_coe.2 (hσq j ω)) hup
    have h := (((hZc ω).tendsto (σ ω)).comp hτσ).const_mul (X K ω)
    rw [hZσ, mul_zero] at h
    exact h
  rw [integral_zero] at hlim
  have hconst : Tendsto (fun _ : ℕ => ∫ ω, X K ω * Z K ω ∂P) atTop (𝓝 0) :=
    hlim.congr fun j => (heq j).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- **Continuation past the lifetime.** -/
theorem exists_continuous_limit_of_stopped [IsProbabilityMeasure P]
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓖 0] s) {κ : ℝ} (hκ : 0 ≤ κ)
    {S : ℕ → Ω → ℝ≥0} (hS : ∀ n, IsStoppingTime 𝓖 (fun ω => (S n ω : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone fun n => S n ω) {N : ℕ → ℝ≥0 → Ω → ℝ}
    (hNc : ∀ n ω, Continuous fun t => N n t ω) {C : ℕ → ℝ} (hC : ∀ n t ω, |N n t ω| ≤ C n)
    (hN : ∀ n, Martingale (N n) 𝓖 P) (h0 : ∀ n ω, N n 0 ω = 0)
    (hstop : ∀ n t ω, N n t ω = N n (min t (S n ω)) ω)
    (hQ : ∀ n, Martingale (fun t ω => N n t ω ^ 2 - κ * ((min t (S n ω) : ℝ≥0) : ℝ)) 𝓖 P)
    (hcons : ∀ᵐ ω ∂P, ∀ n m, n ≤ m → ∀ t ≤ S n ω, N m t ω = N n t ω) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => M t ω) ∧ StronglyAdapted 𝓖 M ∧
      ∀ᵐ ω ∂P, ∀ n t, t ≤ S n ω → M t ω = N n t ω := by
  classical
  have hNm : ∀ n t, StronglyMeasurable (N n t) := fun n t => ((hN n).1 t).mono (𝓖.le t)
  have hSmeas : ∀ n, Measurable (S n) := fun n =>
    measurable_of_Iic fun x => 𝓖.le x _ (by
      have h : MeasurableSet[𝓖 x] {ω | (S n ω : WithTop ℝ≥0) ≤ (x : WithTop ℝ≥0)} := (hS n) x
      have e : S n ⁻¹' Iic x = {ω | (S n ω : WithTop ℝ≥0) ≤ (x : WithTop ℝ≥0)} := by
        ext ω
        show S n ω ≤ x ↔ (S n ω : WithTop ℝ≥0) ≤ (x : WithTop ℝ≥0)
        exact WithTop.coe_le_coe.symm
      rw [e]
      exact h)
  have hbdd : ∀ {f : Ω → ℝ}, StronglyMeasurable f → ∀ c : ℝ, (∀ ω, |f ω| ≤ c) →
      Integrable f P := fun hf c hc =>
    Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hc ω)
  have hsqb : ∀ n m t ω, |N n t ω * N m t ω| ≤ C n * C m := fun n m t ω => by
    rw [abs_mul]
    exact mul_le_mul (hC n t ω) (hC m t ω) (abs_nonneg _) ((abs_nonneg _).trans (hC n t ω))
  have hmin : ∀ n (K : ℝ≥0), Integrable (fun ω => ((min K (S n ω) : ℝ≥0) : ℝ)) P := by
    intro n K
    refine hbdd (measurable_coe_nnreal_real.comp
      (measurable_const.min (hSmeas n))).stronglyMeasurable (K : ℝ) fun ω => ?_
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.2 (min_le_left _ _)
  set a : ℝ≥0 → ℕ → ℝ := fun K n => ∫ ω, ((min K (S n ω) : ℝ≥0) : ℝ) ∂P with hadef
  have hsec : ∀ n K, ∫ ω, N n K ω * N n K ω ∂P = κ * a K n := by
    intro n K
    have h := (hQ n).setIntegral_eq (show (0 : ℝ≥0) ≤ K from bot_le) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    have h00 : ∀ ω, N n 0 ω ^ 2 - κ * ((min 0 (S n ω) : ℝ≥0) : ℝ) = 0 := fun ω => by
      rw [h0, min_eq_left (show (0 : ℝ≥0) ≤ S n ω from bot_le)]
      simp
    rw [integral_congr_ae (Eventually.of_forall h00), integral_zero] at h
    have hi1 : Integrable (fun ω => N n K ω * N n K ω) P :=
      hbdd ((hNm n K).mul (hNm n K)) _ (hsqb n n K)
    have he : (fun ω => N n K ω ^ 2 - κ * ((min K (S n ω) : ℝ≥0) : ℝ))
        = fun ω => N n K ω * N n K ω - κ * ((min K (S n ω) : ℝ≥0) : ℝ) := by
      funext ω
      rw [sq]
    rw [he, integral_sub hi1 ((hmin n K).const_mul κ), integral_const_mul] at h
    rw [hadef]
    dsimp only
    linarith
  have hD2 : ∀ n m, n ≤ m → ∀ K,
      ∫ ω, (N m K ω - N n K ω) * (N m K ω - N n K ω) ∂P = κ * a K m - κ * a K n := by
    intro n m hnm K
    have horth := integral_mul_sub_eq_zero (P := P) (hS n) (hN n) (hN m) (hNc n) (hNc m)
      (hC n) (hC m) (hstop n) (hcons.mono fun ω h => h n m hnm) K
    have hi1 : Integrable (fun ω => N m K ω * N m K ω) P :=
      hbdd ((hNm m K).mul (hNm m K)) _ (hsqb m m K)
    have hi2 : Integrable (fun ω => N n K ω * N n K ω) P :=
      hbdd ((hNm n K).mul (hNm n K)) _ (hsqb n n K)
    have hi3 : Integrable (fun ω => N n K ω * (N m K ω - N n K ω)) P := by
      have he : (fun ω => N n K ω * (N m K ω - N n K ω))
          = fun ω => N n K ω * N m K ω - N n K ω * N n K ω := by
        funext ω
        ring
      rw [he]
      exact (hbdd ((hNm n K).mul (hNm m K)) _ (hsqb n m K)).sub hi2
    have he : (fun ω => (N m K ω - N n K ω) * (N m K ω - N n K ω))
        = fun ω => (N m K ω * N m K ω - N n K ω * N n K ω)
          - 2 * (N n K ω * (N m K ω - N n K ω)) := by
      funext ω
      ring
    have hi4 : Integrable (fun ω => N m K ω * N m K ω - N n K ω * N n K ω) P := hi1.sub hi2
    rw [he, integral_sub hi4 (hi3.const_mul 2), integral_sub hi1 hi2, integral_const_mul,
      horth, hsec, hsec]
    ring
  have hamono : ∀ K, Monotone (a K) := fun K n m hnm =>
    integral_mono (hmin n K) (hmin m K) fun ω =>
      NNReal.coe_le_coe.2 (min_le_min le_rfl (hmono ω hnm))
  have habdd : ∀ K, BddAbove (range (a K)) := by
    intro K
    refine ⟨(K : ℝ), ?_⟩
    rintro x ⟨n, rfl⟩
    have h := integral_mono (hmin n K) (integrable_const (μ := P) (K : ℝ)) fun ω =>
      NNReal.coe_le_coe.2 (min_le_left K (S n ω))
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  set G₁ : Set Ω := {ω | ∀ n m, n ≤ m → ∀ t ≤ S n ω, N m t ω = N n t ω} with hG₁
  have hG₁ae : ∀ᵐ ω ∂P, ω ∈ G₁ := hcons
  -- the events that the sequence still moves by more than `ε` after the index `n`
  have hCauchy : ∀ (K : ℝ≥0) (ε : ℝ), 0 < ε →
      ∀ᵐ ω ∂P, ∃ n, ∀ m, ∀ t ≤ K, |N (n + m) t ω - N n t ω| ≤ ε := by
    intro K ε hε
    set B : ℕ → ℕ → Set Ω := fun n m =>
      {ω | ω ∈ G₁ ∧ ∃ t ≤ K, ε < |N (n + m) t ω - N n t ω|} with hBdef
    have hBmono : ∀ n, Monotone (B n) := by
      intro n
      refine monotone_nat_of_le_succ fun m ω hω => ?_
      obtain ⟨hG, t, htK, ht⟩ := hω
      set t' := min t (S (n + m) ω) with ht'
      have h1 : N (n + m) t ω = N (n + m) t' ω := hstop (n + m) t ω
      have h2 : N n t ω = N n t' ω := by
        rw [hstop n t ω, hstop n t' ω]
        have he : min t' (S n ω) = min t (S n ω) := by
          rw [ht', min_assoc, min_eq_right (hmono ω (Nat.le_add_right n m))]
        rw [he]
      have h3 : N (n + (m + 1)) t' ω = N (n + m) t' ω :=
        hG (n + m) (n + (m + 1)) (by omega) t' (min_le_right _ _)
      refine ⟨hG, t', (min_le_left _ _).trans htK, ?_⟩
      rw [h3, ← h1, ← h2]
      exact ht
    have hsmall : ∀ δ : ℝ, 0 < δ → ∃ n, P (⋃ m, B n m) ≤ ENNReal.ofReal (δ / ε) := by
      intro δ hδ
      have hL : Tendsto (a K) atTop (𝓝 (⨆ n, a K n)) := tendsto_atTop_ciSup (hamono K) (habdd K)
      have h1 : Tendsto (fun n => κ * ((⨆ n, a K n) - a K n)) atTop (𝓝 0) := by
        have h := ((tendsto_const_nhds (x := ⨆ n, a K n)).sub hL).const_mul κ
        rwa [sub_self, mul_zero] at h
      obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (pow_pos hδ 2))).exists
      refine ⟨n, ?_⟩
      rw [(hBmono n).measure_iUnion]
      refine iSup_le fun m => ?_
      set D : ℝ≥0 → Ω → ℝ := fun t ω => N (n + m) t ω - N n t ω with hDdef
      have hDM : Martingale D 𝓖 P := (hN (n + m)).sub (hN n)
      have hDc : ∀ ω, Continuous fun t => D t ω := fun ω => (hNc _ ω).sub (hNc _ ω)
      have hsub : B n m ⊆ {ω | ∃ t ≤ K, ε < |D t ω|} := fun ω hω => hω.2
      refine (measure_mono hsub).trans
        ((QuantumZipper.Thm11Add.measure_exists_abs_gt_le_one hDM hDc K hε).trans
          (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hε.le)))
      have hDm : StronglyMeasurable (D K) := (hNm _ K).sub (hNm _ K)
      have hDb : ∀ ω, |D K ω| ≤ C (n + m) + C n := fun ω =>
        (abs_sub _ _).trans (add_le_add (hC _ K ω) (hC _ K ω))
      have hDi : Integrable (D K) P := hDM.integrable K
      have hD2i : Integrable (fun ω => D K ω * D K ω) P := by
        refine hbdd (hDm.mul hDm) ((C (n + m) + C n) * (C (n + m) + C n)) fun ω => ?_
        rw [abs_mul]
        exact mul_le_mul (hDb ω) (hDb ω) (abs_nonneg _) ((abs_nonneg _).trans (hDb ω))
      have hD2le : ∫ ω, D K ω * D K ω ∂P ≤ δ ^ 2 := by
        rw [hD2 n (n + m) (Nat.le_add_right _ _) K, ← mul_sub]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ) hn.le
        exact sub_le_sub_right (le_ciSup (habdd K) (n + m)) _
      have hpt : ∀ ω, |D K ω| ≤ (D K ω * D K ω) / (2 * δ) + δ / 2 := by
        intro ω
        have he : (D K ω * D K ω) / (2 * δ) + δ / 2 = (|D K ω| ^ 2 + δ ^ 2) / (2 * δ) := by
          rw [sq_abs]
          field_simp
        rw [he, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|D K ω| - δ)]
      have h2 := integral_mono hDi.abs ((hD2i.div_const (2 * δ)).add (integrable_const (δ / 2)))
        hpt
      simp only [Pi.add_apply] at h2
      rw [integral_add (hD2i.div_const (2 * δ)) (integrable_const (δ / 2)), integral_div,
        integral_const, probReal_univ, one_smul] at h2
      refine h2.trans ?_
      have h3 : (∫ ω, D K ω * D K ω ∂P) / (2 * δ) ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hzero : P (⋂ n, ⋃ m, B n m) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) zero_le
      rw [zero_add]
      obtain ⟨n, hn⟩ := hsmall ((r : ℝ) * ε) (mul_pos (NNReal.coe_pos.2 hr) hε)
      refine (measure_mono (iInter_subset _ n)).trans (hn.trans ?_)
      rw [mul_div_assoc, div_self hε.ne', mul_one, ENNReal.ofReal_coe_nnreal]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero, hG₁ae] with ω hω hG
    rw [mem_iInter, not_forall] at hω
    obtain ⟨n, hn⟩ := hω
    refine ⟨n, fun m t ht => ?_⟩
    by_contra h
    exact hn (mem_iUnion.2 ⟨m, hG, t, ht, not_le.1 h⟩)
  set G₂ : Set Ω := {ω | ω ∈ G₁ ∧ ∀ (K j : ℕ), ∃ n, ∀ m, ∀ t ≤ (K : ℝ≥0),
    |N (n + m) t ω - N n t ω| ≤ 1 / ((j : ℝ) + 1)} with hG₂
  have hG₂ae : ∀ᵐ ω ∂P, ω ∈ G₂ := by
    have h : ∀ᵐ ω ∂P, ∀ (K j : ℕ), ∃ n, ∀ m, ∀ t ≤ (K : ℝ≥0),
        |N (n + m) t ω - N n t ω| ≤ 1 / ((j : ℝ) + 1) :=
      ae_all_iff.2 fun K => ae_all_iff.2 fun j => hCauchy (K : ℝ≥0) _ (by positivity)
    filter_upwards [h, hG₁ae] with ω h1 h2
    exact ⟨h2, h1⟩
  set G : Set Ω := (toMeasurable P G₂ᶜ)ᶜ with hGdef
  have hGsub : G ⊆ G₂ := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable P G₂ᶜ h)
  have hGc : P (toMeasurable P G₂ᶜ) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hG₂ae
  have hGm : MeasurableSet[𝓖 0] G := (hnull _ (measurableSet_toMeasurable _ _) hGc).compl
  set M : ℝ≥0 → Ω → ℝ := fun t =>
    G.indicator fun ω => limUnder atTop fun n => N n t ω with hMdef
  have hceil : ∀ t : ℝ≥0, t ≤ (⌈t⌉₊ : ℝ≥0) := fun t => Nat.le_ceil t
  have hlim : ∀ ω ∈ G, ∀ t, Tendsto (fun n => N n t ω) atTop (𝓝 (M t ω)) := by
    intro ω hω t
    have hc : CauchySeq fun n => N n t ω := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := (hGsub hω).2 ⌈t⌉₊ j
      refine ⟨n, fun m hm => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hn i t (hceil t)) hj
    have h := hc.tendsto_limUnder
    rw [hMdef]
    dsimp only
    rw [indicator_of_mem hω]
    exact h
  have hcont : ∀ ω, Continuous fun t => M t ω := by
    intro ω
    by_cases hω : ω ∈ G
    swap
    · have he : (fun t => M t ω) = fun _ => 0 := by
        funext t
        exact indicator_of_notMem hω _
      rw [he]
      exact continuous_const
    refine continuous_iff_continuousAt.2 fun t => ?_
    set K : ℕ := ⌈t⌉₊ + 1 with hK
    have htK : t < (K : ℝ≥0) := by
      refine lt_of_le_of_lt (hceil t) ?_
      rw [hK]
      exact_mod_cast Nat.lt_succ_self _
    have hunif : TendstoUniformlyOn (fun n t => N n t ω) (fun t => M t ω) atTop
        (Iic (K : ℝ≥0)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      obtain ⟨n, hn⟩ := (hGsub hω).2 K j
      filter_upwards [eventually_ge_atTop n] with m hm s hs
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h1 : |N (n + i) s ω - N n s ω| ≤ 1 / ((j : ℝ) + 1) := hn i s hs
      have h2 : |M s ω - N n s ω| ≤ 1 / ((j : ℝ) + 1) := by
        have ht2 : Tendsto (fun i => |N (n + i) s ω - N n s ω|) atTop
            (𝓝 |M s ω - N n s ω|) := by
          have h := (hlim ω hω s).comp (tendsto_add_atTop_nat n)
          have h' : Tendsto (fun i => N (n + i) s ω) atTop (𝓝 (M s ω)) :=
            h.congr fun i => by simp only [Function.comp_apply, add_comm]
          exact (h'.sub_const _).abs
        exact le_of_tendsto ht2 (Eventually.of_forall fun i => hn i s hs)
      rw [Real.dist_eq]
      have h3 := abs_sub_le (M s ω) (N n s ω) (N (n + i) s ω)
      rw [abs_sub_comm (N n s ω)] at h3
      linarith
    have hco : ContinuousOn (fun t => M t ω) (Iic (K : ℝ≥0)) :=
      hunif.continuousOn (Frequently.of_forall fun n => (hNc n ω).continuousOn)
    exact hco.continuousAt (Iic_mem_nhds htK)
  have hadapted : StronglyAdapted 𝓖 M := by
    intro t
    have hG0 : MeasurableSet[𝓖 t] G := 𝓖.mono bot_le _ hGm
    refine Measurable.stronglyMeasurable ?_
    refine @measurable_of_tendsto_metrizable Ω ℝ (𝓖 t) _ _ _ _
      (fun n => G.indicator (N n t)) _
      (fun n => (((hN n).1 t).indicator hG0).measurable) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      exact hlim ω hω t
    · have hM0 : M t ω = 0 := indicator_of_notMem hω _
      simp only [indicator_of_notMem hω, hM0]
      exact tendsto_const_nhds
  refine ⟨M, hcont, hadapted, ?_⟩
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    refine measure_eq_zero_iff_ae_notMem.1 hGc |>.mono fun ω h => ?_
    exact h
  filter_upwards [hGae] with ω hω n t ht
  refine tendsto_nhds_unique (hlim ω hω t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ((hGsub hω).1 n m hm t ht).symm

end IGBlueprint.PrintedIV

end
