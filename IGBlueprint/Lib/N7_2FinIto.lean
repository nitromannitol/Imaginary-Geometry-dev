import IGBlueprint.Lib.N7_2FinPot
import IGBlueprint.Lib.ExtZhanDyn

/-!
# Node 7.2: the stopped Itô formula for the density

For continuous adapted processes `W, V i` which, almost surely up to a bounded stopping time `τ`, are
an integrated evolution with weights `ρ` whose state stays in a compact set of states where the
changed marks are separated (`Sample`),

the stopped Itô formula in expectation form holds in the coordinates of the density (`ito_gen`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE (IsFilteredBrownianReal)
open InteractingSLE.Ito (itoGen)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

variable {ι : Type} [Fintype ι]

/-- The state at a time. -/
def st (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ × (ι → ℝ) := (W t, fun i => V i t)

/-- The accumulated rates of the changed marks. -/
def acc (ρ ρ' : ι → ℝ) (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ) (t : ℝ≥0) (i : ι) : ℝ :=
  ∫ s in (0 : ℝ)..t, (vel ρ ρ' (st W V s.toNNReal)).2 i

omit [Fintype ι] in
theorem acc_symm (ρ ρ' : ι → ℝ) (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ) (t : ℝ≥0) :
    acc ρ' ρ W V t = acc ρ ρ' W V t := by
  funext i
  simp only [acc, vel]
  refine intervalIntegral.integral_congr fun s _ => ?_
  by_cases h : ρ i = ρ' i
  · simp [h]
  · simp [h, Ne.symm h]

/-- An integrated evolution up to `τ` with weights `ρ`, with states in `K`. -/
structure Sample (k : ℝ) (ρ x : ι → ℝ) (K : Set (ℝ × (ι → ℝ))) (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ)
    (b : ℝ≥0 → ℝ) (τ : ℝ≥0) : Prop where
  mem : ∀ t ≤ τ, st W V t ∈ K
  flow : ∀ t ≤ τ, ∀ i, V i t = x i + ∫ s in (0 : ℝ)..t, 2 / (V i s.toNNReal - W s.toNNReal)
  drv : ∀ t ≤ τ, W t = √k * b t - 1 / 2 * ∑ i, ρ i * (V i t - x i)
  int : ∀ i, IntervalIntegrable (fun s : ℝ => 2 / (V i s.toNNReal - W s.toNNReal)) volume 0 τ
  off : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) τ → W s.toNNReal ≠ V i s.toNNReal
  side : ∀ i, (∀ t ≤ τ, W t ≤ V i t) ∨ ∀ t ≤ τ, V i t ≤ W t

/-- The constant of the Itô coordinates. -/
def cst (ρ x : ι → ℝ) : ℝ := 1 / 2 * ∑ i, ρ i * x i

theorem Sample.wOf_eq {k : ℝ} {ρ x : ι → ℝ} {K : Set (ℝ × (ι → ℝ))} {W : ℝ≥0 → ℝ}
    {V : ι → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0} (h : Sample k ρ x K W V b τ) {t : ℝ≥0} (ht : t ≤ τ) :
    wOf k ρ (cst ρ x) (fun i => V i t) (b t) = W t := by
  rw [h.drv t ht, wOf, cst]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The integral of the absolute speed of a mark on one side of the driver. -/
theorem Sample.speed_le {k : ℝ} {ρ x : ι → ℝ} {K : Set (ℝ × (ι → ℝ))} {W : ℝ≥0 → ℝ}
    {V : ι → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0} (h : Sample k ρ x K W V b τ) (i : ι) :
    ∫ s in (0 : ℝ)..τ, |2 / (V i s.toNNReal - W s.toNNReal)| ≤ |V i τ - x i| := by
  have hle : ∀ s ∈ uIcc (0 : ℝ) τ, s.toNNReal ≤ τ := fun s hs => by
    rw [uIcc_of_le τ.coe_nonneg] at hs
    exact Real.toNNReal_le_iff_le_coe.2 hs.2
  have e : V i τ - x i = ∫ s in (0 : ℝ)..τ, 2 / (V i s.toNNReal - W s.toNNReal) := by
    rw [h.flow τ le_rfl i]; ring
  rcases h.side i with hs | hs
  · rw [intervalIntegral.integral_congr (g := fun s : ℝ => 2 / (V i s.toNNReal - W s.toNNReal))
      fun s hs' => abs_of_nonneg (div_nonneg two_pos.le (sub_nonneg.2 (hs _ (hle s hs')))), ← e]
    exact le_abs_self _
  · rw [intervalIntegral.integral_congr (g := fun s : ℝ => -(2 / (V i s.toNNReal - W s.toNNReal)))
      fun s hs' => abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos two_pos.le
        (sub_nonpos.2 (hs _ (hle s hs')))), intervalIntegral.integral_neg, ← e]
    exact neg_le_abs _

/-- A positive lower bound for the squared gaps of the changed marks on a compact set. -/
theorem exists_gap {ρ ρ' : ι → ℝ} {K : Set (ℝ × (ι → ℝ))} (hK : IsCompact K) (hKU : K ⊆ Reg ρ ρ') :
    ∃ δ > 0, ∀ s ∈ K, ∀ i, ρ i ≠ ρ' i → δ ≤ (s.2 i - s.1) ^ 2 := by
  have h1 : ∀ i, ∃ δ > 0, ∀ s ∈ K, ρ i ≠ ρ' i → δ ≤ (s.2 i - s.1) ^ 2 := fun i => by
    by_cases hi : ρ i = ρ' i
    · exact ⟨1, one_pos, fun s _ h => absurd hi h⟩
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun s hs => absurd hs (notMem_empty s)⟩
    have hc : Continuous fun s : ℝ × (ι → ℝ) => (s.2 i - s.1) ^ 2 := by fun_prop
    obtain ⟨s₀, hs₀, hm⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨_, by have := (hKU hs₀ i hi).1; exact pow_pos_of_ne (sub_ne_zero.2 this.symm),
      fun s hs _ => hm hs⟩
  choose δ hδ hδ' using h1
  rcases isEmpty_or_nonempty ι with he | he
  · exact ⟨1, one_pos, fun s _ i => he.elim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
    exact ⟨δ i₀, hδ i₀, fun s hs i hi => (hi₀ i).trans (hδ' i s hs hi)⟩
where
  pow_pos_of_ne {a : ℝ} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {k : ℝ} {ρ ρ' x : ι → ℝ} {K : Set (ℝ × (ι → ℝ))}
  {W : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {T : ℝ≥0}

/-- The truncated rate: continuous everywhere, equal to the rate on states with gaps `≥ δ`. -/
def rate (ρ ρ' : ι → ℝ) (δ : ℝ) (s : ℝ × (ι → ℝ)) (i : ι) : ℝ :=
  if ρ i = ρ' i then 0 else 2 / max ((s.2 i - s.1) ^ 2) δ

omit [Fintype ι] in
theorem continuous_rate (ρ ρ' : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    Continuous fun s : ℝ × (ι → ℝ) => rate ρ ρ' δ s i := by
  unfold rate
  split_ifs
  · exact continuous_const
  · exact continuous_const.div (by fun_prop) fun s => (lt_max_of_lt_right hδ).ne'

omit [Fintype ι] in
theorem rate_nonneg (ρ ρ' : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (s : ℝ × (ι → ℝ)) (i : ι) :
    0 ≤ rate ρ ρ' δ s i := by
  unfold rate
  split_ifs
  · exact le_rfl
  · exact div_nonneg two_pos.le (hδ.le.trans (le_max_right _ _))

omit [Fintype ι] in
theorem rate_le (ρ ρ' : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (s : ℝ × (ι → ℝ)) (i : ι) :
    rate ρ ρ' δ s i ≤ 2 / δ := by
  unfold rate
  split_ifs
  · positivity
  · exact div_le_div_of_nonneg_left two_pos.le hδ (le_max_right _ _)

omit [Fintype ι] in
theorem rate_eq {δ : ℝ} {s : ℝ × (ι → ℝ)} (h : ∀ i, ρ i ≠ ρ' i → δ ≤ (s.2 i - s.1) ^ 2) :
    rate ρ ρ' δ s = (vel ρ ρ' s).2 := by
  funext i
  unfold rate vel
  by_cases hi : ρ i = ρ' i
  · simp [hi]
  · simp [hi, max_eq_left (h i hi)]

/-- **The stopped Itô formula in the coordinates of the density.** -/
theorem ito_gen [IsProbabilityMeasure P] (hk : 0 < k) (hB : IsFilteredBrownianReal 𝓕 B P)
    (hK : IsCompact K) (hKU : K ⊆ Reg ρ ρ')
    (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ i ω, Continuous (V i · ω))
    (hWm : ∀ t, Measurable[𝓕 t] (W t)) (hVm : ∀ i t, Measurable[𝓕 t] (V i t))
    (hV0 : ∀ i ω, V i 0 ω = x i)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, τ ω ≤ T)
    (hS : ∀ᵐ ω ∂P, Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧ W 0 ω = 0)
    {Φ : Crd ι × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Dom k ρ ρ' (cst ρ x))) {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂P, g ω = ∫ s in (0 : ℝ)..τ ω,
      itoGen Φ ((fun i => V i s.toNNReal ω, acc ρ ρ' (W · ω) (fun i => (V i · ω)) s.toNNReal),
        B s.toNNReal ω) (vel ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal))) :
    Integrable (fun ω => Φ ((fun i => V i (τ ω) ω,
      acc ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)), B (τ ω) ω) - g ω) P ∧
    ∫ ω, (Φ ((fun i => V i (τ ω) ω,
      acc ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)), B (τ ω) ω) - g ω) ∂P = Φ ((x, 0), 0) := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_gap hK hKU
  -- the exceptional set
  have hgood : ∀ᵐ ω ∂P, (Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧ W 0 ω = 0) ∧
      Continuous (B · ω) := hS.and hB.1.cont
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hgoodω : ∀ ω, ω ∈ Nᶜ → (Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧
      W 0 ω = 0) ∧ Continuous (B · ω) := fun ω hω => by
    by_contra hc
    exact hω (hNsub hc)
  set 𝓖 := InteractingSLE.Ito.nullAugmented 𝓕 P with h𝓖
  obtain ⟨b, hB', hB'c, hbG, hbN⟩ : ∃ b : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal 𝓖 b P ∧
      (∀ ω, Continuous (b · ω)) ∧ (∀ ω, ω ∉ N → ∀ t, b t ω = B t ω) ∧ ∀ ω ∈ N, ∀ t, b t ω = 0 := by
    obtain ⟨h1, h2⟩ := InteractingSLE.Ito.isFilteredBrownianReal_modify hB hNm.compl
      (by simpa using hN0) fun ω hω => (hgoodω ω hω).2
    exact ⟨_, h1, h2, fun ω hω t => ite_eq_left hω, fun ω hω t => ite_eq_right fun h => h hω⟩
  have hle : 𝓕 ≤ 𝓖 := InteractingSLE.Ito.le_nullAugmented 𝓕 P
  have hNt : ∀ t, MeasurableSet[𝓖 t] N :=
    InteractingSLE.Ito.measurableSet_nullAugmented_of_null hNm hN0
  set σ : Ω → ℝ≥0 := fun ω => if ω ∈ N then 0 else τ ω with hσdef
  have hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0) := by
    intro t
    have e : {ω | (σ ω : WithTop ℝ≥0) ≤ t} = N ∪ {ω | (τ ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [hσdef, hω, ite_true, mem_ofPred_eq, mem_union, true_or, iff_true]
        exact bot_le
      · simp [hσdef, hω]
    exact e ▸ (hNt t).union (hle t _ (hτ t))
  have hσT : ∀ ω, σ ω ≤ T := fun ω => by
    simp only [hσdef]; split_ifs
    · exact zero_le
    · exact hτT ω
  -- the coordinates
  set R : ℝ → Ω → ι → ℝ := fun s ω => rate ρ ρ' δ (st (W · ω) (fun i => (V i · ω)) s.toNNReal)
    with hR
  have hstc : ∀ ω, Continuous fun s : ℝ => st (W · ω) (fun i => (V i · ω)) s.toNNReal := fun ω =>
    ((hWc ω).comp continuous_real_toNNReal).prodMk
      (continuous_pi fun i => (hVc i ω).comp continuous_real_toNNReal)
  have hRc : ∀ ω i, Continuous fun s => R s ω i := fun ω i =>
    (continuous_rate ρ ρ' hδ i).comp (hstc ω)
  set Λ : ℝ≥0 → Ω → Crd ι := fun t ω =>
    (fun i => V i t ω, fun i => ∫ s in (0 : ℝ)..t, R s ω i) with hΛ
  set lam : ℝ → Ω → Crd ι := fun s ω =>
    (fun i => 2 / (V i s.toNNReal ω - W s.toNNReal ω), R s ω) with hlam
  have hΛc : ∀ ω, Continuous fun t => Λ t ω := fun ω =>
    (continuous_pi fun i => hVc i ω).prodMk (continuous_pi fun i =>
      ((intervalIntegral.continuous_primitive (fun a b => (hRc ω i).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe))
  have hΛm : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ ω)) ω := by
    intro t
    have h1 : ∀ i, StronglyMeasurable[𝓖 t] fun ω => (Λ (min t (σ ω)) ω).1 i := fun i =>
      Semimart.stronglyAdapted_stop (f := fun s ω => (Λ s ω).1 i)
        (fun s => ((hVm i s).mono (hle s) le_rfl).stronglyMeasurable)
        (fun ω => (continuous_apply i).comp (continuous_fst.comp (hΛc ω))) hσ t
    have h2 : ∀ i, StronglyMeasurable[𝓖 t] fun ω => (Λ (min t (σ ω)) ω).2 i := fun i => by
      refine Semimart.stronglyAdapted_stop (f := fun s ω => (Λ s ω).2 i) (fun s => ?_)
        (fun ω => (continuous_apply i).comp (continuous_snd.comp (hΛc ω))) hσ t
      refine (@ExtZhan.measurable_integral_of_cont Ω (𝓖 s) (fun ω r => R r ω i) s s.coe_nonneg
        (fun ω => (hRc ω i).continuousOn) fun r hr => ?_).stronglyMeasurable
      have hrs : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hm : Measurable[𝓖 s] fun ω => st (W · ω) (fun i => (V i · ω)) r.toNNReal :=
        ((hWm _).mono ((𝓕.mono hrs).trans (hle s)) le_rfl).prodMk
          (@Measurable.of_eval Ω ι (fun _ => ℝ) (𝓖 s) _ _ fun j =>
            (hVm j _).mono ((𝓕.mono hrs).trans (hle s)) le_rfl)
      exact (continuous_rate ρ ρ' hδ i).measurable.comp hm
    have h3 : Measurable[𝓖 t] fun ω => (Λ (min t (σ ω)) ω).1 :=
      @Measurable.of_eval Ω ι (fun _ => ℝ) (𝓖 t) _ _ fun i => (h1 i).measurable
    have h4 : Measurable[𝓖 t] fun ω => (Λ (min t (σ ω)) ω).2 :=
      @Measurable.of_eval Ω ι (fun _ => ℝ) (𝓖 t) _ _ fun i => (h2 i).measurable
    exact Measurable.prodMk h3 h4
  -- facts on a good sample
  have hσN : ∀ ω ∈ N, σ ω = 0 := fun ω hω => by simp [hσdef, hω]
  have hσG : ∀ ω, ω ∉ N → σ ω = τ ω := fun ω hω => by simp [hσdef, hω]
  have hSω : ∀ ω, ω ∉ N → Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧ W 0 ω = 0 :=
    fun ω hω => (hgoodω ω hω).1
  have hRv : ∀ ω, ω ∉ N → ∀ s : ℝ, s.toNNReal ≤ τ ω →
      R s ω = (vel ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal)).2 := fun ω hω s hs =>
    rate_eq fun i hi => hgap _ ((hSω ω hω).1.mem _ hs) i hi
  have hacc : ∀ ω, ω ∉ N → ∀ t ≤ τ ω, Λ t ω =
      (fun i => V i t ω, acc ρ ρ' (W · ω) (fun i => (V i · ω)) t) := fun ω hω t ht => by
    refine Prod.ext rfl (funext fun i => ?_)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    exact congrFun (hRv ω hω s ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)) i
  have hlamv : ∀ ω, ω ∉ N → ∀ s : ℝ, s.toNNReal ≤ τ ω →
      lam s ω = vel ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) := fun ω hω s hs =>
    Prod.ext rfl (hRv ω hω s hs)
  have hΛ0 : ∀ ω, Λ 0 ω = (x, 0) := fun ω => by
    refine Prod.ext (funext fun i => hV0 i ω) (funext fun i => ?_)
    simp [hΛ]
  have h0K : ((0 : ℝ), x) ∈ K := by
    have hne : (Nᶜ).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      rw [h, measure_univ] at hN0
      exact one_ne_zero hN0
    obtain ⟨ω, hω⟩ := hne
    have h := (hSω ω hω).1.mem 0 zero_le
    have e : st (W · ω) (fun i => (V i · ω)) 0 = (0, x) :=
      Prod.ext (hSω ω hω).2 (funext fun i => hV0 i ω)
    rwa [e] at h
  have hb0 : ∀ ω, b 0 ω = 0 := fun ω => by
    by_cases hω : ω ∈ N
    · exact hbN ω hω 0
    · rw [hbG ω hω]
      have h := (hSω ω hω).1.drv 0 zero_le
      simp only [hV0, sub_self, mul_zero, Finset.sum_const_zero, sub_zero, (hSω ω hω).2] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (Real.sqrt_pos.2 hk).ne'
  -- the compact set
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ h0K)
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn
    (f := fun s : ℝ × (ι → ℝ) => (s.1 - cst ρ x + 1 / 2 * ∑ i, ρ i * s.2 i) / √k)
    (by fun_prop)
  have hsk : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hbw : ∀ (v : ι → ℝ) (r : ℝ), (wOf k ρ (cst ρ x) v r, v) ∈ K → ‖r‖ ≤ Cb := fun v r h => by
    have h' := hCb _ h
    have e : (wOf k ρ (cst ρ x) v r - cst ρ x + 1 / 2 * ∑ i, ρ i * v i) / √k = r := by
      unfold wOf; field_simp; ring
    simpa only [e] using h'
  set CL : ℝ := 2 / δ * T with hCL
  have hCL0 : 0 ≤ CL := mul_nonneg (div_nonneg two_pos.le hδ.le) T.coe_nonneg
  set Kc : Set (Crd ι × ℝ) :=
    {p | (wOf k ρ (cst ρ x) p.1.1 p.2, p.1.1) ∈ K} ∩ {p | ‖p.1.2‖ ≤ CL} with hKc
  have hKcc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (hK.isClosed.preimage ((contDiff_wOf k ρ (cst ρ x) (n := 0)).continuous.prodMk
        (continuous_fst.comp continuous_fst))).inter ?_
      exact isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Crd ι × ℝ))
        (r := max (max C CL) Cb)).subset fun p hp => ?_
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
      exact max_le_max (max_le_max ((norm_snd_le _).trans (hC _ hp.1)) hp.2) (hbw _ _ hp.1)
  have hKcU : Kc ⊆ Dom k ρ ρ' (cst ρ x) := fun p hp => hKU hp.1
  have hRle : ∀ ω (t : ℝ≥0), t ≤ T → ‖(Λ t ω).2‖ ≤ CL := fun ω t ht => by
    refine (pi_norm_le_iff_of_nonneg hCL0).2 fun i => ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / δ) fun s _ => ?_).trans ?_
    · rw [Real.norm_of_nonneg (rate_nonneg ρ ρ' hδ _ i)]; exact rate_le ρ ρ' hδ _ i
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (div_nonneg two_pos.le hδ.le)
  have hinK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, b t ω) ∈ Kc := fun ω t ht => by
    refine ⟨?_, hRle ω t (ht.trans (hσT ω))⟩
    by_cases hω : ω ∈ N
    · rw [hσN ω hω] at ht
      obtain rfl : t = 0 := le_antisymm ht zero_le
      show (wOf k ρ (cst ρ x) (Λ 0 ω).1 (b 0 ω), (Λ 0 ω).1) ∈ K
      rw [hΛ0, hb0]
      have e : wOf k ρ (cst ρ x) x 0 = 0 := by simp [wOf, cst]
      rw [e]; exact h0K
    · rw [hσG ω hω] at ht
      show (wOf k ρ (cst ρ x) (fun i => V i t ω) (b t ω), fun i => V i t ω) ∈ K
      rw [hbG ω hω, (hSω ω hω).1.wOf_eq ht]
      exact (hSω ω hω).1.mem t ht
  have hint : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω) := fun ω => by
    by_cases hω : ω ∈ N
    · rw [hσN ω hω, NNReal.coe_zero]
    · rw [hσG ω hω]
      have h1 : ∀ i, IntervalIntegrable (fun s : ℝ => (lam s ω).1 i) volume 0 (τ ω) :=
        (hSω ω hω).1.int
      have h2 : ∀ i, IntervalIntegrable (fun s : ℝ => (lam s ω).2 i) volume 0 (τ ω) :=
        fun i => (hRc ω i).intervalIntegrable _ _
      exact ⟨(Integrable.of_eval fun i => (h1 i).1).prodMk (Integrable.of_eval fun i => (h2 i).1),
        (Integrable.of_eval fun i => (h1 i).2).prodMk (Integrable.of_eval fun i => (h2 i).2)⟩
  have hflow : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t ht
    by_cases hω : ω ∈ N
    · rw [hσN ω hω] at ht
      obtain rfl : t = 0 := le_antisymm ht zero_le
      simp
    · have hi := (hint ω).mono_set (c := 0) (d := (t : ℝ)) (by
        rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (σ ω).coe_nonneg]
        exact Icc_subset_Icc le_rfl (by exact_mod_cast ht))
      rw [hσG ω hω] at ht
      have hi1 : IntervalIntegrable (fun s => (lam s ω).1) volume 0 t := ⟨hi.1.fst, hi.2.fst⟩
      have hi2 : IntervalIntegrable (fun s => (lam s ω).2) volume 0 t := ⟨hi.1.snd, hi.2.snd⟩
      have ha : (∫ s in (0 : ℝ)..t, lam s ω).1 = ∫ s in (0 : ℝ)..t, (lam s ω).1 :=
        ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).intervalIntegral_comp_comm hi).symm
      have hb' : (∫ s in (0 : ℝ)..t, lam s ω).2 = ∫ s in (0 : ℝ)..t, (lam s ω).2 :=
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).intervalIntegral_comp_comm hi).symm
      rw [hΛ0]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · rw [Prod.fst_add, Pi.add_apply, ha]
        have hc : (∫ s in (0 : ℝ)..t, (lam s ω).1) i = ∫ s in (0 : ℝ)..t, (lam s ω).1 i :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).intervalIntegral_comp_comm
            hi1).symm
        rw [hc]
        exact (hSω ω hω).1.flow t ht i
      · rw [Prod.snd_add, Pi.add_apply, hb']
        show _ = (0 : ℝ) + _
        rw [zero_add]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).intervalIntegral_comp_comm
          hi2
  set Kb : ℝ := (∑ _i : ι, 2 * C) + CL with hKb
  have hKbω : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb := by
    intro ω
    have hKb0 : 0 ≤ Kb := add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hCL0
    by_cases hω : ω ∈ N
    · rw [hσN ω hω]; simpa using hKb0
    have hS' := (hSω ω hω).1
    have hi := hint ω
    rw [hσG ω hω] at hi ⊢
    have h1 : ∀ i, IntervalIntegrable (fun s : ℝ => |2 / (V i s.toNNReal ω - W s.toNNReal ω)|)
        volume 0 (τ ω) := fun i => (hS'.int i).abs
    have hsum : IntervalIntegrable (fun s : ℝ =>
        ∑ i, |2 / (V i s.toNNReal ω - W s.toNNReal ω)|) volume 0 (τ ω) := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => h1 i
      simpa only [Finset.sum_fn] using this
    have hrc : IntervalIntegrable (fun _ : ℝ => 2 / δ) volume 0 (τ ω) := intervalIntegrable_const
    calc ∫ s in (0 : ℝ)..(τ ω), ‖lam s ω‖
        ≤ ∫ s in (0 : ℝ)..(τ ω), ((∑ i, |2 / (V i s.toNNReal ω - W s.toNNReal ω)|) + 2 / δ) := by
          refine intervalIntegral.integral_mono_on (τ ω).coe_nonneg hi.norm (hsum.add hrc)
            fun s _ => ?_
          have hs0 : 0 ≤ ∑ i, |2 / (V i s.toNNReal ω - W s.toNNReal ω)| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hd0 : 0 ≤ 2 / δ := div_nonneg two_pos.le hδ.le
          rw [Prod.norm_def]
          refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
            ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
          · exact (Finset.single_le_sum (f := fun i => |2 / (V i s.toNNReal ω - W s.toNNReal ω)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right hd0)
          · rw [Real.norm_of_nonneg (rate_nonneg ρ ρ' hδ _ i)]
            exact (rate_le ρ ρ' hδ _ i).trans (le_add_of_nonneg_left hs0)
      _ = (∑ i, ∫ s in (0 : ℝ)..(τ ω), |2 / (V i s.toNNReal ω - W s.toNNReal ω)|) +
            2 / δ * τ ω := by
          rw [intervalIntegral.integral_add hsum hrc,
            intervalIntegral.integral_finsetSum fun i _ => h1 i, intervalIntegral.integral_const]
          simp only [sub_zero, smul_eq_mul]; ring
      _ ≤ Kb := by
          refine add_le_add (Finset.sum_le_sum fun i _ => (hS'.speed_le i).trans ?_)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hτT ω) (div_nonneg two_pos.le hδ.le))
          have e1 : |V i (τ ω) ω| ≤ C :=
            ((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hC _ (hS'.mem _ le_rfl))
          have e2 : |x i| ≤ C := ((norm_le_pi_norm x i).trans (norm_snd_le ((0 : ℝ), x))).trans (hC _ h0K)
          calc |V i (τ ω) ω - x i| ≤ |V i (τ ω) ω| + |x i| := abs_sub _ _
            _ ≤ 2 * C := by linarith
  -- the martingale
  have hM := InteractingSLE.Ito.martingale_itoLocalized hB' hB'c (isOpen_Dom k ρ ρ' (cst ρ x)) hΦ
    hKcc hKcU hσ hΛm hint hflow hKbω hinK
  have hae : (fun ω => Φ (Λ (min T (σ ω)) ω, b (min T (σ ω)) ω) -
      ∫ s in (0 : ℝ)..(min T (σ ω) : ℝ≥0), itoGen Φ (Λ s.toNNReal ω, b s.toNNReal ω) (lam s ω))
      =ᵐ[P] fun ω => Φ ((fun i => V i (τ ω) ω,
        acc ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)), B (τ ω) ω) - g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, hg] with ω hω hgω
    rw [min_eq_right (hσT ω), hσG ω hω, hbG ω hω, hacc ω hω _ le_rfl, hgω]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (τ ω).coe_nonneg] at hs
    have hs' := Real.toNNReal_le_iff_le_coe.2 hs.2
    show itoGen Φ (Λ s.toNNReal ω, b s.toNNReal ω) (lam s ω) = _
    rw [hacc ω hω _ hs', hbG ω hω, hlamv ω hω s hs']
  refine ⟨(hM.integrable T).congr hae, ?_⟩
  have hME := hM.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ
  simp only [setIntegral_univ] at hME
  rw [← integral_congr_ae hae]
  refine hME.symm.trans ?_
  have e0 : ∀ ω, Φ (Λ (min 0 (σ ω)) ω, b (min 0 (σ ω)) ω) -
      ∫ s in (0 : ℝ)..(min 0 (σ ω) : ℝ≥0), itoGen Φ (Λ s.toNNReal ω, b s.toNNReal ω) (lam s ω) =
      Φ ((x, 0), 0) := fun ω => by
    rw [min_eq_left zero_le, hΛ0, hb0, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  rw [integral_congr_ae (ae_of_all _ e0), integral_const, probReal_univ, one_smul]

end Ito

end IGBlueprint.Lib.N7_2Fin
