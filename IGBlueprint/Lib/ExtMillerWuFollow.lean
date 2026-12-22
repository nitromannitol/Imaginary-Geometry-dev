import IGBlueprint.Lib.ExtMillerWuMeas
import IGBlueprint.Lib.ExtMillerWuWien

/-!
# Miller–Wu, intersection dimension: the evolution follows the pure driver after the restart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The pure drivers whose left flow from `m` stays above `2δ` and which swallow `a` before `N`. -/
def Dg (κ ρ m δ a N : ℝ) : Set CPath :=
  {f | Continuous (cDr κ ρ f) ∧ cDr κ ρ f 0 = 0 ∧ Alive (fun s => -cDr κ ρ f s) m N ∧
    (∀ s ∈ Icc 0 N, 2 * δ ≤ cflow (fun s => -cDr κ ρ f s) m s) ∧ ¬ Alive (cDr κ ρ f) a N}

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ε R : ℝ≥0} {δ x : ℝ}

/-- The pathwise conclusion of the restart. -/
def Fol (κ ρ : ℝ) {nL : ℕ} (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (σ N : ℝ≥0) (δ : ℝ)
    (f : CPath) (ω : Ω) : Prop :=
  ∀ S ≤ N, (∀ t ≤ S, ∀ i, δ ≤ W (σ + t) ω - VL i (σ + t) ω) →
    ∀ t ≤ S, W (σ + t) ω - W σ ω = cD κ ρ f t

/-- **The evolution follows the pure driver up to `N`.** -/
theorem Lf.follow (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω}
    (hp : IsIntegratedSLEPath κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) (W · ω)
      (fun i t => VL i t ω) (fun _ t => V t ω) (B · ω) ⊤)
    {σ N : ℝ≥0} {δ m a : ℝ} (hδ : 0 < δ) {f : CPath} (hf : f ∈ Dg κ ρ m δ a N)
    (hm : ∀ i, m ≤ W σ ω - VL i σ ω) (hF : Fol κ ρ W VL σ N δ f ω) :
    (∀ t ≤ N, ∀ i, δ ≤ W (σ + t) ω - VL i (σ + t) ω) ∧
      ∀ s ∈ Icc (0 : ℝ) N, cDr κ ρ f s = wr W ω (σ + s) - wr W ω σ := by
  obtain ⟨hdc, hd0, hal, hY, -⟩ := hf
  obtain ⟨-, -, -, -, hLc, -, -, -, -, -, hgL, -, -, hLeq, -⟩ := hp
  have hLc' : ∀ i, Continuous fun t => VL i t ω := fun i =>
    continuousOn_univ.1 (by simpa using hLc i)
  have e0 : ∀ s : ℝ, 0 ≤ s → (σ + s).toNNReal = σ + s.toNNReal := fun s hs => by
    rw [Real.toNNReal_add σ.coe_nonneg hs, Real.toNNReal_coe]
  set Z : Fin nL → ℝ → ℝ := fun i s => W (σ + s.toNNReal) ω - VL i (σ + s.toNNReal) ω with hZd
  set D : ℝ → ℝ := fun s => W (σ + s.toNNReal) ω - W σ ω with hDd
  have hsh : Continuous fun s : ℝ => σ + s.toNNReal := continuous_const.add continuous_real_toNNReal
  have hZ : ∀ i, ∀ t ∈ Icc (0 : ℝ) N, Z i t = (W σ ω - VL i σ ω) + D t + ∫ s in (0 : ℝ)..t, 2 / Z i s := by
    intro i t ht
    have h1 := hLeq (σ + t.toNNReal) ENNReal.coe_lt_top i
    have h2 := hLeq σ ENNReal.coe_lt_top i
    have hc : ((σ + t.toNNReal : ℝ≥0) : ℝ) = σ + t := by
      rw [NNReal.coe_add, Real.coe_toNNReal t ht.1]
    have hint : IntervalIntegrable (fun s : ℝ => 2 / (VL i s.toNNReal ω - W s.toNNReal ω)) volume 0
        (σ + t) := by
      have := (hgL (σ + t.toNNReal) ENNReal.coe_lt_top i).const_mul (-2)
      rw [hc] at this
      refine this.congr fun s _ => ?_
      show -2 * (W s.toNNReal ω - VL i s.toNNReal ω)⁻¹ = _
      rw [← neg_sub (VL i s.toNNReal ω), inv_neg, div_eq_mul_inv]; ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le σ.coe_nonneg, uIcc_of_le (add_nonneg σ.coe_nonneg ht.1)]
        exact Icc_subset_Icc_right (by linarith [ht.1])) : IntervalIntegrable _ volume 0 (σ : ℝ))
      (hint.mono_set (by
        rw [uIcc_of_le (by linarith [ht.1] : (σ : ℝ) ≤ σ + t),
          uIcc_of_le (add_nonneg σ.coe_nonneg ht.1)]
        exact Icc_subset_Icc_left σ.coe_nonneg) : IntervalIntegrable _ volume (σ : ℝ) (σ + t))
    have e : ∫ s in (0 : ℝ)..t, 2 / Z i s =
        -∫ s in (σ : ℝ)..(σ + t), 2 / (VL i s.toNNReal ω - W s.toNNReal ω) := by
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := t)
        (fun s : ℝ => 2 / (VL i s.toNNReal ω - W s.toNNReal ω)) (σ : ℝ)
      rw [add_zero] at this
      rw [← this, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      simp only [hZd, e0 s hs.1]
      rw [← div_neg, neg_sub]
    rw [hc] at h1
    rw [e]
    simp only [hZd, hDd]
    beta_reduce at h1 h2
    linear_combination -h1 + h2 + hadd
  have key := gap_boot (ι := Fin nL) (N := N) (δ := δ) (m := m) N.coe_nonneg hδ hdc hd0 (Z := Z)
    (z := fun i => W σ ω - VL i σ ω) (D := D)
    (fun i => ((h.Wc ω).comp hsh).sub ((hLc' i).comp hsh)) hZ (by simp [hDd]) hm hal hY
    (fun S hS hgap t ht => by
      have h1 := hF S.toNNReal (Real.toNNReal_le_iff_le_coe.2 hS.2) (fun r hr i => by
        have := hgap r ⟨r.coe_nonneg, by
          rw [← Real.coe_toNNReal S hS.1]; exact NNReal.coe_le_coe.2 hr⟩ i
        simpa [hZd] using this) t.toNNReal (Real.toNNReal_le_toNNReal ht.2)
      exact h1)
  refine ⟨fun t ht i => ?_, fun s hs => ?_⟩
  · have := (key t ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩).1 i
    simpa [hZd] using this
  · rw [← (key s hs).2]
    simp only [hDd, wr, e0 s hs.1, Real.toNNReal_coe]

theorem cDr_cont {κ ρ : ℝ} (hκ : 0 < κ) (hρ : -2 < ρ) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) : ∀ᵐ f ∂μ, Continuous (cDr κ ρ f) ∧ cDr κ ρ f 0 = 0 := by
  have h0 : ∀ᵐ f ∂μ, canonBM 0 f = 0 := hμ.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_BesG (κ := κ) (ρ := ρ) hκ hρ hμ, h0] with f h1 h2
  have h3 := pth_of_bessel hρ (QuantumZipper.RS.continuous_canonBM f) h2 h1
  exact ⟨h3.wc, h3.w0⟩

/-- The pure drivers are good with probability close to `1`. -/
theorem exists_Dg {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2)
    {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) {m a : ℝ} {p : ℝ≥0∞} (hm : 0 < m) (ha : 0 < a)
    (hp : 0 < p) : ∃ (δ : ℝ) (N : ℝ≥0) (D : Set CPath), 0 < δ ∧ D ⊆ Dg k ρ m δ a N ∧ MeasurableSet D ∧
      μ Dᶜ < p := by
  classical
  have := ExtYuOne.bm_prob hμ
  obtain ⟨N₀, hN₀, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (cDr_cont hk hρ hμ))
  have hgood : ∀ f ∉ N₀, Continuous (cDr k ρ f) ∧ cDr k ρ f 0 = 0 := fun f hf => by
    by_contra h
    exact hf (hN₀ h)
  set d : CPath → ℝ → ℝ := fun f s => if f ∈ N₀ then 0 else -cDr k ρ f s with hd
  have hdc : ∀ f, Continuous (d f) := fun f => by
    by_cases hf : f ∈ N₀
    · simp only [hd, hf, ↓reduceIte]; exact continuous_const
    · simp only [hd, hf, ↓reduceIte]; exact (hgood f hf).1.neg
  have hdm : ∀ s, Measurable fun f => d f s := fun s => Measurable.ite hNm measurable_const
    (measurable_pi_iff.1 (measurable_cD hk hρ) s.toNNReal).neg
  have hrm : ∀ (δ : ℝ), 0 < δ → ∀ t : ℝ, 0 ≤ t → Measurable fun f => regFlow (d f) δ m t := by
    intro δ hδ t ht
    obtain ⟨⟨K, hK⟩, ⟨M, hM⟩, -⟩ := lipData_regDrift_two (w := fun _ => (0 : ℝ)) continuous_const hδ
    have := QuantumZipper.Dynkin.measurable_of_integralEq
      (Filtration.const ℝ≥0 (inferInstance : MeasurableSpace CPath) le_rfl)
      (B := fun (t : ℝ≥0) f => -d f t) (fun t => (hdm t).neg)
      (fun f => ((hdc f).comp NNReal.continuous_coe).neg) hK
      (fun y => by rw [Real.norm_eq_abs]; exact hM y) (u := m) (e := (1 : ℝ))
      (U := fun t f => regFlow (d f) δ m t) (fun f t => by
        rw [regFlow_eq (hdc f) hδ m t.coe_nonneg, smul_eq_mul, mul_one]
        have e2 : ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (d f) δ m s) =
            ∫ s in (0 : ℝ)..t, Bessel.regDrift 2 δ (regFlow (d f) δ m (s.toNNReal : ℝ)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le t.coe_nonneg] at hs
          simp only [Real.coe_toNNReal s hs.1]
        rw [e2]
        try ring)
      (fun f => (continuousOn_regFlow (hdc f) hδ m).comp_continuous NNReal.continuous_coe
        fun t => t.coe_nonneg) t.toNNReal
    rw [Real.coe_toNNReal t ht] at this
    exact this
  set dn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hdn
  have hdn0 : ∀ n, 0 < dn n := fun n => by simp only [hdn]; positivity
  have hN₀ae : ∀ᵐ f ∂μ, f ∉ N₀ := measure_eq_zero_iff_ae_notMem.1 hN0
  have hsw := ae_wiener hk hk4 hρ hρ₃ hμ
  have hcD : ∀ f ∉ N₀, Continuous (cD k ρ f) ∧ cD k ρ f 0 = 0 := fun f hf => by
    obtain ⟨h1, h2⟩ := hgood f hf
    constructor
    · have := h1.comp NNReal.continuous_coe
      convert this using 1
      funext t
      simp [cDr]
    · simpa [cDr] using h2
  have hp2 : 0 < p / 2 := ENNReal.half_pos hp.ne'
  -- the swallowing time
  set F : ℕ → Set CPath := fun n => {f | f ∈ N₀ ∨ Alive (cDr k ρ f) a n} with hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n => by
    have e : F n = N₀ ∪ (cD k ρ ⁻¹' (LP.LP3.aliveSet 1 a ha (n : ℝ≥0))) := by
      ext f
      by_cases hf : f ∈ N₀
      · simp [hF, hf]
      · obtain ⟨h1, h2⟩ := hcD f hf
        have h3 : LP.LP3.pathDrive 1 (cD k ρ f) = cDr k ρ f := funext fun s => one_mul _
        simp only [hF, mem_ofPred_eq, hf, false_or, mem_union, mem_preimage,
          LP.LP3.mem_aliveSet_iff h1 h2, h3]
        refine ⟨fun h => N2_6.isForwardSol_of_alive h, fun ⟨v, hv⟩ =>
          N2_6.alive_of_isForwardSol (Nat.cast_nonneg n) (by rw [(hgood f hf).2]; exact ha) hv⟩
    rw [e]
    exact hNm.union ((LP.LP3.measurableSet_aliveSet _ _ _ _).preimage (measurable_cD hk hρ))
  have hlimF : Tendsto (fun n => μ (F n)) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := ∅)
      (As := F) atTop MeasurableSet.empty hFm ?_
    · simpa using this
    · filter_upwards [hN₀ae, hsw] with f h1 h2
      obtain ⟨h3, h4⟩ := hcD f h1
      obtain ⟨t, ht⟩ := ((mem_SwS_iff h3 h4).1 h2.1).1 a ha
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (t : ℝ)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [hF, mem_ofPred_eq, h1, false_or, mem_empty_iff_false, iff_false]
      exact fun h => ht (Alive.mono h (hn₀.trans (Nat.cast_le.2 hn)))
  obtain ⟨N, hN⟩ := (hlimF.eventually (gt_mem_nhds hp2)).exists
  -- the gap
  set E : ℕ → Set CPath := fun n =>
    {f | ∀ s ∈ Icc (0 : ℝ) N, 2 * dn n ≤ regFlow (d f) (2 * dn n) m s} with hE
  have h2n : ∀ n, 0 < 2 * dn n := fun n => by have := hdn0 n; positivity
  have hEm : ∀ n, MeasurableSet (E n) := fun n => by
    have h2 := h2n n
    have e : E n =
        (⋂ q : ℚ, {f | (0 : ℝ) ≤ q → (q : ℝ) ≤ N → 2 * dn n ≤ regFlow (d f) (2 * dn n) m q}) ∩
          {f | 2 * dn n ≤ regFlow (d f) (2 * dn n) m N} := by
      ext f
      simp only [hE, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [forall_Icc_iff_rat ((continuousOn_regFlow (hdc f) h2 m).mono fun s hs => hs.1)]
      simp
    rw [e]
    refine (MeasurableSet.iInter fun q => ?_).inter (measurableSet_le measurable_const
      (hrm _ h2 _ (Nat.cast_nonneg N)))
    by_cases h : (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ N
    · simp only [h.1, h.2, forall_const]
      exact measurableSet_le measurable_const (hrm _ h2 _ h.1)
    · have : {f : CPath | (0 : ℝ) ≤ q → (q : ℝ) ≤ N → 2 * dn n ≤ regFlow (d f) (2 * dn n) m q} = univ := by
        ext f; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact fun h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]; exact MeasurableSet.univ
  have hlim : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (A := ∅)
      (As := fun n => (E n)ᶜ) atTop MeasurableSet.empty (fun n => (hEm n).compl) ?_
    · simpa using this
    · filter_upwards [hN₀ae, hsw] with f h1 h2
      obtain ⟨h3, h4⟩ := hcD f h1
      have h5 := (mem_SwL_iff h3 h4).1 h2.2 m hm N
      have e : (fun s : ℝ => -cD k ρ f s.toNNReal) = d f := by
        funext s; simp only [hd, h1, ↓reduceIte]; rfl
      rw [e] at h5
      obtain ⟨η, hη, hr⟩ := exists_reg (hdc f) h5 (NNReal.coe_nonneg _)
      obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (half_pos hη)
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      have h6 : dn n ≤ 1 / ((n₀ : ℝ) + 1) := Nat.one_div_le_one_div hn
      exact hr.of_le (hdc f) hη (h2n n) (by linarith)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hp2)).exists
  refine ⟨dn n, N, E n ∩ (F N)ᶜ, hdn0 n, ?_, (hEm n).inter (hFm N).compl, ?_⟩
  · rintro f ⟨h1, h2⟩
    have hf : f ∉ N₀ := fun h => h2 (Or.inl h)
    have e : (fun s : ℝ => -cDr k ρ f s) = d f := by
      funext s; simp only [hd, hf, ↓reduceIte]
    have h3 : Reg (d f) (2 * dn n) m N := h1
    refine ⟨(hgood f hf).1, (hgood f hf).2, ?_, fun s hs => ?_, fun h => h2 (Or.inr h)⟩
    · rw [e]; exact h3.alive (hdc f) (h2n n)
    · rw [e, cflow_eq_regFlow (hdc f) (h2n n) h3 hs]; exact h3 s hs
  · rw [compl_inter, compl_compl]
    calc μ ((E n)ᶜ ∪ F N) ≤ μ (E n)ᶜ + μ (F N) := measure_union_le _ _
      _ < p / 2 + p / 2 := ENNReal.add_lt_add hn hN
      _ = p := ENNReal.add_halves p

end IGBlueprint.Lib.ExtMillerWu
