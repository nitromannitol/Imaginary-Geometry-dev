import IGBlueprint.Lib.N72_3FinNulGap
import QuantumZipper.Proofs.RS.BMModulus

/-!
# Node 72.3, `NullStep`: the sum over the cells

`Zn w τ`: the values at the time `τ` of the gaps which open from zero at some time before `τ`, on the two sides at the same time. `vol_Zn`: for the noise
`-√κ B`, `κ > 4`, this set is almost surely Lebesgue null.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {κ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The values of the gaps which open on the two sides at the same time.** -/
def Zn (w : ℝ → ℝ) (τ : ℝ) : Set ℝ :=
  {y | ∃ s ∈ Ioo 0 τ, ∃ g h, Gz w s τ g ∧ Gz (fun r => -w r) s τ h ∧ (∀ u ∈ Ioc s τ, g u + h u < 2 * π) ∧ g τ = y}

/-- The same with a distance to the ends. -/
def Zm (w : ℝ → ℝ) (τ η : ℝ) : Set ℝ :=
  {y | ∃ s ∈ Ioo 0 τ, ∃ g h, Gz w s τ g ∧ Gz (fun r => -w r) s τ h ∧ (∀ u ∈ Ioc s τ, g u + h u < 2 * π) ∧ g τ = y ∧
    η ≤ g τ ∧ η ≤ h τ ∧ g τ + h τ ≤ 2 * π - 2 * η}

theorem Zn_sub (w : ℝ → ℝ) (τ : ℝ) : Zn w τ ⊆ ⋃ m : ℕ, Zm w τ (1 / ((m : ℝ) + 1)) := by
  rintro y ⟨s, hs, g, h, hg, hh, hgh, hy⟩
  have hτ : τ ∈ Ioc s τ := ⟨hs.2, le_rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (lt_min (hg.1.2.1 τ hτ).1 (hh.1.2.1 τ hτ).1) (show 0 < (2 * π - (g τ + h τ)) / 2 by linarith [hgh τ hτ]))
  rw [lt_min_iff, lt_min_iff] at hm
  exact mem_iUnion.2 ⟨m, s, hs, g, h, hg, hh, hgh, hy, hm.1.1.le, hm.1.2.le, by linarith [hm.2]⟩

theorem vol_liminf {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : ℕ → Set X) :
    μ {y | ∀ᶠ k in atTop, y ∈ A k} ≤ liminf (fun k => μ (A k)) atTop := by
  have h1 : {y | ∀ᶠ k in atTop, y ∈ A k} = ⋃ n, ⋂ k ≥ n, A k := by
    ext y; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  have h2 : Monotone fun n => ⋂ k ≥ n, A k := fun n m hnm => biInter_mono (fun k hk => le_trans hnm hk) fun _ _ => le_rfl
  rw [h1, h2.measure_iUnion, liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono fun n => le_iInf₂ fun k hk => measure_mono (biInter_subset_of_mem hk)

/-- The end of a cell. -/
def cT (τ : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i + 1) / (n + 1) * τ

/-- The Brownian motion after `a`. -/
def Bs (B : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) : ℝ≥0 → Ω → ℝ := fun s ω => B (a + s) ω - B a ω

/-- The bound of one cell. -/
def cV (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (η β : ℝ) (n i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  liminf (fun k : ℕ => Gc (1 / ((k : ℝ) + 1)) η (((τ : ℝ) / (n + 1)) ^ β) (wm κ (Bs B (cT τ n i)) ω) (wp κ (Bs B (cT τ n i)) ω) (τ - cT τ n i : ℝ≥0)) atTop

theorem eps_mem (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) < π := by
  refine ⟨by positivity, ?_⟩
  have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
  linarith [Real.pi_gt_three]

theorem Bs_meas (hBm : ∀ r, Measurable (B r)) (a r : ℝ≥0) : Measurable (Bs B a r) := (hBm _).sub (hBm _)

omit mΩ in
theorem Bs_cont (hBc : ∀ ω, Continuous (B · ω)) (a : ℝ≥0) (ω : Ω) : Continuous (Bs B a · ω) :=
  ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const

theorem meas_cV [SFinite P] (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (τ : ℝ≥0) (η β : ℝ) (n i : ℕ) :
    Measurable (cV κ B τ η β n i) :=
  Measurable.liminf fun k => meas_Gc (P := P) (Bs_meas hBm _) (Bs_cont hBc _) (eps_mem k).1 (eps_mem k).2 _

/-- **The mean of the bound of one cell.** -/
theorem int_cV (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hκ : 4 < κ) {τ : ℝ≥0} (hτ : 0 < τ)
    {η β : ℝ} (hη : 0 < η) (hηπ : η ≤ π) (hβ : 0 < β) {n : ℕ} (hn : (τ : ℝ) / (n + 1) ≤ 1) (i : ℕ) :
    ∫⁻ ω, cV κ B τ η β n i ω ∂P ≤ ENNReal.ofReal ((((τ : ℝ) / (n + 1)) ^ β) ^ nθ κ / nuc κ η) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hτ' : (0 : ℝ) < (τ : ℝ) / (n + 1) := div_pos (NNReal.coe_pos.2 hτ) (by positivity)
  refine (lintegral_liminf_le fun k => meas_Gc (P := P) (Bs_meas hBm _) (Bs_cont hBc _) (eps_mem k).1 (eps_mem k).2 _).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun k => cell_est (hB.shift (cT τ n i)) (Bs_meas hBm _) (Bs_cont hBc _) (fun ω => by simp) hκ
    (eps_mem k).1 (eps_mem k).2 hη hηπ (Real.rpow_pos_of_pos hτ' β) (Real.rpow_le_one hτ'.le hn hβ.le) _)).trans ?_
  rw [liminf_const]

/-- **The sum of the means tends to zero.** -/
theorem lim_cV {τ : ℝ≥0} (hτ : 0 < τ) {η β : ℝ} (hβ : 1 < β * nθ κ) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal ((((τ : ℝ) / (n + 1)) ^ β) ^ nθ κ / nuc κ η)) atTop (𝓝 0) := by
  have hc : 0 < nuc κ η := Real.exp_pos _
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hδ : Tendsto (fun n : ℕ => (τ : ℝ) / (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ : ℝ)
    simpa [div_eq_mul_inv] using this
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((τ : ℝ) / nuc κ η * ((τ : ℝ) / (n + 1)) ^ (β * nθ κ - 1))) atTop (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 (β * nθ κ - 1) (Or.inr (by linarith))).tendsto.comp hδ).const_mul ((τ : ℝ) / nuc κ η)
    rw [Real.zero_rpow (by linarith), mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  have hd : (0 : ℝ) < (τ : ℝ) / (n + 1) := by positivity
  show (n : ℝ≥0∞) * _ ≤ _
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (n : ℝ) * ((τ : ℝ) / (n + 1)) ≤ τ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hp : 0 ≤ ((τ : ℝ) / (n + 1)) ^ (β * nθ κ - 1) / nuc κ η := by positivity
  have h4 : ((τ : ℝ) / (n + 1)) ^ (β * nθ κ) = ((τ : ℝ) / (n + 1)) ^ (β * nθ κ - 1) * ((τ : ℝ) / (n + 1)) := by
    rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
  rw [← Real.rpow_mul hd.le, h4]
  calc _ = (n : ℝ) * ((τ : ℝ) / (n + 1)) * (((τ : ℝ) / (n + 1)) ^ (β * nθ κ - 1) / nuc κ η) := by ring
    _ ≤ τ * (((τ : ℝ) / (n + 1)) ^ (β * nθ κ - 1) / nuc κ η) := mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

end IGBlueprint.Lib.N72_3Fin
