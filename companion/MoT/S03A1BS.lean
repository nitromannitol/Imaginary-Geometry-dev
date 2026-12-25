import MoT.S03A1BO

/-!
# A1b, part S: from densities with a mean rate to the statements on the averaged rule

`Rep P ν O r dens`: on each compact part of `O` and below some scale, `dens` is a random density with a mean rate (`Dn`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N76_1VagueLocal IGBlueprint.Lib.N76_1VagueCertificate
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {P : Measure Ω} {ν : Measure X} [SFinite ν] {O : Set X} {r : ℝ} {dens : Ω → ℝ → X → ℝ} {μs : Ω → ℕ → Measure X}

def Rep (P : Measure Ω) (ν : Measure X) (O : Set X) (r : ℝ) (dens : Ω → ℝ → X → ℝ) : Prop :=
  ∀ K ⊆ O, IsCompact K → ∃ (s₀ N C : ℝ) (D : Ω → ℝ → X → ℝ), Dn P ν K s₀ N C r D ∧
    ∀ ω s t, t ∈ K → s₀ ≤ s → dens ω s t = D ω s t

/-- `μs` is the averaged rule of `dens`. -/
def Avg (ν : Measure X) (O : Set X) (dens : Ω → ℝ → X → ℝ) (μs : Ω → ℕ → Measure X) : Prop :=
  ∀ ω j, ∀ K ⊆ O, MeasurableSet K → (μs ω j).restrict K = (ν.restrict K).withDensity fun t =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), dens ω s t)

theorem ag_of {K : Set X} {s₀ : ℝ} {D : ℝ → X → ℝ} {ω : Ω} (H : Avg ν O dens μs) (hK : K ⊆ O) (hKm : MeasurableSet K)
    (h : ∀ s t, t ∈ K → s₀ ≤ s → dens ω s t = D s t) : Ag (μs ω) ν K D := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge s₀
  filter_upwards [eventually_ge_atTop N₀] with j hj
  have hj1 : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.2 (hj.trans (Nat.lt_two_pow_self).le))
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))]
  rw [H ω j K hK hKm]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hKm] with t ht
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hle] at hs
  exact h s t ht (hj1.trans hs.1)

theorem Rep.loc (H : Rep P ν O r dens) (hA : Avg ν O dens μs) : Loc P ν O r μs := fun K hK hKc => by
  obtain ⟨s₀, N, C, D, h1, h2⟩ := H K hK hKc
  exact ⟨s₀, N, C, D, h1, fun ω => ag_of hA hK h1.mK (h2 ω)⟩

theorem ends_ge {s₀ : ℝ} (M : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ s ∈ ends M (2 ^ j), s₀ ≤ s := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (s₀ + M)
  filter_upwards [eventually_ge_atTop N₀] with j hj s hs
  have h2 : ((j : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_lt.2 Nat.lt_two_pow_self
  push_cast at h2
  have h3 : (N₀ : ℝ) ≤ j := Nat.cast_le.2 hj
  have h4 : (0 : ℝ) < 2 ^ j := by positivity
  rcases hs with hs | hs
  · linarith [hs.1]
  · linarith [hs.1]

/-- **The end bands**, for all widths and all compact sets at once. -/
theorem Rep.bands (hO : IsOpen O) (H : Rep P ν O r dens) : ∀ᵐ ω ∂P, ∀ (M : ℝ) (K : Set X), IsCompact K → K ⊆ O →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ t in K, ENNReal.ofReal (dens ω s t) ∂ν) atTop (𝓝 0) := by
  obtain ⟨E, hE, hEO, -, -, -, hEe⟩ := exists_compact_cover hO
  have h1 : ∀ᵐ ω ∂P, ∀ n M : ℕ, Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in ends M (2 ^ j), ∫⁻ t in E n, ENNReal.ofReal (dens ω s t) ∂ν) atTop (𝓝 0) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro M
    obtain ⟨s₀, N, C, D, h1, h2⟩ := H (E n) (hEO n) (hE n)
    filter_upwards [h1.bands M] with ω hω
    refine hω.congr' ?_
    filter_upwards [ends_ge (s₀ := s₀) (M : ℝ)] with j hj
    congr 1
    refine setLIntegral_congr_fun (measurableSet_Icc.union measurableSet_Icc) fun s hs => ?_
    refine setLIntegral_congr_fun (hE n).measurableSet fun t ht => ?_
    show ENNReal.ofReal (D ω s t) = ENNReal.ofReal (dens ω s t)
    rw [h2 ω s t ht (hj s hs)]
  filter_upwards [h1] with ω hω M K hK hKO
  obtain ⟨n, hn⟩ := hEe K hKO hK
  obtain ⟨m, hm⟩ := exists_nat_ge M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω n m) (fun _ => zero_le) fun j => ?_
  refine mul_le_mul_right ?_ _
  refine (lintegral_mono fun s => lintegral_mono_set hn).trans (lintegral_mono_set ?_)
  exact union_subset_union (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))

/-- Convergence in mean: from the extended to the usual integral. -/
theorem l1_conv [IsProbabilityMeasure P] {Z V : Ω → ℝ} (hZ : Measurable Z) (hV : AEMeasurable V P) (iV : Integrable V P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ‖Z ω - V ω‖ₑ ∂P ≤ ENNReal.ofReal c) : Integrable Z P ∧ ∫ ω, |Z ω - V ω| ∂P ≤ c := by
  have h1 : Integrable (fun ω => Z ω - V ω) P := ⟨(hZ.aemeasurable.sub hV).aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨(h1.add iV).congr (ae_of_all _ fun ω => by simp), ?_⟩
  have h2 := ofReal_integral_norm_eq_lintegral_enorm h1
  rw [← h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h

/-- **The limit in mean**, for the densities `dens` and for all densities `D'` which are close to them in mean. -/
theorem Rep.conv [IsProbabilityMeasure P] (H : Rep P ν O r dens) (hA : Avg ν O dens μs) {m : Ω → Measure X} (hm : ∀ᵐ ω ∂P, LocalVague O (μs ω) (m ω))
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hfO : tsupport f ⊆ O) :
    Integrable (fun ω => ∫ x, f x ∂m ω) P ∧ ∃ C s₀, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ (D' : Ω → X → ℝ) (C' : ℝ), 0 ≤ C' →
      (Measurable fun p : Ω × X => D' p.1 p.2) → (∀ᵐ ω ∂P, IntegrableOn (fun t => f t * D' ω t) (tsupport f) ν) →
      ∫⁻ ω, ‖∫ t in tsupport f, f t * (D' ω t - dens ω s t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C' * Real.exp (-(r * s))) →
      Integrable (fun ω => ∫ x, f x * D' ω x ∂ν) P ∧
        ∫ ω, |(∫ x, f x * D' ω x ∂ν) - ∫ x, f x ∂m ω| ∂P ≤ (C + C') * Real.exp (-(r * s)) := by
  obtain ⟨s₀, N, C, D, h1, h2⟩ := H (tsupport f) hfO hc
  obtain ⟨A, hA0, hfA⟩ := bdd_test hf hc
  have hoff : ∀ t ∉ tsupport f, f t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
  obtain ⟨V, hV, h3, h4⟩ := h1.lim_meas (fun ω => ag_of hA hfO h1.mK (h2 ω)) hf.measurable hA0 hfA hoff
  have hVm : ∀ᵐ ω ∂P, V ω = ∫ x, f x ∂m ω := by
    filter_upwards [h4, hm] with ω h5 h6 using tendsto_nhds_unique h5 (h6.2.2.2 f hf hc hfO)
  have hCR := cR_nonneg h1.C0 h1.r0
  have hZm : ∀ {D' : Ω → X → ℝ} (_ : Measurable fun p : Ω × X => D' p.1 p.2), Measurable fun ω => ∫ t in tsupport f, f t * D' ω t ∂ν := fun hD =>
    (((hf.measurable.comp measurable_snd).mul hD).stronglyMeasurable.integral_prod_right' (ν := ν.restrict (tsupport f))).measurable
  have hDi : ∀ s ≥ s₀, ∀ᵐ ω ∂P, IntegrableOn (fun t => f t * D ω s t) (tsupport f) ν := fun s hs => by
    have hm1 : Measurable fun p : Ω × X => ENNReal.ofReal (D p.1 s p.2) := (h1.ms s).ennreal_ofReal
    have h7 := (h1.mass hs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.fK)
    filter_upwards [ae_lt_top hm1.lintegral_prod_right' h7.ne] with ω hω
    have h8 : IntegrableOn (fun t => D ω s t) (tsupport f) ν := by
      refine ⟨((h1.ms s).comp measurable_prodMk_left).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun t => ?_) hω⟩
      rw [← ofReal_norm, Real.norm_of_nonneg (h1.nonneg _ _ _)]
    exact h8.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hfA t)
  -- the limit is integrable
  have iV : Integrable V P := by
    have hs := le_refl s₀
    have k1 := h3 s₀ hs
    have k2 : Integrable (fun ω => ∫ t in tsupport f, f t * D ω s₀ t ∂ν) P := by
      have bd : ∀ ω, ‖∫ t in tsupport f, f t * D ω s₀ t ∂ν‖ₑ ≤ ENNReal.ofReal A * ∫⁻ t in tsupport f, ENNReal.ofReal (D ω s₀ t) ∂ν := fun ω => by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
        rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul hA0.le, Real.norm_of_nonneg (h1.nonneg _ _ _), Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hfA t) (h1.nonneg _ _ _))
      refine ⟨(hZm (D' := fun ω t => D ω s₀ t) (h1.ms s₀)).aestronglyMeasurable, (lintegral_mono bd).trans_lt ?_⟩
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h1.mass hs).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.fK))
    have k3 : Integrable (fun ω => (∫ t in tsupport f, f t * D ω s₀ t ∂ν) - V ω) P :=
      ⟨((hZm (D' := fun ω t => D ω s₀ t) (h1.ms s₀)).sub hV).aestronglyMeasurable, k1.trans_lt ENNReal.ofReal_lt_top⟩
    exact (k2.sub k3).congr (ae_of_all _ fun ω => by simp)
  refine ⟨iV.congr hVm, A * cR C r, s₀, by positivity, fun s hs D' C' hC' hD' hi hcl => ?_⟩
  have e1 : ∀ ω, ∫ x, f x * D' ω x ∂ν = ∫ t in tsupport f, f t * D' ω t ∂ν := fun ω =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [hoff t ht, zero_mul]).symm
  have k1 : ∫⁻ ω, ‖(∫ t in tsupport f, f t * D' ω t ∂ν) - V ω‖ₑ ∂P ≤ ENNReal.ofReal ((A * cR C r + C') * Real.exp (-(r * s))) := by
    refine (lint_tri (hZm hD') (hZm (D' := fun ω t => D ω s t) (h1.ms s))).trans ?_
    rw [add_mul, add_comm (A * cR C r * _), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (le_trans (le_of_eq (lintegral_congr_ae ?_)) hcl) (h3 s hs)
    filter_upwards [hi, hDi s hs] with ω i1 i2
    rw [← integral_sub i1 i2]
    congr 1
    refine setIntegral_congr_fun h1.mK fun t ht => ?_
    rw [h2 ω s t ht hs]; ring
  obtain ⟨k2, k3⟩ := l1_conv (hZm hD') hV.aemeasurable iV (by positivity) k1
  simp only [e1]
  refine ⟨k2, le_of_eq_of_le (integral_congr_ae ?_) k3⟩
  filter_upwards [hVm] with ω hω
  rw [hω]

end MoT.S03A1B
