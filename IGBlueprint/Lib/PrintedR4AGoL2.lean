import IGBlueprint.Lib.PrintedR4ATilt

/-!
# The limit of the field on the functions cut off near the real line

The pairings of the potentials of the cut-off functions converge, jointly in the two indices, and
a sequence which is Cauchy in mean square has a subsequence converging almost everywhere.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ContDiff
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV

namespace IGBlueprint.PrintedIV.R4A

/-- A sequence which is Cauchy in mean square has a subsequence converging almost everywhere. -/
theorem exists_ae_limit_of_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∫ o, (X m o - X n o) ^ 2 ∂P < ε) :
    ∃ (Y : Ω → ℝ) (ns : ℕ → ℕ), Measurable Y ∧ StrictMono ns ∧
      ∀ᵐ o ∂P, Tendsto (fun k => X (ns k) o) atTop (𝓝 (Y o)) := by
  set F : ℕ → Lp ℝ 2 P := fun n => (hX n).toLp (X n) with hF
  have hd : ∀ m n, dist (F m) (F n) ^ 2 = ∫ o, (X m o - X n o) ^ 2 ∂P := fun m n => by
    have h1 : dist (F m) (F n) = ‖((hX m).sub (hX n)).toLp _‖ := by
      rw [dist_eq_norm, MemLp.toLp_sub]
    rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((hX m).sub (hX n)).coeFn_toLp] with o hω
    rw [hω]
    simp [pow_two]
  have hc : CauchySeq F := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [← hd] at this
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hZ).exists_seq_tendsto_ae
  refine ⟨(Lp.aestronglyMeasurable Z).mk _, ns,
    (Lp.aestronglyMeasurable Z).stronglyMeasurable_mk.measurable, hns, ?_⟩
  filter_upwards [hae, (Lp.aestronglyMeasurable Z).ae_eq_mk,
    ae_all_iff.2 fun n => (hX n).coeFn_toLp] with o h1 h2 h3
  rw [← h2]
  exact h1.congr fun k => h3 (ns k)

variable {v : ℝ → ℝ} {t M R : ℝ} {ψ : ℂ → ℝ}

theorem tendsto_flowPot_cutUp (hψ : ContDiff ℝ ∞ ψ) (h : FlowTest v t ψ M R) (hv : Continuous v) (ht : 0 ≤ t) (y : ℂ) :
    Tendsto (fun n => flowPot v t (cutUp n ψ) y) atTop (𝓝 (flowPot v t ψ y)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  simp only [flowPot]
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖greenH (flowExt v t y) (flowExt v t z) * ψ z‖)
    (fun n => (integrableOn_potInner (h.cutUp n hψ) hv ht y).aestronglyMeasurable)
    (integrableOn_potInner h hv ht y).norm (fun n => ?_) ?_
  · refine Eventually.of_forall fun z => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (cutUp n ψ z), Real.norm_eq_abs (ψ z)]
    exact mul_le_mul_of_nonneg_left (abs_cutUp_le z) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hHm] with z hz
    exact (tendsto_cutUp hz).const_mul _

/-- The pairings of two cut-off functions converge, jointly in the two indices. -/
theorem tendsto_flowPair_cutUp (hψ : ContDiff ℝ ∞ ψ) (h : FlowTest v t ψ M R) (hv : Continuous v) (ht : 0 ≤ t) :
    Tendsto (fun p : ℕ × ℕ => flowPair v t (cutUp p.1 ψ) (cutUp p.2 ψ)) (atTop ×ˢ atTop)
      (𝓝 (flowPair v t ψ ψ)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hM0 : 0 ≤ M := h.M0
  have hQ0 : 0 ≤ potSize R := potSize_nonneg h.R0
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
      fun y hy => mem_closedBall_zero_iff.2 (h.supp y hy)
  have hψi : IntegrableOn (fun y => |ψ y|) H :=
    (h.cont.integrable_of_hasCompactSupport hψc).abs.integrableOn
  simp only [flowPair]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |ψ y| * (M * potSize R))
    (Eventually.of_forall fun p =>
      (integrableOn_pair (h.cutUp p.1 hψ) (h.cutUp p.2 hψ) hv ht).aestronglyMeasurable)
    (Eventually.of_forall fun p => Eventually.of_forall fun y => ?_) (hψi.mul_const _) ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases eq_or_ne (cutUp p.1 ψ y) 0 with h0 | h0
    · rw [h0, abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg hM0 hQ0)
    have hy : ψ y ≠ 0 := fun hc => h0 (by rw [cutUp, hc, zero_mul])
    exact mul_le_mul (abs_cutUp_le y)
      (abs_flowPot_le (h.cutUp p.2 hψ) hv ht fun _ => h.supp y hy) (abs_nonneg _) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem hHm] with y hy
    exact ((tendsto_cutUp hy).comp tendsto_fst).mul
      ((tendsto_flowPot_cutUp hψ h hv ht y).comp tendsto_snd)

/-- The energies of the differences of the cut-off functions tend to zero. -/
theorem tendsto_energy_cutUp_sub (hψ : ContDiff ℝ ∞ ψ) (h : FlowTest v t ψ M R) (hv : Continuous v) (ht : 0 ≤ t) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      flowPair v t (fun y => (-1) * cutUp m ψ y + cutUp n ψ y)
        (fun y => (-1) * cutUp m ψ y + cutUp n ψ y) < ε := by
  intro ε hε
  have h1 := tendsto_flowPair_cutUp hψ h hv ht
  set L := flowPair v t ψ ψ with hL
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |flowPair v t (cutUp m ψ) (cutUp n ψ) - L| < ε / 4 := by
    have h2 := (Metric.tendsto_nhds.1 h1) (ε / 4) (by positivity)
    rw [prod_atTop_atTop_eq, eventually_atTop] at h2
    obtain ⟨⟨a, b⟩, hab⟩ := h2
    refine ⟨max a b, fun m hm n hn => ?_⟩
    have := hab (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
    rwa [Real.dist_eq] at this
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [flowPair_quad (h.cutUp m hψ) (h.cutUp n hψ) hv ht (-1)]
  have a := abs_lt.1 (hN m hm m hm)
  have b := abs_lt.1 (hN m hm n hn)
  have c := abs_lt.1 (hN n hn n hn)
  nlinarith [a.1, a.2, b.1, b.2, c.1, c.2]

end IGBlueprint.PrintedIV.R4A
