import IGBlueprint.Lib.N76_1FinRefl
import MoT.S10BrD
import MoT.S03F1B

/-!
# S10, bridge, part E: the sample of a distribution, and almost sure convergence

`smp h : FieldSample` is the value of the distribution `h : HField` at the measure `μ`: the limit of
`h (molT μ ε)` along a sequence `ε = ep μ n → 0` which depends only on `μ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov FieldSample)
open MoT.S03F1 (kerH pair IsFree neutral Gau isFree_iff_gau)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The measure `φ dz`. -/
def dens (φ : ℂ → ℝ) : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (φ z)

/-- For tests `φ, ψ ≥ 0` the two energies agree. -/
theorem pair_eq_cov {φ ψ : ℂ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (h1 : ∀ z, 0 ≤ φ z)
    (h2 : ∀ z, 0 ≤ ψ z) : pair kerH φ ψ = kernelCov neumannH (dens φ) (dens ψ) := by
  have e1 : dens φ = volume.withDensity fun z => ((φ z).toNNReal : ℝ≥0∞) := rfl
  have e2 : dens ψ = volume.withDensity fun z => ((ψ z).toNNReal : ℝ≥0∞) := rfl
  unfold pair kernelCov
  rw [e1, integral_withDensity_eq_integral_smul hφ.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [e2, integral_withDensity_eq_integral_smul hψ.real_toNNReal, NNReal.smul_def, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h1 z), Real.coe_toNNReal _ (h2 w)]
  show kerH z w * φ z * ψ w = φ z * (ψ w * neumannH z w)
  have : kerH z w = neumannH z w := rfl
  rw [this]; ring

variable {μ ν : Measure ℂ}

theorem molT_nonneg (hμ : IsAdmissibleH μ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 ≤ molT μ ε z := by
  rw [molT_coe hμ hε]; exact molD_nonneg z

theorem dens_molT (hμ : IsAdmissibleH μ) {ε : ℝ} (hε : 0 < ε) : dens (molT μ ε) = mol μ ε :=
  withDensity_molT hμ hε

theorem pair_mol (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    pair kerH (molT μ ε) (molT ν ε') = kernelCov neumannH (mol μ ε) (mol ν ε') := by
  rw [pair_eq_cov (molT μ ε).continuous.measurable (molT ν ε').continuous.measurable
    (molT_nonneg hμ hε) (molT_nonneg hν hε'), dens_molT hμ hε, dens_molT hν hε']

/-- The energy of the difference of two averages. -/
def enD (μ : Measure ℂ) (p : ℝ × ℝ) : ℝ :=
  kernelCov neumannH (mol μ p.1) (mol μ p.1) - 2 * kernelCov neumannH (mol μ p.1) (mol μ p.2) +
    kernelCov neumannH (mol μ p.2) (mol μ p.2)

theorem tendsto_sq0_diag {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) (h0 : f (0, 0) = (0, 0))
    (hm : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ Icc (0 : ℝ) 1 → f p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    Tendsto f sq0 sq0 := by
  unfold sq0
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (hf.tendsto (0, 0)).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    rwa [h0] at this
  · filter_upwards [sq0_mem] with p hp using hm p hp.1 hp.2

theorem tendsto_enD (hμ : IsAdmissibleH μ) : Tendsto (enD μ) sq0 (𝓝 0) := by
  have h := tendsto_cov hμ hμ
  have h1 := h.comp (tendsto_sq0_diag (f := fun p => (p.1, p.1)) (by fun_prop) rfl fun p a b => ⟨a, a⟩)
  have h2 := h.comp (tendsto_sq0_diag (f := fun p => (p.2, p.2)) (by fun_prop) rfl fun p a b => ⟨b, b⟩)
  have h3 := (h1.sub (h.const_mul 2)).add h2
  have e : kernelCov neumannH μ μ - 2 * kernelCov neumannH μ μ + kernelCov neumannH μ μ = 0 := by ring
  rw [e] at h3
  exact h3

theorem exists_ep (hμ : IsAdmissibleH μ) : ∃ e : ℕ → ℝ, (∀ n, 0 < e n ∧ e n ≤ 1) ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ n, |enD μ (e n, e (n + 1))| ≤ (1 / 4 : ℝ) ^ n := by
  have hd : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ∈ Ioo 0 δ → b ∈ Ioo 0 δ →
      |enD μ (a, b)| ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    have h := (tendsto_enD hμ).eventually (Metric.closedBall_mem_nhds 0 (by positivity : (0 : ℝ) < (1 / 4) ^ n))
    rw [sq0] at h
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 h
    refine ⟨min δ 1, lt_min hδ one_pos, fun a b ha hb => ?_⟩
    have hmem := hs (a := (a, b)) ⟨?_, ⟨⟨ha.1.le, (ha.2.trans_le (min_le_right _ _)).le⟩,
      ⟨hb.1.le, (hb.2.trans_le (min_le_right _ _)).le⟩⟩⟩
    · have hmem' : enD μ (a, b) ∈ Metric.closedBall (0 : ℝ) ((1 / 4) ^ n) := hmem
      rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem'
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos ha.1, abs_of_pos hb.1]
      exact ⟨ha.2.trans_le (min_le_left _ _), hb.2.trans_le (min_le_left _ _)⟩
  choose δ hδ hδ' using hd
  let e : ℕ → ℝ := fun n => (min 1 ((Finset.range (n + 1)).inf' ⟨0, by simp⟩ δ)) / (n + 2)
  have hinf : ∀ n, 0 < (Finset.range (n + 1)).inf' ⟨0, by simp⟩ δ := fun n =>
    (Finset.lt_inf'_iff _).2 fun i _ => hδ i
  have hpos : ∀ n, 0 < e n := fun n => by
    have := hinf n
    positivity
  have hle : ∀ n, e n ≤ 1 / (n + 2 : ℝ) := fun n => by
    show _ / _ ≤ _
    gcongr
    exact min_le_left _ _
  have hlt : ∀ n k, k ≤ n → e n < δ k := fun n k hk => by
    have h1 : (Finset.range (n + 1)).inf' ⟨0, by simp⟩ δ ≤ δ k :=
      Finset.inf'_le _ (Finset.mem_range.2 (by omega))
    have h2 : min 1 ((Finset.range (n + 1)).inf' ⟨0, by simp⟩ δ) ≤ δ k := (min_le_right _ _).trans h1
    have h3 : (1 : ℝ) < n + 2 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    show _ / _ < _
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [hδ k]
  refine ⟨e, fun n => ⟨hpos n, (hle n).trans ?_⟩, ?_, fun n => ?_⟩
  · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  · refine squeeze_zero (fun n => (hpos n).le) hle ?_
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    push_cast; ring_nf
  · exact hδ' n _ _ ⟨hpos _, hlt _ _ le_rfl⟩ ⟨hpos _, hlt _ _ (Nat.le_succ n)⟩

open Classical in
/-- The scales along which the value at `μ` is read. -/
def ep (μ : Measure ℂ) : ℕ → ℝ := if h : IsAdmissibleH μ then (exists_ep h).choose else fun _ => 1

theorem ep_spec (hμ : IsAdmissibleH μ) : (∀ n, 0 < ep μ n ∧ ep μ n ≤ 1) ∧
    Tendsto (ep μ) atTop (𝓝 0) ∧ ∀ n, |enD μ (ep μ n, ep μ (n + 1))| ≤ (1 / 4 : ℝ) ^ n := by
  unfold ep
  rw [dite_eq_left hμ]
  exact (exists_ep hμ).choose_spec

/-- **The sample of a distribution**: its values at measures, as limits along smooth averages. -/
def smp (h : HField) : FieldSample := fun μ => limUnder atTop fun n => h (molT μ (ep μ n))

theorem measurable_smp (μ : Measure ℂ) : Measurable fun h : HField => smp h μ :=
  (StronglyMeasurable.limUnder fun _ => (S03F1.measurable_eval _).stronglyMeasurable).measurable

end MoT.S10
