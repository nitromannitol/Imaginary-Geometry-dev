import MoT.S03F1A

/-!
# S10, bridge, part F: Gaussian linear families

`GauL N B P T`: the variables `T ω c`, `c` in a subspace `N`, linear in `c`, have the characters of a centered
Gaussian family with the covariance form `B`. Then they are a Gaussian process, centered, with covariance `B`.
(The proof is that of `S03F1.Gau`, there for the pairings of a field with tests.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (law_of_char moments_of_law cis_eq charGaussian_zero continuous_cis norm_cis)
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : Type*} [AddCommGroup V] [Module ℝ V]

structure GauL (N : Submodule ℝ V) (B : LinearMap.BilinForm ℝ V) (P : Measure Ω) (T : Ω → V →ₗ[ℝ] ℝ) :
    Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ c, AEMeasurable (fun ω => T ω c) P
  symm : ∀ c d, B c d = B d c
  char : ∀ c ∈ N, ∫ ω, cis (T ω c) ∂P = charGaussian 0 (B c c)

section
variable {N : Submodule ℝ V} {B : LinearMap.BilinForm ℝ V} {T : Ω → V →ₗ[ℝ] ℝ}

theorem GauL.law (H : GauL N B P T) {c : V} (hc : c ∈ N) :
    0 ≤ B c c ∧ P.map (fun ω => T ω c) = gaussianReal 0 (B c c).toNNReal := by
  have := H.prob
  refine law_of_char (H.meas c) fun t => ?_
  have h1 := H.char (t • c) (N.smul_mem t hc)
  have h2 : B (t • c) (t • c) = t ^ 2 * B c c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  rw [h2] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_smul, smul_eq_mul]

theorem GauL.memLp (H : GauL N B P T) {c : V} (hc : c ∈ N) : MemLp (fun ω => T ω c) 2 P :=
  (moments_of_law (H.meas c) (H.law hc).1 (H.law hc).2).1

theorem GauL.mean (H : GauL N B P T) {c : V} (hc : c ∈ N) : ∫ ω, T ω c ∂P = 0 :=
  (moments_of_law (H.meas c) (H.law hc).1 (H.law hc).2).2.1

theorem GauL.sq (H : GauL N B P T) {c : V} (hc : c ∈ N) : ∫ ω, T ω c ^ 2 ∂P = B c c :=
  (moments_of_law (H.meas c) (H.law hc).1 (H.law hc).2).2.2

theorem GauL.mul (H : GauL N B P T) {c d : V} (hc : c ∈ N) (hd : d ∈ N) :
    ∫ ω, T ω c * T ω d ∂P = B c d := by
  have h1 := H.sq (N.add_mem hc hd)
  have h0 : B (c + d) (c + d) = B c c + 2 * B c d + B d d := by
    have := H.symm d c
    simp only [map_add, LinearMap.add_apply]; linarith
  rw [h0, ← H.sq hc, ← H.sq hd] at h1
  have m1 := H.memLp hc
  have m2 := H.memLp hd
  have i12 : Integrable (fun ω => T ω c * T ω d) P := m1.integrable_mul m2
  have h2 : ∫ ω, T ω (c + d) ^ 2 ∂P =
      ∫ ω, T ω c ^ 2 ∂P + 2 * ∫ ω, T ω c * T ω d ∂P + ∫ ω, T ω d ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add m1.integrable_sq (i12.const_mul 2),
      ← integral_add (f := fun ω => T ω c ^ 2 + 2 * (T ω c * T ω d))
        (m1.integrable_sq.add (i12.const_mul 2)) m2.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_add]; ring
  linarith

theorem GauL.cov (H : GauL N B P T) {c d : V} (hc : c ∈ N) (hd : d ∈ N) :
    cov[fun ω => T ω c, fun ω => T ω d; P] = B c d := by
  have := H.prob
  rw [covariance_eq_sub (H.memLp hc) (H.memLp hd), H.mean hc, zero_mul, sub_zero]
  exact H.mul hc hd

/-- A family of members of a Gaussian linear family is a Gaussian process. -/
theorem GauL.gaussian (H : GauL N B P T) {ι : Type*} (f : ι → V) (hf : ∀ i, f i ∈ N) :
    IsGaussianProcess (fun (i : ι) (ω : Ω) => T ω (f i)) P := by
  classical
  have := H.prob
  have key : ∀ I : Finset ι, AEMeasurable (fun ω => I.restrict fun i : ι => T ω (f i)) P :=
    fun I => aemeasurable_pi_iff.2 fun i => H.meas _
  refine ⟨fun I => ⟨key I, ?_⟩⟩
  have hm : AEMeasurable (fun ω => I.restrict fun i : ι => T ω (f i)) P := key I
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  let χ : V := ∑ i : I, L (Pi.single i 1) • f i.1
  have hχN : χ ∈ N := N.sum_mem fun i _ => N.smul_mem _ (hf _)
  refine ⟨0, (B χ χ).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm,
    ← (H.law hχN).2]
  congr 1
  funext ω
  show L (I.restrict fun i : ι => T ω (f i)) = T ω χ
  have e := pi_eq_sum_univ' (I.restrict fun i : ι => T ω (f i))
  conv_lhs => rw [e]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- Members of variance zero vanish. -/
theorem GauL.ae_zero (H : GauL N B P T) {c : V} (hc : c ∈ N) (h0 : B c c = 0) :
    ∀ᵐ ω ∂P, T ω c = 0 := by
  have h1 := H.sq hc
  rw [h0] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (H.memLp hc).integrable_sq).1 h1
  filter_upwards [h2] with ω hω
  simpa using hω

end

/-- Characters of an almost sure limit of Gaussian variables. -/
theorem char_lim [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {W : ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hc : ∀ n, ∫ ω, cis (Z n ω) ∂P = charGaussian 0 (v n))
    (hv : Tendsto v atTop (𝓝 W)) (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) :
    ∫ ω, cis (Y ω) ∂P = charGaussian 0 W := by
  have h1 : Tendsto (fun n => ∫ ω, cis (Z n ω) ∂P) atTop (𝓝 (∫ ω, cis (Y ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (continuous_cis.measurable.comp_aemeasurable (hZ n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => (norm_cis _).le) ?_
    filter_upwards [hl] with ω hω using (continuous_cis.tendsto _).comp hω
  have h2 : Tendsto (fun n => charGaussian 0 (v n)) atTop (𝓝 (charGaussian 0 W)) := by
    simp only [charGaussian_zero]
    have hcont : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) / 2) := by fun_prop
    exact (hcont.tendsto W).comp hv
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hc n).symm)

/-- Increments with `∫ D_n² ≤ 4^{-n}` are almost surely summable. -/
theorem ae_summable_of_sq [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 P)
    (hs : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ n) : ∀ᵐ ω ∂P, Summable fun n => D n ω := by
  have h1 : ∀ n, ∫⁻ ω, ‖D n ω‖ₑ ∂P ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
    intro n
    have hi : Integrable (D n) P := (hD n).integrable (by norm_num)
    have ha : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, ‖D n ω‖ ∂P ≤ ∫ ω, ((1 / 2 : ℝ) ^ n + 2 ^ n * D n ω ^ 2) ∂P := by
          refine integral_mono hi.norm ((integrable_const _).add ((hD n).integrable_sq.const_mul _))
            fun ω => ?_
          have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
          have h3 : 0 ≤ (2 : ℝ) ^ n * (|D n ω| - (1 / 2) ^ n) ^ 2 := by positivity
          have h4 : 0 ≤ (2 : ℝ) ^ n * D n ω ^ 2 := by positivity
          simp only [Real.norm_eq_abs]
          have h5 : (2 : ℝ) ^ n * (|D n ω| - (1 / 2) ^ n) ^ 2 =
              2 ^ n * D n ω ^ 2 - 2 * ((1 / 2 : ℝ) ^ n * 2 ^ n) * |D n ω| +
                ((1 / 2 : ℝ) ^ n * 2 ^ n) * (1 / 2) ^ n := by
            rw [← sq_abs (D n ω)]; ring
          rw [h5, h2] at h3
          have := abs_nonneg (D n ω)
          linarith
      _ = (1 / 2 : ℝ) ^ n + 2 ^ n * ∫ ω, D n ω ^ 2 ∂P := by
          rw [integral_add (integrable_const _) ((hD n).integrable_sq.const_mul _), integral_const_mul]
          simp
      _ ≤ (1 / 2 : ℝ) ^ n + 2 ^ n * (1 / 4 : ℝ) ^ n := by gcongr; exact hs n
      _ = 2 * (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num; ring
  have h2 : ∫⁻ ω, ∑' n, ‖D n ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum fun n => (hD n).1.enorm]
    refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
    have hsum : Summable fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum fun n => (hD n).1.enorm) h2.ne] with ω hω
  refine Summable.of_norm ?_
  have h3 := ENNReal.summable_toReal hω.ne
  simpa using h3

end MoT.S10
