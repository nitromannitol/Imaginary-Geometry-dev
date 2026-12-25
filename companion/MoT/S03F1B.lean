import MoT.S03F1A
import MoT.SrfLaws

/-!
# F1, part B: joint laws

`Gau S K P h`: the pairings with tests in the subspace `S` are centered Gaussian with covariance `K`.
Both `IsFree` (neutral tests) and `IsGauss` (all tests) are of this form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

/-- The tests of mass zero. -/
def neutral (U : Window) : Submodule ℝ (Test U) where
  carrier := {φ | ∫ z, φ z = 0}
  add_mem' {φ ψ} h h' := by
    show ∫ z, (φ z + ψ z) = 0
    rw [integral_add (integrable_test φ) (integrable_test ψ), h, h', add_zero]
  zero_mem' := by show ∫ _, (0 : ℝ) = 0; simp
  smul_mem' c φ h := by
    show ∫ z, c * φ z = 0
    rw [integral_const_mul, h, mul_zero]

theorem mem_neutral {φ : Test U} : φ ∈ neutral U ↔ ∫ z, φ z = 0 := Iff.rfl

/-- Gaussian pairings on a subspace of tests. -/
structure Gau (S : Submodule ℝ (Test U)) (K : ℂ → ℂ → ℝ) (P : Measure Ω) (h : Ω → Fld U) : Prop where
  prob : IsProbabilityMeasure P
  meas : AEMeasurable h P
  char : ∀ φ ∈ S, ∫ ω, cis (h ω φ) ∂P = charGaussian 0 (pair K φ φ)

theorem isFree_iff_gau {h : Ω → Fld U} : IsFree U K P h ↔ Gau (neutral U) K P h :=
  ⟨fun H => ⟨H.prob, H.meas, H.char⟩, fun H => ⟨H.prob, H.meas, H.char⟩⟩

theorem isGauss_iff_gau {h : Ω → Fld U} : IsGauss U K P h ↔ Gau ⊤ K P h :=
  ⟨fun H => ⟨H.prob, H.meas, fun φ _ => H.char φ⟩, fun H => ⟨H.prob, H.meas, fun φ => H.char φ trivial⟩⟩

theorem measurable_eval (φ : Test U) : Measurable fun h : Fld U => h φ :=
  Lib.N2_3R.measurable_fld_iff.1 measurable_id φ

section
variable {S : Submodule ℝ (Test U)} {h : Ω → Fld U}

theorem Gau.aem (H : Gau S K P h) (φ : Test U) : AEMeasurable (fun ω => h ω φ) P :=
  (measurable_eval φ).comp_aemeasurable H.meas

theorem Gau.law (H : Gau S K P h) (hK : Ker U K) {φ : Test U} (hφ : φ ∈ S) :
    0 ≤ pair K φ φ ∧ P.map (fun ω => h ω φ) = gaussianReal 0 (pair K φ φ).toNNReal := by
  have := H.prob
  refine law_of_char (H.aem φ) fun t => ?_
  have h1 := H.char (t • φ) (S.smul_mem t hφ)
  rw [pair_smul_smul hK] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_smul, smul_eq_mul]

theorem Gau.memLp (H : Gau S K P h) (hK : Ker U K) {φ : Test U} (hφ : φ ∈ S) :
    MemLp (fun ω => h ω φ) 2 P :=
  (moments_of_law (H.aem φ) (H.law hK hφ).1 (H.law hK hφ).2).1

theorem Gau.mean (H : Gau S K P h) (hK : Ker U K) {φ : Test U} (hφ : φ ∈ S) :
    ∫ ω, h ω φ ∂P = 0 :=
  (moments_of_law (H.aem φ) (H.law hK hφ).1 (H.law hK hφ).2).2.1

theorem Gau.sq (H : Gau S K P h) (hK : Ker U K) {φ : Test U} (hφ : φ ∈ S) :
    ∫ ω, h ω φ ^ 2 ∂P = pair K φ φ :=
  (moments_of_law (H.aem φ) (H.law hK hφ).1 (H.law hK hφ).2).2.2

theorem Gau.mul (H : Gau S K P h) (hK : Ker U K) {φ ψ : Test U} (hφ : φ ∈ S) (hψ : ψ ∈ S) :
    ∫ ω, h ω φ * h ω ψ ∂P = pair K φ ψ := by
  have h1 := H.sq hK (S.add_mem hφ hψ)
  rw [pair_add_add hK, ← H.sq hK hφ, ← H.sq hK hψ] at h1
  have m1 := H.memLp hK hφ
  have m2 := H.memLp hK hψ
  have i12 : Integrable (fun ω => h ω φ * h ω ψ) P := m1.integrable_mul m2
  have h2 : ∫ ω, h ω (φ + ψ) ^ 2 ∂P =
      ∫ ω, h ω φ ^ 2 ∂P + 2 * ∫ ω, h ω φ * h ω ψ ∂P + ∫ ω, h ω ψ ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_add m1.integrable_sq (i12.const_mul 2),
      ← integral_add (f := fun ω => h ω φ ^ 2 + 2 * (h ω φ * h ω ψ))
        (m1.integrable_sq.add (i12.const_mul 2)) m2.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [map_add]; ring
  linarith

theorem Gau.cov (H : Gau S K P h) (hK : Ker U K) {φ ψ : Test U} (hφ : φ ∈ S) (hψ : ψ ∈ S) :
    cov[fun ω => h ω φ, fun ω => h ω ψ; P] = pair K φ ψ := by
  have := H.prob
  rw [covariance_eq_sub (H.memLp hK hφ) (H.memLp hK hψ), H.mean hK hφ, zero_mul, sub_zero]
  exact H.mul hK hφ hψ

/-- The pairings are a Gaussian process. -/
theorem Gau.gaussian (H : Gau S K P h) (hK : Ker U K) :
    IsGaussianProcess (fun (φ : S) (ω : Ω) => h ω φ.1) P := by
  have := H.prob
  have key : ∀ I : Finset S, AEMeasurable (fun ω => I.restrict fun φ : S => h ω φ.1) P :=
    fun I => aemeasurable_pi_iff.2 fun i => H.aem i.1.1
  refine ⟨fun I => ⟨key I, ?_⟩⟩
  have hm : AEMeasurable (fun ω => I.restrict fun φ : S => h ω φ.1) P := key I
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  let χ : S := ∑ i : I, L (Pi.single i 1) • i.1
  refine ⟨0, (pair K χ.1 χ.1).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm,
    ← (H.law hK χ.2).2]
  congr 1
  funext ω
  show L (I.restrict fun φ : S => h ω φ.1) = h ω χ.1
  have hχ : χ.1 = ∑ i : I, L (Pi.single i 1) • i.1.1 := by
    simp only [χ, Submodule.coe_sum, Submodule.coe_smul]
  rw [hχ, map_sum]
  have e := pi_eq_sum_univ' (I.restrict fun φ : S => h ω φ.1)
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

end

/-! ## Laws -/

/-- `IsGauss` is `IsGaussField` for the law. -/
theorem isGauss_iff_law {h : Ω → Fld U} [IsProbabilityMeasure P] (hm : AEMeasurable h P) :
    IsGauss U K P h ↔ IsGaussField U K (P.map h) := by
  have e (φ : Test U) : ∫ g, cis (g φ) ∂(P.map h) = ∫ ω, cis (h ω φ) ∂P :=
    integral_map hm (continuous_cis.measurable.comp (measurable_eval φ)).aestronglyMeasurable
  refine ⟨fun H => ⟨inferInstance, fun φ => ?_⟩, fun H => ⟨inferInstance, hm, fun φ => ?_⟩⟩
  · rw [e, H.char φ]; rfl
  · rw [← e, H.2 φ]; rfl

theorem isGauss_id {μ : Measure (Fld U)} : IsGauss U K μ id ↔ IsGaussField U K μ :=
  ⟨fun H => ⟨H.prob, H.char⟩, fun H => ⟨H.1, aemeasurable_id, H.2⟩⟩

/-- A law on fields is given by its characters. -/
theorem fld_law_ext {μ ν : Measure (Fld U)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : Test U, ∫ g, cis (g φ) ∂μ = ∫ g, cis (g φ) ∂ν) : μ = ν := by
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  have e : ∀ u : ℝ, Complex.exp (Complex.I * (u : ℂ)) = cis u := fun u => by rw [cis_eq, mul_comm]
  simp only [e]
  exact h _

/-- The Gaussian field with a given covariance has one law, that of `gaussField`. -/
theorem IsGauss.map_eq {h : Ω → Fld U} (H : IsGauss U K P h) : P.map h = gaussField U K := by
  have := H.prob
  have h1 := (isGauss_iff_law H.meas).1 H
  have hex : ∃ P, IsGaussField U K P := ⟨_, h1⟩
  have h2 : IsGaussField U K (gaussField U K) := by
    unfold gaussField; rw [dite_eq_left hex]; exact hex.choose_spec
  refine fld_law_ext fun φ => ?_
  rw [h1.2 φ, h2.2 φ]

theorem isGaussField_of_exists {h : Ω → Fld U} (H : IsGauss U K P h) :
    IsGaussField U K (gaussField U K) := by
  have := H.prob
  rw [← H.map_eq]; exact (isGauss_iff_law H.meas).1 H

/-! ## Adding a constant -/

theorem shift_eval (g : Fld U) (c : ℝ) (φ : Test U) : shift g c φ = g φ + c * ∫ z, φ z :=
  Lib.N25_2Pin.shift_apply g c φ

theorem aemeasurable_shift {h : Ω → Fld U} {X : Ω → ℝ} (hh : AEMeasurable h P)
    (hX : AEMeasurable X P) : AEMeasurable (fun ω => shift (h ω) (X ω)) P := by
  have hm : Measurable fun p : Fld U × ℝ => shift p.1 p.2 := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [shift_eval]
    exact ((measurable_eval φ).comp measurable_fst).add (measurable_snd.mul_const _)
  exact hm.comp_aemeasurable (hh.prodMk hX)

/-- Being free does not see the constant. -/
theorem IsFree.shift {h : Ω → Fld U} (H : IsFree U K P h) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsFree U K P fun ω => shift (h ω) (X ω) := by
  refine ⟨H.prob, aemeasurable_shift H.meas hX, fun φ hφ => ?_⟩
  simp only [shift_eval, hφ, mul_zero, add_zero]
  exact H.char φ hφ

end MoT.S03F1
