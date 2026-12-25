import MoT.S10BrE
import MoT.S10BrF
import MoT.S03F1C

/-!
# S10, bridge, part G: the sample of a free field is a free field of the zipper library

`smp_free`: `ω ↦ smp (G ω)` satisfies `QuantumZipper.IsFreeGFFModConstH` if `G` is free on `ℍ`
(`S03F1.IsFree hWin kerH`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov kernelCov2 FieldSample)
open MoT.S03F1 (kerH pair IsFree neutral Gau isFree_iff_gau ker_kerH form form_apply mem_neutral)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The admissible measures, as an index type. -/
abbrev AdM := {μ : Measure ℂ // IsAdmissibleH μ}

/-- The energy form on finite combinations of admissible measures. -/
def bK : LinearMap.BilinForm ℝ (AdM →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun μ : AdM => Finsupp.linearCombination ℝ fun ν : AdM =>
    kernelCov neumannH μ.1 ν.1

/-- The total mass. -/
def mss : (AdM →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun μ : AdM => (μ.1 univ).toReal

/-- The values of a sample at finite combinations. -/
def val (x : FieldSample) : (AdM →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun μ : AdM => x μ.1

/-- The `n`-th smooth average of a combination. -/
def apx (n : ℕ) : (AdM →₀ ℝ) →ₗ[ℝ] HTest := Finsupp.linearCombination ℝ fun μ : AdM => molT μ.1 (ep μ.1 n)

theorem bK_apply (c d : AdM →₀ ℝ) :
    bK c d = ∑ μ ∈ c.support, c μ * ∑ ν ∈ d.support, d ν * kernelCov neumannH μ.1 ν.1 := by
  simp [bK, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]

theorem bK_symm (c d : AdM →₀ ℝ) : bK c d = bK d c := by
  rw [bK_apply, bK_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [QuantumZipper.CoordChange.kernelCov_comm_of_admissible μ.2 ν.2]; ring

theorem apx_mass (n : ℕ) (c : AdM →₀ ℝ) : ∫ z, apx n c z = mss c := by
  let I : HTest →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ z, φ z
      map_add' := fun φ ψ => integral_add (S03F1.integrable_test φ) (S03F1.integrable_test ψ)
      map_smul' := fun a φ => integral_const_mul a _ }
  have h : ∀ φ : HTest, I φ = ∫ z, φ z := fun _ => rfl
  rw [← h, apx, mss, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, h, integral_molT μ.2 ((ep_spec μ.2).1 n).1]

theorem apx_pair (n : ℕ) (c : AdM →₀ ℝ) : pair kerH (apx n c) (apx n c) =
    ∑ μ ∈ c.support, c μ * ∑ ν ∈ c.support,
      c ν * kernelCov neumannH (mol μ.1 (ep μ.1 n)) (mol ν.1 (ep ν.1 n)) := by
  rw [← form_apply (ker_kerH hWin), apx, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [form_apply, pair_mol μ.2 ν.2 ((ep_spec μ.2).1 n).1 ((ep_spec ν.2).1 n).1]
  try ring

theorem tendsto_ep {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    Tendsto (fun n => (ep μ n, ep ν n)) atTop sq0 := by
  unfold sq0
  refine tendsto_nhdsWithin_iff.2 ⟨(ep_spec hμ).2.1.prodMk_nhds (ep_spec hν).2.1, ?_⟩
  exact Eventually.of_forall fun n => ⟨⟨((ep_spec hμ).1 n).1.le, ((ep_spec hμ).1 n).2⟩,
    ⟨((ep_spec hν).1 n).1.le, ((ep_spec hν).1 n).2⟩⟩

theorem tendsto_apx_pair (c : AdM →₀ ℝ) :
    Tendsto (fun n => pair kerH (apx n c) (apx n c)) atTop (𝓝 (bK c c)) := by
  have h : ∀ μ ν : AdM, Tendsto (fun n => kernelCov neumannH (mol μ.1 (ep μ.1 n)) (mol ν.1 (ep ν.1 n)))
      atTop (𝓝 (kernelCov neumannH μ.1 ν.1)) := fun μ ν => by
    have h1 := (tendsto_cov μ.2 ν.2).comp (tendsto_ep μ.2 ν.2)
    exact h1
  have e : (fun n => pair kerH (apx n c) (apx n c)) = fun n => ∑ μ ∈ c.support, c μ * ∑ ν ∈ c.support,
      c ν * kernelCov neumannH (mol μ.1 (ep μ.1 n)) (mol ν.1 (ep ν.1 n)) := funext fun n => apx_pair n c
  rw [e, bK_apply]
  exact tendsto_finsetSum _ fun μ _ => (tendsto_finsetSum _ fun ν _ => (h μ ν).const_mul _).const_mul _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- Almost sure convergence of the smooth averages. -/
theorem ae_tendsto_smp (hG : IsFree hWin kerH P G) {μ : Measure ℂ} (hμ : IsAdmissibleH μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => G ω (molT μ (ep μ n))) atTop (𝓝 (smp (G ω) μ)) := by
  have := hG.prob
  have hK := ker_kerH hWin
  have H := isFree_iff_gau.1 hG
  obtain ⟨h1, -, h3⟩ := ep_spec hμ
  set D : ℕ → HTest := fun n => molT μ (ep μ n) - molT μ (ep μ (n + 1)) with hD
  have hn : ∀ n, D n ∈ neutral hWin := fun n => by
    rw [mem_neutral]
    show ∫ z, (molT μ (ep μ n) z - molT μ (ep μ (n + 1)) z) = 0
    rw [integral_sub (S03F1.integrable_test _) (S03F1.integrable_test _), integral_molT hμ (h1 _).1,
      integral_molT hμ (h1 _).1, sub_self]
  have hs := ae_summable_of_sq (P := P) (D := fun n ω => G ω (D n)) (fun n => H.memLp hK (hn n)) fun n => by
    rw [H.sq hK (hn n), S03F1.pair_sub_sub hK, pair_mol hμ hμ (h1 _).1 (h1 _).1,
      pair_mol hμ hμ (h1 _).1 (h1 _).1, pair_mol hμ hμ (h1 _).1 (h1 _).1]
    exact (le_abs_self _).trans (h3 n)
  filter_upwards [hs] with ω hω
  refine tendsto_nhds_limUnder ?_
  obtain ⟨S, hS⟩ := hω
  refine ⟨G ω (molT μ (ep μ 0)) - S, ?_⟩
  have h4 := (hS.tendsto_sum_nat).const_sub (G ω (molT μ (ep μ 0)))
  refine h4.congr fun n => ?_
  have h5 : ∑ i ∈ Finset.range n, G ω (D i) = G ω (molT μ (ep μ 0)) - G ω (molT μ (ep μ n)) := by
    rw [← Finset.sum_range_sub' (fun i => G ω (molT μ (ep μ i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD, map_sub]
  rw [h5]; ring

theorem ae_tendsto_val (hG : IsFree hWin kerH P G) (c : AdM →₀ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => G ω (apx n c)) atTop (𝓝 (val (smp (G ω)) c)) := by
  have h : ∀ᵐ ω ∂P, ∀ μ ∈ c.support,
      Tendsto (fun n => G ω (molT μ.1 (ep μ.1 n))) atTop (𝓝 (smp (G ω) μ.1)) :=
    (Finset.eventually_all _).2 fun μ _ => ae_tendsto_smp hG μ.2
  filter_upwards [h] with ω hω
  simp only [apx, val, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact tendsto_finsetSum _ fun μ hμ => (hω μ hμ).const_smul _

/-- The combinations of total mass zero. -/
def neu : Submodule ℝ (AdM →₀ ℝ) := LinearMap.ker mss

theorem gauL_smp (hG : IsFree hWin kerH P G) :
    GauL neu bK P (fun ω => val (smp (G ω))) := by
  have := hG.prob
  have H := isFree_iff_gau.1 hG
  have hm : ∀ c, AEMeasurable (fun ω => val (smp (G ω)) c) P := fun c => by
    simp only [val, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.aemeasurable_fun_sum _ fun μ _ =>
      ((measurable_smp μ.1).comp_aemeasurable hG.meas).const_mul _
  refine ⟨hG.prob, hm, bK_symm, fun c hc => ?_⟩
  refine char_lim (fun n => H.aem (apx n c)) (fun n => ?_) (tendsto_apx_pair c) (ae_tendsto_val hG c)
  refine H.char _ ?_
  rw [mem_neutral, apx_mass]
  exact LinearMap.mem_ker.1 hc

end MoT.S10
