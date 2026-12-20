import IGBlueprint.Lib.N25_5BankKernelMoment
import InteractingSLE.GFF.PushforwardMeas
import IGBlueprint.Lib.N30_2CountableCutoffs

/-! A countable family of physical compact test spaces is enough for
pathwise residual moment bounds, even when the compact support of a
subsequent chart test depends on the observed chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal Distributions
open IGBlueprint LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N25_5BankDenseMoment

/-- Compact rational support indices contained in the original ambient
window, independent of the random observation. -/
def SupportIdx (U : Window) := {s : Finset (ℚ × ℚ × ℚ) // closure (ratUnion s : Set ℂ) ⊆ points U}

instance (U : Window) : Countable (SupportIdx U) := by unfold SupportIdx; infer_instance

def supportK {U : Window} (s : SupportIdx U) : Compacts ℂ :=
  ⟨closure (ratUnion s.1 : Set ℂ),N30_2CountableCutoffs.isCompact_closure_ratUnion s.1⟩

def supportSeq {U : Window} (s : SupportIdx U) : ℕ → 𝓓^{⊤}_{supportK s}(ℂ,ℝ) :=
  Classical.choose (exists_dense_seq _)

theorem dense_supportSeq {U : Window} (s : SupportIdx U) : DenseRange (supportSeq s) :=
  Classical.choose_spec (exists_dense_seq _)

def supportTest {U : Window} (s : SupportIdx U) (n : ℕ) : Test U :=
  TestFunction.ofSupportedIn s.2 (supportSeq s n)

/-- Every compact support in an arbitrarily chosen open subwindow is
contained in a member of the fixed countable family, still lying inside
that subwindow. -/
theorem exists_supportIdx {U : Window} {K O : Set ℂ} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOU : O ⊆ points U) :
    ∃ s : SupportIdx U, K ⊆ supportK s ∧ (supportK s : Set ℂ) ⊆ O := by
  obtain ⟨s,hs,hsO⟩ := N30_2CountableCutoffs.exists_ratNeighborhood hK hO hKO
  exact ⟨⟨s,hsO.trans hOU⟩,hs.trans subset_closure,hsO⟩

/-- For a measure on distributions, the second moment pairing is lower
semicontinuous along fixed compact test approximations. A continuous
bound on a dense countable family thus bounds every test in that space. -/
theorem lintegral_sq_le_of_dense {U : Window} (s : SupportIdx U) (μ : Measure (Fld U))
    {C : 𝓓^{⊤}_{supportK s}(ℂ,ℝ) → ℝ} (hC : Continuous C)
    (h : ∀ n, (∫⁻ T, ENNReal.ofReal ((T (supportTest s n))^2) ∂μ) ≤
      ENNReal.ofReal (C (supportSeq s n))) (φ : 𝓓^{⊤}_{supportK s}(ℂ,ℝ)) :
    (∫⁻ T, ENNReal.ofReal ((T (TestFunction.ofSupportedIn s.2 φ))^2) ∂μ) ≤ ENNReal.ofReal (C φ) := by
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.1 (dense_supportSeq s φ)
  choose k hk using hf
  have hseq : Tendsto (fun n => supportSeq s (k n)) atTop (𝓝 φ) := by
    simpa only [hk] using hlim
  let F (n : ℕ) (T : Fld U) := ENNReal.ofReal ((T (supportTest s (k n)))^2)
  have hF (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply _).pow_const 2)
  have hT (T : Fld U) : Tendsto (fun n => F n T) atTop
      (𝓝 (ENNReal.ofReal ((T (TestFunction.ofSupportedIn s.2 φ))^2))) := by
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((((T.continuous.comp (TestFunction.ofSupportedInCLM ℝ s.2).continuous).tendsto _).comp hseq).pow 2)
  have hbound : Tendsto (fun n => ENNReal.ofReal (C (supportSeq s (k n)))) atTop
      (𝓝 (ENNReal.ofReal (C φ))) := (ENNReal.continuous_ofReal.tendsto _).comp ((hC.tendsto _).comp hseq)
  calc
    _ = ∫⁻ T, liminf (fun n => F n T) atTop ∂μ := by
      apply lintegral_congr
      intro T
      exact (hT T).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ T, F n T ∂μ) atTop := lintegral_liminf_le hF
    _ ≤ liminf (fun n => ENNReal.ofReal (C (supportSeq s (k n)))) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun n => h (k n))
    _ = ENNReal.ofReal (C φ) := hbound.liminf_eq

end IGBlueprint.Lib.N25_5BankDenseMoment
