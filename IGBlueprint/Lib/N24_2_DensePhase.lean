import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open N25_5BankDenseMoment LQGMetric

def agreesOn (M N : Measure DiskField) (U : Set ℂ) : Prop :=
  ∀ φ : DiskTest, tsupport (⇑φ) ⊆ U → phaseAt M φ = phaseAt N φ

theorem dense_phase {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → Measure DiskField} {U : Ω → Set ℂ}
    (hp : ∀ᵐ x ∂P, IsProbabilityMeasure (M x) ∧ IsProbabilityMeasure (N x) ∧
      IsOpen (U x) ∧ U x ⊆ points dWin)
    (he : ∀ φ : DiskTest, ∀ᵐ x ∂P, tsupport (⇑φ) ⊆ U x → phaseAt (M x) φ = phaseAt (N x) φ) :
    ∀ᵐ x ∂P, agreesOn (M x) (N x) (U x) := by
  have hall : ∀ᵐ x ∂P, ∀ (i : SupportIdx dWin) (n : ℕ),
      tsupport (⇑(supportTest i n)) ⊆ U x →
        phaseAt (M x) (supportTest i n) = phaseAt (N x) (supportTest i n) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => he _
  filter_upwards [hp, hall] with x hx hal φ hφ
  obtain ⟨hM, hN, hU, hUs⟩ := hx
  obtain ⟨i, hKi, hiU⟩ := exists_supportIdx (U := dWin) (K := tsupport (⇑φ))
    φ.hasCompactSupport.isCompact hU hφ hUs
  let ψ : 𝓓^{⊤}_{supportK i}(ℂ,ℝ) :=
    ⟨⇑φ, φ.contDiff, fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hKi h))⟩
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_supportSeq i ψ)
  choose k hk using hf
  have hseq : Tendsto (fun n => supportSeq i (k n)) atTop (𝓝 ψ) := by
    simpa only [hk] using hlim
  have hψ : TestFunction.ofSupportedIn i.2 ψ = φ := TestFunction.ext fun _ => rfl
  have hT : ∀ h : DiskField, Tendsto (fun n => h (supportTest i (k n))) atTop (𝓝 (h φ)) := by
    intro h
    have := ((h.continuous.comp (TestFunction.ofSupportedInCLM ℝ i.2).continuous).tendsto ψ).comp
      hseq
    have h2 : h (TestFunction.ofSupportedIn i.2 ψ) = h φ := by rw [hψ]
    exact h2 ▸ this
  have hsup : ∀ n, tsupport (⇑(supportTest i n)) ⊆ U x := by
    intro n
    refine (closure_minimal ?_ (supportK i).isCompact.isClosed).trans hiU
    exact Function.support_subset_iff'.2 fun z hz => (supportSeq i n).zero_on_compl hz
  have hcis : Continuous cis := by
    unfold cis
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hlimM : ∀ (L : Measure DiskField), IsProbabilityMeasure L →
      Tendsto (fun n => phaseAt L (supportTest i (k n))) atTop (𝓝 (phaseAt L φ)) := by
    intro L _
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (measurable_cis_test _).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun h => ?_)
    exact (hcis.tendsto _).comp (hT h)
  exact tendsto_nhds_unique (hlimM (M x) hM)
    ((hlimM (N x) hN).congr fun n => (hal i (k n) (hsup _)).symm)

end IGBlueprint.Lib.N24_2
