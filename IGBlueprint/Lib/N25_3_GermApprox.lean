import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N22_1PlaneLocalProjection
import IGBlueprint.Lib.N21_2WindowUnique

/-! 25.3: germ variables are limits of single mean-zero tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem GermApprox {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Fld ⊤} (hf : IsNormalizedWPGFF f P) {O : Window} {Z : Lp ℝ 2 P}
    (hz : Z ∈ germSpan hf.1 (points O)) :
    ∃ β : ℕ → TestC0, (∀ n, tsupport (β n).1 ⊆ points O) ∧
      Tendsto (fun n => (memLp_pair hf.1 (β n)).toLp (pairProc f (β n))) atTop (𝓝 Z) := by
  unfold germSpan at hz
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hz
  obtain ⟨u, hu, hlim⟩ := hz
  have hint : ∀ χ : TestC, Integrable (χ : ℂ → ℝ) := fun χ =>
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hrep : ∀ y ∈ Submodule.span ℝ
      ((fun χ : TestC0 => (memLp_pair hf.1 χ).toLp (pairProc f χ)) ''
        {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ points O}),
      ∃ χ : TestC0, tsupport (χ.1 : ℂ → ℝ) ⊆ points O ∧
        (memLp_pair hf.1 χ).toLp (pairProc f χ) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨χ, hχ, rfl⟩ := hy
      exact ⟨χ, hχ, rfl⟩
    | zero =>
      have h0 : ∫ x, ((0 : TestC) : ℂ → ℝ) x = 0 := by simp
      refine ⟨⟨0, h0⟩, ?_, ?_⟩
      · have e : ((0 : TestC) : ℂ → ℝ) = 0 := rfl
        change tsupport ((0 : TestC) : ℂ → ℝ) ⊆ _
        rw [e, tsupport_zero]
        exact empty_subset _
      · refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨0, h0⟩), Lp.coeFn_zero ℝ 2 P] with ω a b
        rw [a, b]
        exact map_zero (f ω)
    | add x y _ _ ihx ihy =>
      obtain ⟨χ1, h1, rfl⟩ := ihx
      obtain ⟨χ2, h2, rfl⟩ := ihy
      have hm : ∫ x, ((χ1.1 + χ2.1 : TestC) : ℂ → ℝ) x = 0 := by
        change ∫ x, ((χ1.1 : ℂ → ℝ) x + (χ2.1 : ℂ → ℝ) x) = 0
        rw [integral_add (hint _) (hint _), χ1.2, χ2.2, add_zero]
      refine ⟨⟨χ1.1 + χ2.1, hm⟩, ?_, ?_⟩
      · have h3 : tsupport ((χ1.1 + χ2.1 : TestC) : ℂ → ℝ) ⊆
            tsupport (χ1.1 : ℂ → ℝ) ∪ tsupport (χ2.1 : ℂ → ℝ) := by
          refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
          by_contra hcon
          rw [mem_union, not_or] at hcon
          apply hx
          change (χ1.1 : ℂ → ℝ) x + (χ2.1 : ℂ → ℝ) x = 0
          rw [image_eq_zero_of_notMem_tsupport hcon.1, image_eq_zero_of_notMem_tsupport hcon.2,
            add_zero]
        exact h3.trans (union_subset h1 h2)
      · refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨χ1.1 + χ2.1, hm⟩),
          Lp.coeFn_add ((memLp_pair hf.1 χ1).toLp (pairProc f χ1))
            ((memLp_pair hf.1 χ2).toLp (pairProc f χ2)),
          MemLp.coeFn_toLp (memLp_pair hf.1 χ1), MemLp.coeFn_toLp (memLp_pair hf.1 χ2)]
          with ω a b c d
        rw [a, b, Pi.add_apply, c, d]
        exact map_add (f ω) _ _
    | smul c x _ ih =>
      obtain ⟨χ, h1, rfl⟩ := ih
      have hm : ∫ x, ((c • χ.1 : TestC) : ℂ → ℝ) x = 0 := by
        change ∫ x, c * (χ.1 : ℂ → ℝ) x = 0
        rw [integral_const_mul, χ.2, mul_zero]
      refine ⟨⟨c • χ.1, hm⟩, ?_, ?_⟩
      · refine (closure_mono fun x hx => ?_).trans h1
        intro h0
        apply hx
        change c * (χ.1 : ℂ → ℝ) x = 0
        rw [h0, mul_zero]
      · refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_pair hf.1 ⟨c • χ.1, hm⟩),
          Lp.coeFn_smul c ((memLp_pair hf.1 χ).toLp (pairProc f χ)),
          MemLp.coeFn_toLp (memLp_pair hf.1 χ)] with ω a b d
        rw [a, b, Pi.smul_apply, d]
        exact map_smul (f ω) c _
  choose β hβs hβ using fun n => hrep (u n) (hu n)
  exact ⟨β, hβs, hlim.congr fun n => (hβ n).symm⟩

end IGBlueprint.Lib.N25_3
