import MoT.S03S2A
import MoT.S05M6D
import MoT.Anc3Def

/-!
# 3.A10b, part C: small pieces of a test, and countably many tests which decide

`split_test`: a test is a finite sum of tests with support in disks of a given radius, with centres in the support.
`exists_sep`: one countable family of tests on `U` separates the fields on `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Manifold ContDiff Distributions

namespace MoT.S03A10B

open MoT.Anc MoT.S03S2 LQGMetric

/-- Partition of unity: a finite sum of tests in small disks. -/
theorem split_test (φ : PlaneTest) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Finset ℂ) (τ : ∀ p : ℂ, Test (ballW p δ)), (∀ p ∈ I, p ∈ tsupport φ) ∧ ∀ w, φ w = ∑ p ∈ I, τ p w := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun w => Metric.ball w δ) fun w _ => Metric.ball_mem_nhds w hδ
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport φ)
    (fun p : t => Metric.ball (p : ℂ) δ) (fun _ => Metric.isOpen_ball) (fun w hw => by
      obtain ⟨p, hp, hw'⟩ := mem_iUnion₂.1 (hcov hw)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hw'⟩)
  have hsm : ∀ p : t, ContDiff ℝ ∞ (f p) := fun p => (f p).contMDiff.contDiff
  let τ : ∀ p : ℂ, Test (ballW p δ) := fun p => if hp : p ∈ t then
    ⟨fun w => φ w * f ⟨p, hp⟩ w, φ.contDiff.mul (hsm _), φ.hasCompactSupport.mul_right,
      tsupport_mul_subset_right.trans (hf ⟨p, hp⟩)⟩ else 0
  refine ⟨t, τ, ht, fun w => ?_⟩
  have e1 : ∀ p : t, τ p w = φ w * f p w := fun p => by
    simp only [τ, dite_eq_left p.2]; rfl
  rw [← Finset.sum_coe_sort t (fun p => τ p w)]
  simp only [e1, ← Finset.mul_sum]
  by_cases hw : w ∈ tsupport φ
  · have h1 := f.sum_eq_one hw
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-- One countable family of tests separates the fields. -/
theorem exists_sep (U : Window) : ∃ e : ℕ × ℕ → Test U, ∀ f g : Fld U, (∀ i, f (e i) = g (e i)) → f = g := by
  have hS : ∀ n, TopologicalSpace.SeparableSpace 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) := fun n => by
    have h1 : SecondCountableTopology 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) := secondCountableTopology_testK _
    infer_instance
  let d : ∀ n, ℕ → 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) := fun n => TopologicalSpace.denseSeq _
  refine ⟨fun i => S05M6.inc i.1 (d i.1 i.2), fun f g h => fext fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  have h1 : (fun ψ => f (S05M6.inc n ψ)) = fun ψ => g (S05M6.inc n ψ) :=
    (TopologicalSpace.denseRange_denseSeq _).equalizer ((map_continuous f).comp (S05M6.continuous_inc n))
      ((map_continuous g).comp (S05M6.continuous_inc n)) (funext fun k => h (n, k))
  have h2 : S05M6.inc n (mkT U φ hn) = φ := by ext z; rfl
  have h3 := congrFun h1 (mkT U φ hn)
  simpa only [h2] using h3

end MoT.S03A10B
