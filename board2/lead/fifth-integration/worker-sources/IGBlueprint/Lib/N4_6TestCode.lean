import IGBlueprint.Fields
import LQGMetric.Field.StandardBorelDist
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LQGMetric.Field.RandomDistComplete

/-! Pointwise Borel candidate test evaluations suffice even when geometric
admissibility is not itself known to be Borel. Compactly supported smooth
tests form a standard Borel space, so countable evaluation codes can be
inverted with a default on invalid parameters. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Distributions Classical

namespace IGBlueprint.Lib.N4_6TestCode

open IGBlueprint

local instance (K : TopologicalSpace.Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := borel _
local instance (K : TopologicalSpace.Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ,ℝ) := ⟨rfl⟩

/-- On every fiber where the candidate is a smooth function supported in
the fixed compact, recover its actual smooth test by a Borel map. -/
theorem exists_supported_test_code {Ω : Type*} [MeasurableSpace Ω]
    (K : TopologicalSpace.Compacts ℂ) {F : Ω → ℂ → ℝ}
    (hm : ∀ z, Measurable fun ω => F ω z) :
    ∃ T : Ω → 𝓓^{⊤}_{K}(ℂ,ℝ), Measurable T ∧
      ∀ ω (f : 𝓓^{⊤}_{K}(ℂ,ℝ)), (∀ z, F ω z = f z) → T ω = f := by
  let X := 𝓓^{⊤}_{K}(ℂ,ℝ)
  haveI : PolishSpace X := inferInstance
  let q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let E (f : X) (n : ℕ) := f (q n)
  have hc (n : ℕ) : Continuous fun f : X => f (q n) := continuous_eval_const (q n)
  have he : Measurable E := measurable_pi_iff.2 fun n => (hc n).measurable
  have hi : Function.Injective E := by
    intro f g h
    ext z
    have hn : Set.range q ⊆ {z | f z = g z} := by
      rintro _ ⟨n,rfl⟩
      exact congrFun h n
    exact (closure_minimal hn (isClosed_eq f.continuous g.continuous)) (TopologicalSpace.denseRange_denseSeq ℂ z)
  let e := he.measurableEmbedding hi
  let T (ω : Ω) := e.invFun (fun n => F ω (q n))
  refine ⟨T,e.measurable_invFun.comp (measurable_pi_iff.2 fun n => hm (q n)),?_⟩
  intro ω f hf
  have h : (fun n => F ω (q n)) = E f := funext fun n => hf (q n)
  rw [show T ω = e.invFun (fun n => F ω (q n)) by rfl,h,e.leftInverse_invFun f]

/-- Whenever a candidate pointwise function is a compactly supported smooth
test of the ambient window, the Borel evaluation recovers its actual pairing
with the field. No assertion on the other fibers is needed. -/
theorem exists_test_pairing_version {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {F : Ω → ℂ → ℝ} (hm : ∀ z, Measurable fun ω => F ω z) :
    ∃ E : Ω × Fld U → ℝ, Measurable E ∧
      ∀ ω (h : Fld U) (f : Test U), (∀ z, F ω z = f z) → E (ω,h) = h f := by
  choose T hTm hT using fun n => exists_supported_test_code (LQGMetric.exhaustK U n) hm
  let v (n : ℕ) (p : Ω × Fld U) :=
    p.2 (TestFunction.ofSupportedInCLM ℝ (LQGMetric.exhaustK_subset U n) (T n p.1))
  have hvm (n : ℕ) : Measurable (v n) := by
    have hpair := measurable_uncurry_of_continuous_of_measurable
      (u := fun (f : 𝓓^{⊤}_{LQGMetric.exhaustK U n}(ℂ,ℝ)) (g : Fld U) =>
        g (TestFunction.ofSupportedInCLM ℝ (LQGMetric.exhaustK_subset U n) f))
      (fun g => g.continuous.comp (TestFunction.ofSupportedInCLM ℝ (LQGMetric.exhaustK_subset U n)).continuous)
      (fun f => LQGMetric.measurable_distOn_apply _)
    exact hpair.comp (((hTm n).comp measurable_fst).prodMk measurable_snd)
  let E (p : Ω × Fld U) := limUnder atTop fun n => v n p
  refine ⟨E,(StronglyMeasurable.limUnder fun n => (hvm n).stronglyMeasurable).measurable,?_⟩
  intro ω h f hf
  obtain ⟨N,hN⟩ := LQGMetric.exists_exhaustK_superset U f.hasCompactSupport.isCompact f.tsupport_subset
  apply Tendsto.limUnder_eq
  apply tendsto_atTop_of_eventually_const (i₀ := N)
  intro n hn
  have hsub : tsupport f ⊆ LQGMetric.exhaustK U n := hN.trans (by
    exact Set.image_mono ((CompactExhaustion.choice U).subset hn))
  let g : 𝓓^{⊤}_{LQGMetric.exhaustK U n}(ℂ,ℝ) :=
    ⟨f,f.contDiff,fun z hz => image_eq_zero_of_notMem_tsupport fun hz' => hz (hsub hz')⟩
  have he : T n ω = g := hT n ω g hf
  change v n (ω,h) = h f
  unfold v
  rw [he]
  congr 1

end IGBlueprint.Lib.N4_6TestCode
