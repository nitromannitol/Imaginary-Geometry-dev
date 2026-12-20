import IGBlueprint.Lib.N30_2KnownMean
import LQGMetric.Field.StandardBorelRange
import Mathlib.Probability.Kernel.CondDistrib

/-! A conditional distribution of an ambient field is recoverable from
the marked record once two independent draws agree almost surely. The
recovery is Borel and uses the actual countable determining test family. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2RecoverMean

/-- Point-mass conditional means are recoverable by their conditional
integrals on the countable determining tests and a Borel inverse. -/
theorem recovers_field_of_ae_pair_eq {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {U : Window} {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → X} (hR : AEMeasurable R P)
    {M : Ω → Fld U} (hM : AEMeasurable M P)
    (he : ∀ᵐ r ∂P.map R, ∀ᵐ p ∂(condDistrib M R P r).prod (condDistrib M R P r), p.1 = p.2) :
    Recovers P R M := by
  let κ := condDistrib M R P
  let a (r : X) (j : ℕ × ℕ) := ∫ T, T (distGen U j) ∂κ r
  have ha : Measurable a := measurable_pi_iff.2 fun j =>
    ((measurable_distOn_apply (distGen U j)).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hc : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let e := hc.measurableEmbedding (injective_distOn_pairings U)
  let f := e.invFun ∘ a
  have hf : Measurable f := e.measurable_invFun.comp ha
  have hpt : ∀ᵐ r ∂P.map R, ∃ T : Fld U, ∀ᵐ S ∂κ r, T = S := by
    filter_upwards [he] with r hr
    exact (Measure.ae_ae_of_ae_prod hr).exists
  have hae : ∀ᵐ r ∂P.map R, κ r {T | T ≠ f r} = 0 := by
    filter_upwards [hpt] with r ⟨T,hT⟩
    have hae' : a r = code T := by
      funext j
      change (∫ S, S (distGen U j) ∂κ r) = T (distGen U j)
      rw [integral_congr_ae (hT.mono fun S hs => congrArg (fun t : Fld U => t (distGen U j)) hs.symm),integral_const]
      simp
    have hfT : f r = T := by
      change e.invFun (a r) = T
      rw [hae',e.leftInverse_invFun]
    rw [hfT]
    exact ae_iff.1 (hT.mono fun S hs => hs.symm)
  have hS : MeasurableSet {p : X × Fld U | p.2 ≠ f p.1} :=
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)).compl
  have h0 : ((P.map R) ⊗ₘ κ) {p : X × Fld U | p.2 ≠ f p.1} = 0 := by
    rw [Measure.compProd_apply hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hae] with r hr
    exact hr
  change ((P.map R) ⊗ₘ condDistrib M R P) {p : X × Fld U | p.2 ≠ f p.1} = 0 at h0
  rw [compProd_map_condDistrib hR hM,Measure.map_apply_of_aemeasurable (hR.prodMk hM) hS] at h0
  refine ⟨hR,f,hf,?_⟩
  rw [ae_iff]
  apply measure_mono_null ?_ h0
  intro ω hω
  change M ω ≠ f (R ω)
  exact Ne.symm hω

end IGBlueprint.Lib.N30_2RecoverMean
