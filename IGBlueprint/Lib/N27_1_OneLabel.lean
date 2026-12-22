import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven

/-! 27.1: one label of an ordinary family is an ordinary family. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem OneLabel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (i : ℕ) :
    OrdinaryFamily b k P (fun _ : Fin 1 => z i) (fun _ => θ) h (fun ω _ => γ ω i) := by

  obtain ⟨hk, hfits, hP, hh, hS, hI⟩ := hf
  refine ⟨hk, hfits, hP, hh, fun _ => hS i, ?_⟩
  obtain ⟨K, hG, hind⟩ := hI
  have hT : Measurable (fun (w : ℕ → Ray) (_ : Fin 1) => w i) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply i
  have hG' := N29_2.given_comp_output hG hT
  refine ⟨_, hG', ?_⟩
  filter_upwards [hG'.2.2.2.1] with g hg
  have := hg
  exact iIndepFun.of_subsingleton

end IGBlueprint.Lib.N27_1
