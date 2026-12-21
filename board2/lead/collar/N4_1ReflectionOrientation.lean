import IGBlueprint.Lib.N4_1CanonicalReflection
import InteractingSLE.Foundations.Loewner.ConformalImageFullRateMain

/-! At every protected real point the canonical reflected map-out
has a positive real derivative, with no choice of reflection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage ConformalImageFull
namespace IGBlueprint.Lib.N4_1

theorem reflectMapOut_deriv_pos {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    0 < (deriv (reflectMapOut g) (x : ℂ)).re ∧
      deriv (reflectMapOut g) (x : ℂ) = ((deriv (reflectMapOut g) (x : ℂ)).re : ℂ) := by
  obtain ⟨F,hFd,hFe,hFc,-,hFl,hFi,hFu,-,hFr⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  have he := reflectMapOut_eqOn_extension hFd.continuousOn hFe hFc
  have hp := (show IsRefl g x ρ F from ⟨hFd,hFe,hFc,hFl,hFi,hFr⟩).deriv_pos hρ
    (fun z hz => hFu z hz.1 hz.2)
  have hder : deriv (reflectMapOut g) (x : ℂ) = deriv F (x : ℂ) :=
    Filter.EventuallyEq.deriv_eq (he.eventuallyEq_of_mem (ball_mem_nhds (x : ℂ) (by positivity)))
  rwa [hder]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_deriv_pos
