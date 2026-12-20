import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N5_3PocketWordAssemble

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint QuantumZipper.CA

/-- The genuine pocket coordinate reflects holomorphically across its
entire open base, with positive real derivative at every finite base
point. The union of the reflection balls is an open neighbourhood of
all compact subsets of the genuine base together with the half-plane. -/
theorem pocket_reflection {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    let F := schwarzReflect (localCoord p.chart)
    ∃ U : Set ℂ,IsOpen U ∧ DifferentiableOn ℂ F U ∧
      H∪Complex.ofReal '' p.side.ray⊆U ∧
      (∀ x∈p.side.ray,∃ d : ℝ,0<d ∧ deriv F x=d) ∧
      EqOn F (localCoord p.chart) (closure H) := by
  intro F
  let U := H∪⋃ x : p.side.ray,Metric.ball ((x.val:ℝ):ℂ) |x.val|
  have hU : IsOpen U := N5_2L.isOpen_H.union (isOpen_iUnion fun _=>Metric.isOpen_ball)
  have hsub : H∪Complex.ofReal '' p.side.ray⊆U := by
    rintro z (hz|⟨x,hx,rfl⟩)
    · exact Or.inl hz
    · right
      have hx0 : x≠0 := fun he=>by subst x; simp [Side.ray] at hx
      exact mem_iUnion.2 ⟨⟨x,hx⟩,Metric.mem_ball_self (abs_pos.2 hx0)⟩
  have hF : EqOn F (localCoord p.chart) (closure H) := by
    intro z hz
    have hz' : 0≤z.im := by
      change z∈closure QuantumZipper.H at hz
      rw [InteractingSLE.closure_H] at hz
      exact hz
    exact if_pos hz'
  refine ⟨U,hU,?_,hsub,?_,hF⟩
  · intro z hz
    rcases hz with hz|hz
    · have hfd := (N4_5J.pocket_facts hp).1
      have he : F=ᶠ[𝓝 z] localCoord p.chart :=
        Filter.mem_of_superset (N5_2L.isOpen_H.mem_nhds hz) (fun _ ht=>hF (subset_closure ht))
      exact ((hfd.differentiableAt (N5_2L.isOpen_H.mem_nhds hz)).congr_of_eventuallyEq he).differentiableWithinAt
    · obtain ⟨x,hx⟩ := mem_iUnion.1 hz
      have hR := (N6_6.base_conformal_and_realDerivatives hp x.2 (N4_5ZE.base_pt hp x.2).1).1
      exact (hR.differentiableOn_schwarzReflect.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).differentiableWithinAt
  · intro x hx
    have hR := (N6_6.base_conformal_and_realDerivatives hp hx (N4_5ZE.base_pt hp hx).1).1
    have hx0 : x≠0 := fun he=>by subst x; simp [Side.ray] at hx
    have hpos := hR.deriv_schwarzReflect_pos (Metric.mem_ball_self (abs_pos.2 hx0))
    refine ⟨(deriv F x).re,hpos.2,Complex.ext rfl ?_⟩
    simpa using hpos.1

end IGBlueprint.Lib.N5_2
