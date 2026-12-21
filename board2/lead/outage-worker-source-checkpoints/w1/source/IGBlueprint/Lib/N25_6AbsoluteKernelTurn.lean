import IGBlueprint.Lib.N21_2KernelTurn
import IGBlueprint.Lib.N22_1RayLift
import IGBlueprint.Lib.N20_0CausalTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N22_1

/-- The absolute stopped state and its normalized reciprocal state
differ by the actual integer driver index. The disk restart kernel's
whole field shifts by precisely the same amount as that absolute lift. -/
theorem diskKernel_absolute_turn (p : Seed) (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (e : PlaneRay) (s : ℝ) (hX : e.X s∈Icc 0 fullTurn) :
    (L (e.initial p.ρ s)).map
      (turnPair (2*π*(-e.index s:ℤ)) ((e.index s:ℝ)*p.r)) =
      L (e.lifted p.ρ s) := by
  have h' : e.w s-e.v s∈Icc 0 (2*π) := by
    simpa [PlaneRay.v,fullTurn] using hX
  have h := diskKernel_reciprocal_turn p hp hL h' (-e.index s)
  have hW : e.w s+2*π*(-e.index s:ℤ)=-e.U s := by
    have he := index_spec e s
    unfold PlaneRay.w fullTurn at *
    push_cast
    linarith
  have hV : e.v s+2*π*(-e.index s:ℤ)=-e.V s := by
    unfold PlaneRay.v PlaneRay.V
    linear_combination hW
  unfold PlaneRay.initial PlaneRay.lifted
  rw [hW,hV] at h
  push_cast at h ⊢
  simpa using h

/-- Every integer change of raw driver lift preserves the entire
physical radial tip and the arbitrary inner-edge clock. -/
theorem turnRadial_tip_eq (r : Radial) (i : ℤ) :
    (turnRadial (2*π*i) r).tip=r.tip := by
  funext t
  have hc : ∀ u : ℝ≥0,cis ((turnRadial (2*π*i) r).W u)=cis (r.W u) := by
    intro u
    change cis (r.W u+2*π*i)=cis (r.W u)
    rw [N21_2.cis_add,N21_2.cis_int,mul_one]
  exact (N20_0.radial_geometry_prefix_of_cis (fun u hu=>hc u) t le_rfl).2.2.2

end IGBlueprint.Lib.N25_6
