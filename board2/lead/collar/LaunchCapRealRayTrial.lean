import IGBlueprint.Lib.N4_1ReferenceCap
import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N4_1LaunchCoordinateBuffer

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

/-- The compact protected inner cap has no real contact outside the
strict interval of the two safe launch anchors. -/
theorem launch_cap_real_ray_clear {N : Nest} {A : Launch} (hn : N.valid) (ha : A.valid N)
    {L R x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {K : Set ℂ} (hK : K⊆launchClosedCap N A) :
    (∀ y≤A.wall L, (y:ℂ)∉closure K) ∧
    ∀ y≥A.wall R, (y:ℂ)∉closure K := by
  obtain ⟨_,_,_,hCc,_,_,_,hCU,_⟩ := launch_initial_chart_data hn ha hx hL hLi hRi hRx
  have hKc : closure K⊆launchClosedCap N A := closure_minimal hK hCc.isClosed
  have hreal (y : ℝ) (hy : (y:ℂ)∈closure K) : A.wall L<y ∧ y<A.wall R := by
    have h := (hCU (hKc hy)).2.2.resolve_left (by simp)
    simpa only [ofReal_re,mem_Ioo] using h
  exact ⟨fun y hy h => (not_lt_of_ge hy) (hreal y h).1,fun y hy h => (not_lt_of_ge hy) (hreal y h).2⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_cap_real_ray_clear
