import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N35_1BranchPlane
import IGBlueprint.Lib.N21_3Adm

/-!
# A plane ray stopped at its first exit, without the lift of its driver

The stopped ray is an exploration stopped at the window, it has the same exit path, trace and
banks, and its mean differs from that of the ray by a multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

theorem stop_facts {e : PlaneRay} (he : e.generated) (hc : ∀ T, e.canonicalTo T) {V : Window}
    (hL : IGBlueprint.Lib.N22_1Fin.Leaves V e) (p : Seed) (hq : 0 < p.q)
    (hb : e.hasBanks p (e.exitTime V)) :
    let τ := e.exitTime V
    let E := e.noLift τ
    E.exitTime V = τ ∧ E.stoppedAt V ∧ E.canonicalTo τ ∧ E.hasBanks p τ ∧
      E.exitPath V = e.exitPath V ∧ E.trace τ = e.trace τ ∧ E.outside τ = e.outside τ ∧
      ∀ z ∈ e.outside τ, E.mean p τ z = e.mean p τ z + ((-e.index τ : ℤ) : ℝ) * p.r := by
  intro τ E
  have h0 : Tendsto e.η atBot (𝓝 0) := (he τ).1
  have hη : ContinuousOn e.η (Iic τ) := (he τ).2.2.1
  set A : PlaneRay := e.absolute τ with hA
  have hEA : E = A.addIndex (-e.index τ) := IGBlueprint.Lib.N26_1.noLift_eq_absolute_addIndex e τ
  have htrace : A.trace τ = e.trace τ := by
    rw [hA, IGBlueprint.Lib.N22_1.trace_absolute, min_self]
  have hout : A.outside τ = e.outside τ := by
    unfold PlaneRay.outside; rw [htrace]
  have htime : A.exitTime V = τ :=
    IGBlueprint.Lib.N22_1.exitTime_absolute_of_first le_rfl hL.1 hL.2
  have hAA : A.absolute τ = A := by
    rw [hA]
    unfold PlaneRay.absolute
    congr 1 <;> funext s <;> simp only [Function.comp_apply, ← min_assoc, min_self]
  have hstop : A.stoppedAt V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [htime]
      show e.η (min τ τ) ∉ points V
      rw [min_self]; exact hL.1
    · intro s hs
      rw [htime] at hs
      show e.η (min τ s) ∈ points V
      rw [min_eq_right hs.le]; exact hL.2 s hs
    · unfold PlaneRay.exitRay
      rw [htime, hAA]
  have hAb : A.hasBanks p τ ∧ EqOn (A.mean p τ) (e.mean p τ) (e.outside τ) := by
    have h := IGBlueprint.Lib.N22_1.banks_absolute (le_refl τ) p h0 hη hb
    exact ⟨h.2, h.1⟩
  have hopen : IsOpen (A.outside τ) := by
    rw [hout]
    exact (IGBlueprint.Lib.N21_3.isClosed_trace e τ h0 hη).isOpen_compl
  have hEb : E.hasBanks p τ := by
    rw [hEA]
    exact IGBlueprint.Lib.N26_1Fin.hasBanks_addIndex A _ p hq hAb.1 hopen
  have hEgeo : A.geometricTo τ := IGBlueprint.Lib.N30_1PastGeometry.geometricTo_absolute (he τ) le_rfl
  have hEpas : A.passiveTo τ := IGBlueprint.Lib.N22_1.passiveTo_absolute (hc τ).2 le_rfl
  have hcan : E.canonicalTo τ := by
    rw [hEA]
    exact ⟨IGBlueprint.Lib.N26_1.geometricTo_addIndex hEgeo _,
      IGBlueprint.Lib.N26_1.passiveTo_addIndex hEpas _⟩
  refine ⟨?_, ?_, hcan, hEb, ?_, ?_, ?_, ?_⟩
  · rw [hEA, IGBlueprint.Lib.N26_1.addIndex_exitTime]; exact htime
  · rw [hEA]; exact IGBlueprint.Lib.N26_1.addIndex_stoppedAt hstop _
  · have h1 : E.exitPath V = A.exitPath V := by
      rw [hEA]; rfl
    rw [h1]
    exact IGBlueprint.Lib.N35_1.exitPath_absolute hL.1 hL.2 le_rfl
  · have h1 : E.trace τ = A.trace τ := by rw [hEA]; rfl
    rw [h1, htrace]
  · have h1 : E.outside τ = A.outside τ := by rw [hEA]; rfl
    rw [h1, hout]
  · intro z hz
    have hz' : z ∈ A.outside τ := by rw [hout]; exact hz
    rw [hEA, IGBlueprint.Lib.N26_1Fin.mean_addIndex A _ p hq hAb.1 hz', hAb.2 hz]

end IGBlueprint.PrintedP5
