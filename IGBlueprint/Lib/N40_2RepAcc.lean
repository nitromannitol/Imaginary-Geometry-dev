import IGBlueprint.Lib.N40_2RepPartsC
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N25_1FinCut

/-!
# Node 40.2, repaired form: the part `AccessPart`

Before the ray returns to its source `0`, the trace without `0` is the image of a half line, so it is connected. The
exterior chart is a uniformization of a component of the complement of the trace which extends to the closed disc. By
clause 1 of node 1.4 (`SectorSeparation.accesses_le`: the number of accesses to a point is at most the number of
components of the closed set without this point) at most one point of the circle is mapped to `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib

/-- The trace without the source is the image of the half line. -/
theorem trace_diff_zero {e : PlaneRay} {s : ℝ} (h : ∀ t ≤ s, e.η t ≠ 0) :
    pt '' e.trace s \ {pt 0} = pt '' (e.η '' Iic s) := by
  have h0 : (0 : ℂ) ∉ e.η '' Iic s := fun ⟨t, ht, he⟩ => h t ht he
  unfold PlaneRay.trace
  rw [← image_singleton, ← image_sdiff SphereRiemann.pt_injective, insert_sdiff_of_mem _ (mem_singleton _),
    sdiff_singleton_eq_self h0]

/-- **One access to the source before a return.** -/
theorem accessPart : AccessPart := by
  intro e s c₁ c₂ he hs h₁ h₂ hc₁ hc₂
  have hη : Continuous e.η := (N20_0.continuous_of_generated he).2
  have hF : IsCompact (pt '' e.trace s) :=
    (N25_1Fin.isCompact_trace' hη (he s).1 s).image OnePoint.continuous_coe
  have hU : IsComp (pt '' e.trace s)ᶜ (unboundedComp (e.trace s)) :=
    ⟨pole, fun ⟨z, _, hz⟩ => SphereRiemann.pt_ne_pole z hz, rfl⟩
  have hf : Extended (e.inv s) disc (unboundedComp (e.trace s)) := (N21_2Fin.rd he s).1
  have hcon : IsConnected (pt '' e.trace s \ {pt 0}) := by
    rw [trace_diff_zero hs]
    exact ((isConnected_Iic (a := s)).image _ hη.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  have hle := SectorSeparation.accesses_le hF.isClosed hU hf (pt 0)
    (by rw [N20_2.componentsOf_eq_singleton hcon]; exact finite_singleton _)
  rw [N20_2.componentsOf_eq_singleton hcon, encard_singleton] at hle
  have hacc : ∀ c : ℂ, ‖c‖ = 1 → e.inv s (pt c) = pt 0 → pt c ∈ accesses (e.inv s) (pt 0) :=
    fun c h hc => ⟨⟨c, mem_sphere_zero_iff_norm.2 h, rfl⟩, hc⟩
  exact SphereRiemann.pt_injective (encard_le_one_iff.1 hle _ _ (hacc c₁ h₁ hc₁) (hacc c₂ h₂ hc₂))

end IGBlueprint.Lib.N40_2Rep
