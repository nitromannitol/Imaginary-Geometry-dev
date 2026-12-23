import IGBlueprint.Lib.N46_3FinBdd
import IGBlueprint.Lib.N46_3FinPth

/-!
# Node 46.3: the projected chord is a proper inward traversal

`geoStep_of`: `GeoStep` from the statement of 44.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a b : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ}

/-- **The mark**: the traversal has an open end, or its domains are bounded and the test holds at the visits. -/
theorem Lft.mark (V : Lft a b l c d θ) (h : Oc b.pos (deck 1 ∘ a.pos)) (w : ℝ → ℝ) (hw : d.drives w) : d.openEnd ∨ d.boundedCase w := by
  rcases h with h | h
  · exact .inl fun s => V.open_of h _
  · refine .inr ⟨fun s => V.bdd_of h.2 _, dense_iff_exists_between.2 fun {s t} hst => ?_⟩
    obtain ⟨r, hr, y, P, Q, hv⟩ := V.run.visit (N45_1Fin.phys_mono hw.1 hst)
    have e : d.phys (d.time r) = r := N45_1Fin.phys_time hw.1 r
    have W : Vd a b l c d θ (d.time r) y P Q := ⟨V.ful, V.run, V.L, hw.1, fun s => V.bdd_of h.2 _, by rw [e]; exact hv⟩
    refine ⟨d.time r, W.test hw, ?_⟩
    rw [← N45_1Fin.time_phys hw.1 s, ← N45_1Fin.time_phys hw.1 t]
    exact ⟨hw.1.1 hr.1, hw.1.1 hr.2⟩

/-- **The projected chord is a proper inward traversal.** -/
theorem geoStep_of (h44 : N44_3Fin.Statement) : GeoStep := by
  intro K p z hK hp hz
  filter_upwards [stp_ae h44 hK hp z, path_ae h44 hK hp hz, out_ae hp hK] with g ⟨l, S⟩ ⟨h1, h2, h3⟩ h4
  obtain ⟨θ, R, hL, -⟩ := S.run
  exact ⟨h1, h2, fun w hw => Lft.mark ⟨S.ful, R, hL⟩ h4 w hw, h3⟩

end IGBlueprint.Lib.N46_3Fin
