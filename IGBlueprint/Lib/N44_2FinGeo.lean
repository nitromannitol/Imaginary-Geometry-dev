import IGBlueprint.Lib.N44_2FinAnt
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N43_5FinArmA

/-!
# Node 44.2, step `EdgeStep`: the geometry of the arms, for almost every field

`ae_launched`: the second stage of both colours exists. `ae_geo`: `ArmGeo` for almost every field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem ae_wrong (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → Launched (inp K w z h) := by
  have hR := restartStep_of h25 (gapStep h27) Rst.valueStep
  have h1 := (ae_restrict_iff'₀ (null_wrong hK w hz)).1 (N43_4Fin.ae_reach h25 hR hK hw hz ∅)
  filter_upwards [h1, positiveStep h25 hR K w z (sat ∅) hK hw hz] with h a1 a2 hW
  exact ⟨(a1 hW).1.1, a2 hW, (a1 hW).2⟩

theorem ae_launched (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Wrong (launch flip (inp K w z h) .left) → Launched (launch flip (inp K w z h) .left) := by
  have hzJ : -z⁻¹ ∈ H := N7_1F.J_mem hz
  have hc := compl_twoEnded hw
  have h4 := ae_pull (meas_exch (dual K)) (law_compl (K_pos hK) hw.1.1) (ae_pull meas_flip (law_swap hc.1.1)
    (ae_wrong h25 h27 hK (swap_twoEnded hc) (sigma_H hzJ)))
  filter_upwards [ae_wrong h25 h27 hK hw hz, h4] with h a1 a4
  by_cases hL : Lg (inp K w z h) .left
  · have e : launch flip (inp K w z h) .left = mirrored flip (asLeft flip (inp K w z h) .left).reversed := ite_eq_left hL
    rw [e]; exact a4
  · have e : launch flip (inp K w z h) .left = asLeft flip (inp K w z h) .left := ite_eq_right hL
    rw [e]; exact a1

/-- A property of the unsigned field, from the signed field. -/
theorem ae_unsigned {p : HField → Prop} (h : ∀ᵐ g ∂w.field K, p (-g)) : ∀ᵐ h ∂(w.unsigned K).law, p h := by
  rw [← unsigned_field K w] at h
  filter_upwards [ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h] with g hg
  rwa [neg_neg] at hg

/-- **The geometry of the arms.** -/
theorem ae_geo (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, ∃ p p', ArmGeo (inp K w z h) (arm flip (inp K w z h) .left).path (arm flip (inp K w z h) .right).path p p' := by
  have h1 : ∀ᵐ h ∂(w.unsigned K).law, Arcs z (arm flip (inp K w z h) .left).path (arm flip (inp K w z h) .right).path :=
    ae_unsigned (arcs_of (N43_3Fin.n43_3_of h25 h27) N43_4Fin.n43_4 hK hw hz)
  filter_upwards [h1, ae_regs h25 h27 hK hw hz, rays_ae hK hw hz, ae_launched h25 h27 hK hw hz] with h a1 a2 a3 a4
  obtain ⟨p, -, hp⟩ := a1.endL
  obtain ⟨p', -, hp'⟩ := a1.endR
  exact ⟨p, p', a2, a3, rfl, a1, hp.symm, hp'.symm, a4⟩

end IGBlueprint.Lib.N44_2Fin
