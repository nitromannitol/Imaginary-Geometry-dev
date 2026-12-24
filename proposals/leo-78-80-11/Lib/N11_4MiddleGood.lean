import IGBlueprint.Lib.S2_N11_4MiddleChord
import IGBlueprint.Lib.N11_4LastHit
import IGBlueprint.Lib.N11_4MiddleNormal

/-!
# Node 11.4: the alternative chord is good once its region has a normal chart

`midAlt` is the chart `Φ z` of `midU` moved back to the physical picture.  When `Φ z` is normal the
chord is good as soon as its word is ready, and its region is the dilated `midU`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4BorelChart

theorem value_dilation {r : ℝ} (p : Sph) : value (dilation r p) = (r : ℂ) * value p := by
  induction p using OnePoint.rec with
  | infty => exact (mul_zero _).symm
  | coe z => rfl

/-- A chart followed by a dilation is a chart of the dilated region. -/
theorem extended_dilation {f : SphereMap} {U : Set Sph} {r : ℝ} (hr : 0 < r) (hU : U ⊆ half)
    (h : Extended f half U) (hV : IsRegion (dilation r '' U)) :
    Extended (fun p => dilation r (f p)) half (dilation r '' U) := by
  obtain ⟨⟨hH, -, hbij, hc, hd⟩, hcl⟩ := h
  have hcont : Continuous (dilation r) := N17_2Rev.continuous_dilation hr
  have hinj : Function.Injective (dilation r) := (N14_2.dilationHomeo hr).injective
  refine ⟨⟨hH, hV, ?_, hcont.comp_continuousOn hc, fun z hz hne => ?_⟩,
    hcont.comp_continuousOn hcl⟩
  · exact (hinj.injOn.bijOn_image (s := U)).comp hbij
  · have hfz : f (pt z) ≠ pole := fun e => by
      obtain ⟨w, -, hw⟩ := hU (hbij.mapsTo hz)
      rw [← hw] at e
      exact OnePoint.coe_ne_infty _ e
    have e : localCoord (fun p => dilation r (f p)) = fun y => (r : ℂ) * localCoord f y := by
      funext y
      exact value_dilation _
    rw [e]
    exact (hd z hz hfz).const_mul _

variable (J₀ J₁ : Junction) (κ : Shape) (ρ : Side → Sph → ℝ) (N : ℕ) (Φ : MidRec → SphereMap)

theorem midAlt_good {R : Curve} {z : MidRec}
    (h : Normal (midU J₀ J₁ κ R z) (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0))
      (Φ z))
    (hV : IsRegion (dilation (Real.exp (-midS J₁ κ z)) '' midU J₀ J₁ κ R z))
    (hw : (midAlt J₁ κ ρ N Φ z).w.ready) :
    (midAlt J₁ κ ρ N Φ z).good ∧
      (midAlt J₁ κ ρ N Φ z).region =
        dilation (Real.exp (-midS J₁ κ z)) '' midU J₀ J₁ κ R z := by
  have hU := midU_subset J₀ J₁ κ R z
  have hE : Extended (midAlt J₁ κ ρ N Φ z).f half
      (dilation (Real.exp (-midS J₁ κ z)) '' midU J₀ J₁ κ R z) :=
    extended_dilation (Real.exp_pos _) hU h.1 hV
  have e : (midAlt J₁ κ ρ N Φ z).region =
      dilation (Real.exp (-midS J₁ κ z)) '' midU J₀ J₁ κ R z := hE.1.2.2.1.image_eq
  refine ⟨⟨hw, e ▸ hE, ?_⟩, e⟩
  rw [e]
  rintro _ ⟨p, hp, rfl⟩
  exact (dilation_exp_mem_half _ _).2 (hU hp)

end Lib.N11_4F
end IGBlueprint
