import IGBlueprint.Lib.N72_7FinCcnLin

/-!
# Node 72.7: `CcpNear`

`ccpNear`: near its start the walk from the target of the chord is the walk from the corner. Both begin with one curve, which is read from the field in the half disc: by node 4.1
if the reading of `h` is above `-2`, and else it is the segment from `0` to `-1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_3Fin (Fit T)

variable {p : ConeProfile} {h ρ : ℝ}

/-- **One map for the corner and for each clean word.** -/
theorem exists_curve (hK : 4 < p.K) (h0 : 0 < ρ) (h1 : ρ < 1) (hP : (cornerSteps (dual p.K) h).permits (dual p.K) [foreverTurn Side.left.θ .left]) :
    ∃ G : Fld mw → Curve, Measurable G ∧ (∀ᵐ g ∂(cornerSteps (dual p.K) h).law, Start (G (shift (restrictField mw g) (c0 p))) (cornerWalk (dual p.K) h g)) ∧
      ∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Beg p.K (c0 p) ρ G := by
  have hk := N47_2Fin.dual_flowing hK
  by_cases hD : Dead (dual p.K) h
  · exact ⟨seg, measurable_const, dead_start hk hD hP, fun w τ hw hC => dead_beg hK hD h0 h1 hw hC _⟩
  · have hL : Live (dual p.K) h := live_of hk.1 (not_le.1 hD)
    obtain ⟨G, hG, hA⟩ := exists_read hk.1 hL
    exact ⟨G, hG, live_start hk hL hP hA, fun w τ hw hC => live_beg hK hL h0 h1 hw hC hG hA⟩

/-- **`CcpNear`.** -/
theorem _root_.IGBlueprint.Lib.N72_7Fin.ccpNear : CcpNear := by
  intro p hp _ h ρ h0 h1
  have h0' : (0:ℝ) < ρ := by exact_mod_cast h0
  have h1' : (ρ:ℝ) < 1 := by exact_mod_cast h1
  have hK : 4 < p.K := hp.1.1
  by_cases hE : ∃ (w : Word) (τ : ℝ), w.legal ∧ CorClean p h w ρ τ
  · obtain ⟨w₀, τ₀, hw₀, hC₀⟩ := hE
    have hP := corner_permits hK h0' h1' hw₀ hC₀
    rw [← left_θ] at hP
    obtain ⟨G, hG, hS, hB⟩ := exists_curve hK h0' h1' hP
    exact ⟨_, hS, Beg p.K (c0 p) ρ G, wide_begin hK _ h0' h1' hG, hB,
      fun w τ g _ hC hQ hT g' hg' hR c hc hX => near_of h0' h1' hC.1 hQ hT hg' hR hc hX⟩
  · -- no clean word: nothing to prove
    refine ⟨univ, ae_of_all _ fun _ => mem_univ _, univ, fun μ _ _ => MeasurableSet.univ.nullMeasurableSet, fun _ _ _ _ => ae_of_all _ fun _ => mem_univ _,
      fun w τ g hw hC => absurd ⟨w, τ, hw, hC⟩ hE⟩

end IGBlueprint.Lib.N72_7Fin.Ccn
