import IGBlueprint.Lib.N15_8FinField
import IGBlueprint.Lib.N15_8FinGaps

/-!
# Node 15.8: exchange of the two directed strip arms

IG.tex 7414-7590. `n15_8` has no hypotheses beyond those of the node. Its three clauses:

* the pair of the strip flow and of the path of the field in its left pocket has the law `stripArms`
  (`strip_law`, from nodes 4.5 and 15.6);
* the reflection preserves this law (`strip_reflect`, by the contraction of two laws on three independent
  paths, from nodes 5.2, 15.5 and 15.7);
* the gaps of the past and of the future are exchanged (`pockets_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **The two arms of the strip field.** -/
theorem strip_law (K : ℝ) (hK : narrow K) (z : ℝ) :
    HasLawOn (stripGff (dual K)) (fun h : Fld UnitHeight =>
      let a := stripFlow (dual K) z h
      let f := fun x : ℂ => (z : ℂ) + Complex.log (1+x)/π
      let h₀ := pullAdd hWin f (fun x => chi (dual K) * (π/2 + (1+x).arg)) h
      let h₁ := (incident a (-1)).inPocket (dual K) h₀
      let h₂ := pullAdd hWin (fun x => -x⁻¹) (fun x => 2 * chi (dual K) * x.arg) h₁
      (a, (graphPath (dual K) (incoming (dual K) a) h₂).map (incomingChart a)))
      (stripArms (dual K)) := by
  have H := par_near hK
  obtain ⟨h1, h2⟩ := arms_law H.flow H.land
  obtain ⟨hm, hl⟩ := N15_6.hasLawOn_strip K z fun x hx => N15_6.outgoing_mean H.flow.1 x hx
  rw [← hl] at h1 h2
  exact ⟨h1.comp_aemeasurable hm, (AEMeasurable.map_map_of_aemeasurable h1 hm).symm.trans h2⟩

/-- **Node 15.8**: exchange of the two directed strip arms. -/
theorem n15_8 (K : ℝ) (hK : narrow K) (z : ℝ) :
    let k := dual K
    HasLawOn (stripGff k) (fun h : Fld UnitHeight =>
      let a := stripFlow k z h
      let f := fun x : ℂ => (z : ℂ) + Complex.log (1+x)/π
      let h₀ := pullAdd hWin f (fun x => chi k * (π/2 + (1+x).arg)) h
      let h₁ := (incident a (-1)).inPocket k h₀
      let h₂ := pullAdd hWin (fun x => -x⁻¹) (fun x => 2 * chi k * x.arg) h₁
      (a, (graphPath k (incoming k a) h₂).map (incomingChart a))) (stripArms k) ∧
    (stripArms k).map reflectArms = stripArms k ∧
    ∀ᵐ a ∂stripArms k, reflectionPockets a :=
  ⟨strip_law K hK z, strip_reflect hK, pockets_ae hK⟩

end IGBlueprint.Lib.N15_8Fin
