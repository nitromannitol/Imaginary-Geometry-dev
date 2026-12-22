import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.PlaneTurn

/-!
# Node 34.3: undoing an inverse chart pullback

On the image of a univalent map the field is the pullback of its chart pullback by the
inverse map. This is the pointwise part of the recovery step `hrec` of `off_transport`.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

theorem restrictField_eq_coordField_back {V U T : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (σ : ℝ)
    (hf : DifferentiableOn ℂ f (points V)) (hfi : InjOn f (points V))
    (ha : ContinuousOn a (points V)) (hfm : MapsTo f (points V) (points T))
    (hU : points U = f '' points V) (h : Fld T) :
    restrictField U h =
      coordField U (Function.invFunOn f (points V))
        (fun w => -a (Function.invFunOn f (points V) w)) σ (coordField V f a σ h) := by
  set g := Function.invFunOn f (points V) with hg
  have hUT : U ≤ T := fun w hw => by
    have hw' : w ∈ f '' points V := hU ▸ (hw : w ∈ points U)
    obtain ⟨v, hv, rfl⟩ := hw'
    exact hfm hv
  have hmem : ∀ w ∈ points U, ∃ v ∈ points V, f v = w := fun w hw => by rw [hU] at hw; exact hw
  have hgm : MapsTo g (points U) (points V) := fun w hw => Function.invFunOn_mem (hmem w hw)
  have hfg : ∀ w ∈ points U, f (g w) = w := fun w hw => Function.invFunOn_eq (hmem w hw)
  have hleft : ∀ v ∈ points V, g (f v) = v := fun v hv => hfi.leftInvOn_invFunOn hv
  have hgd : DifferentiableOn ℂ g (points U) := by
    rw [hU]
    exact SmallGammaGeodesics.CC.differentiableOn_leftInv V.isOpen hf hfi hleft
  have hgi : InjOn g (points U) := fun x hx y hy e => by
    rw [← hfg x hx, ← hfg y hy, e]
  have hb : ContinuousOn (fun w => -a (g w)) (points U) :=
    (ha.comp hgd.continuousOn hgm).neg
  rw [IGBlueprint.Lib.N14_1.coordField_comp_on (j := id) (c := fun _ => (0 : ℝ)) σ hf hfi
    hfm ha hgd hgi hgm hb (fun w hw => hfg w hw) (fun w _ => add_neg_cancel _)]
  unfold coordField
  have e : (fun _ : ℂ => -σ * (0 : ℝ)) = fun _ => (0 : ℝ) := by simp
  rw [e, IGBlueprint.Lib.N21_2.pullAdd_id_restrict hUT]

end IGBlueprint.Lib.N34_3

end
