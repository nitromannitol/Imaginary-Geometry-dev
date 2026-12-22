import IGBlueprint.Lib.N34_3_CoordBack

/-!
# Node 34.3: the plane field from two successive pullbacks

A lens field followed by the pocket chart is one pullback of the plane field, so the plane
field on the image of the composed map is the pullback of the pocket field by the inverse.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N34_3

open IGBlueprint

theorem restrictField_eq_pullAdd_back {V U T : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (points V)) (hfi : InjOn f (points V))
    (ha : ContinuousOn a (points V)) (hfm : MapsTo f (points V) (points T))
    (hU : points U = f '' points V) (h : Fld T) :
    restrictField U h =
      pullAdd U (Function.invFunOn f (points V))
        (fun w => -a (Function.invFunOn f (points V) w)) (pullAdd V f a h) := by
  have e := restrictField_eq_coordField_back (-1) hf hfi ha hfm hU h
  unfold coordField at e
  simpa only [neg_neg, one_mul] using e

theorem restrictField_eq_of_two_pullbacks {U : Window} {e l : ℂ → ℂ} {ae al : ℂ → ℝ}
    (he : DifferentiableOn ℂ e (points hWin)) (hei : InjOn e (points hWin))
    (hae : ContinuousOn ae (points hWin))
    (hl : DifferentiableOn ℂ l (points hWin)) (hli : InjOn l (points hWin))
    (hal : ContinuousOn al (points hWin)) (hlm : MapsTo l (points hWin) (points hWin))
    (hU : points U = (e ∘ l) '' points hWin) (h : Fld ⊤) :
    restrictField U h =
      pullAdd U (Function.invFunOn (e ∘ l) (points hWin))
        (fun w => -(ae (l (Function.invFunOn (e ∘ l) (points hWin) w)) +
          al (Function.invFunOn (e ∘ l) (points hWin) w)))
        (pullAdd hWin l al (pullAdd hWin e ae h)) := by
  have htop : MapsTo e (points hWin) (points (⊤ : Window)) := fun _ _ => trivial
  rw [N4_6FieldCompose.pullAdd_comp he hei htop hae hl hli hlm hal]
  exact restrictField_eq_pullAdd_back (T := (⊤ : Window)) (f := e ∘ l) (a := fun z => ae (l z) + al z)
    (he.comp hl hlm) (hei.comp hli hlm) ((hae.comp hl.continuousOn hlm).add hal)
    (fun _ _ => trivial) hU h

end IGBlueprint.Lib.N34_3

end
