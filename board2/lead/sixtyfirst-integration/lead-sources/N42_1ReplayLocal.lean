import IGBlueprint.Lib.N42_1Replay
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N21_2FieldSequence

/-! Replayed chart transports can be composed on the half-plane.
Their output depends, for each fixed actual prior record, only on the
restriction of the original field to the active open image. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1ReplayLocal

open N42_1Replay N42_1OutwardCode

def composite (f : EventCode → ℂ → ℂ) : List EventCode → ℂ → ℂ
  | [] => id
  | e::l => f e ∘ composite f l

def correction (f : EventCode → ℂ → ℂ) (a : EventCode → ℂ → ℝ) : List EventCode → ℂ → ℝ
  | [] => fun _ => 0
  | e::l => fun z => a e (composite f l z)+correction f a l z

/-- The forward order of the inverse charts is exactly the order of
the physical event list. Under their actual conformal and continuity
properties, the replay is one field pullback with summed corrections. -/
theorem replay_pullAdd (k : ℝ) (b : Steps) (f : EventCode → ℂ → ℂ)
    (a : EventCode → ℂ → ℝ) (l : List EventCode)
    (hf : ∀ e∈l, DifferentiableOn ℂ (f e) H ∧ InjOn (f e) H ∧ MapsTo (f e) H H ∧ ContinuousOn (a e) H ∧
      ∀ g : HField, eventField k b (e,g)=pullAdd hWin (f e) (a e) g) :
    DifferentiableOn ℂ (composite f l) H ∧ InjOn (composite f l) H ∧
      MapsTo (composite f l) H H ∧ ContinuousOn (correction f a l) H ∧
      ∀ g : HField, l.foldl (fun h e => eventField k b (e,h)) g =
        pullAdd hWin (composite f l) (correction f a l) g := by
  induction l with
  | nil =>
    refine ⟨differentiableOn_id,Function.injective_id.injOn,mapsTo_id _,continuousOn_const,fun g => ?_⟩
    rw [List.foldl_nil]
    change g=pullAdd hWin id 0 g
    exact ((N4_6.pullAdd_id le_rfl 0 (fun _=>rfl) g).trans (N21_2.restrictField_self g)).symm
  | cons e l ih =>
    obtain ⟨hd,hi,hm,hc,hE⟩ := hf e (by simp)
    obtain ⟨h'd,h'i,h'm,h'c,h'F⟩ := ih (fun e he => hf e (List.mem_cons_of_mem _ he))
    refine ⟨hd.comp h'd h'm,hi.comp h'i h'm,hm.comp h'm,
      (hc.comp h'd.continuousOn h'm).add h'c,fun g => ?_⟩
    rw [List.foldl_cons,h'F,hE]
    exact N4_6FieldCompose.pullAdd_comp hd hi hm hc h'd h'i h'm h'c g

/-- A fixed conformal pullback through the active chart reads only the
original field's restriction to the image of the chart. -/
theorem pullAdd_active_restriction {C : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hC : C ≤ hWin) (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H (points C)) (ha : ContinuousOn a H) (g : HField) :
    pullAdd hWin f a g=pullAdd hWin f a (restrictField C g) := by
  have he := N4_6FieldCompose.pullAdd_comp
    (U:=hWin) (V:=C) (W:=hWin) (f:=fun z=>z) (g:=f) (a:=fun _=>0) (b:=a)
    differentiableOn_id Function.injective_id.injOn hC continuousOn_const hd hi hm ha g
  rw [N4_6.pullAdd_id hC _ (fun _=>rfl)] at he
  simp only [zero_add] at he
  change pullAdd hWin f a (restrictField C g)=pullAdd hWin f a g at he
  exact he.symm

/-- The same active pullback is measurable for the restriction
observation, so an active-only event may refine that observation. -/
theorem measurable_active_restriction {C : Window} {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hC : C ≤ hWin) (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H (points C)) (ha : ContinuousOn a H) :
    Measurable[observed (restrictField (U:=hWin) C)] (pullAdd hWin f a : HField → HField) := by
  have he : (pullAdd hWin f a : HField → HField)=
      (pullAdd hWin f a : Fld C → HField) ∘ restrictField C :=
    funext (pullAdd_active_restriction hC hd hi hm ha)
  rw [he]
  obtain ⟨P,_,hP,_,_⟩ := N4_6FieldCompose.pullAdd_rule (U:=C) (V:=hWin) hd hi hm ha
  have hM : Measurable (pullAdd hWin f a : Fld C → HField) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    simp only [hP]
    exact (N25_2.measurable_eval (P φ)).add_const _
  exact hM.comp (comap_measurable _)

end IGBlueprint.Lib.N42_1ReplayLocal

#print axioms IGBlueprint.Lib.N42_1ReplayLocal.replay_pullAdd
#print axioms IGBlueprint.Lib.N42_1ReplayLocal.pullAdd_active_restriction
#print axioms IGBlueprint.Lib.N42_1ReplayLocal.measurable_active_restriction
