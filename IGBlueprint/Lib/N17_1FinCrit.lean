import IGBlueprint.Lib.N17_1FinRim
import IGBlueprint.Lib.N17_1FinLaw

/-!
# Node 17.1: the split at the first visit

`crit_split`: the path glued from a past and a future satisfies the geometric clauses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

variable {A B p f : Curve}

theorem glue_undo (h : landed A) (hf : f.trace ⊆ closure half) (x : Curve) : glue (A, f) = f.map (undo (A, x)) :=
  glue_eq h hf

theorem glue_trace (h : landed A) (hf : f.trace ⊆ closure half) (x : Curve) :
    (glue (A, f)).trace = undo (A, x) '' f.trace := by
  rw [glue_undo h hf x, N6_4Fin.trace_map_on isClosed_closure.isCompact hf (undo_facts (a := (A, x)) h).1]

/-- **The future is read back from the glued path.** -/
theorem to_future (h : landed A) (hf : f.trace ⊆ closure half) (x : Curve) :
    (glue (A, f)).map (toFuture (A, x)) = f := by
  have hi := exists_inc h
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have e : toFuture (A, x) = down ∘ InverseOn (incomingChart A) (closure half) := by
    unfold toFuture
    rw [hi.old]; rfl
  have hc : ContinuousOn (toFuture (A, x)) (incomingChart A '' closure half) := by
    rw [e]
    exact cont_down.comp_continuousOn (N14_1.continuousOn_inverseOn hK hi.cont hi.strip.2)
  rw [glue_undo h hf x, N17_2Chart.map_map (K := closure half) (L := incomingChart A '' closure half) hK
    (hK.image_of_continuousOn hi.cont) hf (undo_facts (a := (A, x)) h).1
    (fun z hz => mem_image_of_mem _ (up_closure hz)) hc]
  refine (N17_2Chart.map_congr (g := id) hf fun z hz => ?_).trans (N1_1.map_id f)
  show toFuture (A, x) (incomingChart A (up z)) = z
  rw [e]
  show down (InverseOn (incomingChart A) (closure half) (incomingChart A (up z))) = z
  rw [N6_4Fin.inverseOn_eq hi.strip.2 (up_closure hz), down_up]

/-- The facts of a past, a future and their arms. -/
structure Fit (A B p f : Curve) : Prop where
  shape : Shape (A, inread (A, B)) B
  land : landed (reflectArms (A, inread (A, B))).1
  back : Back B
  past : PastOk A p
  fut : Front (wallB B) (alongRay .right) f
  half : f.trace ⊆ closure half
  meet : Meet p (glue (A, f))

theorem Fit.wall_sub (h : Fit A B p f) : (inread (A, B)).trace ⊆ (glue (A, f)).trace := by
  rw [glue_trace h.past.1 h.half (inread (A, B)), show (inread (A, B)).trace = incomingChart A '' B.trace from
    h.shape.second.1]
  rintro _ ⟨e, he, rfl⟩
  refine ⟨down e, h.fut.subL (h.back.trace.symm.subset ⟨e, Or.inr he, rfl⟩), ?_⟩
  show incomingChart A (up (down e)) = _
  rw [up_down]

/-- **The geometric clauses.** -/
theorem crit_split (h : Fit A B p f) : critSplit (p.join (glue (A, f))) (A, inread (A, B)) := by
  obtain ⟨h1, h2⟩ := h.meet.cut
  have hi := exists_inc h.past.1
  have hj := exists_inc h.land
  have hs := h.shape.second
  refine ⟨?_, h.past.1, hs.2.2.1, hs.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [N7_3Fin.trace_join (h.meet.finish.trans h.meet.start.symm)]
    exact Or.inl (h.meet.finish ▸ finish_mem p)
  · rw [h1]
    have hr := rim_of hi
    exact ⟨_, hr.comp ((arm_sub h.past.1).trans h.past.2.2.subL) (dom_off hi h.past.1 h.past.2.2),
      N6_6Region.base_closure hi.spec.1 hi.spec.2.1, hr.rim⟩
  · rw [h2]
    have hr := (rim_of hj).mirror
    rw [h.shape.past.1, image_image, show (fun x => stripMirror (stripMirror x)) = id from funext sm_invol,
      image_id] at hr
    refine ⟨_, hr.comp h.wall_sub ?_, ?_, hr.rim⟩
    · rw [glue_trace h.past.1 h.half (inread (A, B))]
      exact future_off h.shape h.back h.fut h.half hj
    · have h3 : ∀ S : Set Sph, pole ∈ smH '' closure S → pole ∈ closure (stripMirror '' S) := fun S hS => by
        rwa [smH.image_closure] at hS
      refine h3 _ ?_
      exact ⟨realPt (-1), N6_6Region.base_closure hj.spec.1 hj.spec.2.1, sm_mark⟩
  · rw [h1]; exact h.past.2.2.order
  · rw [h2, to_future h.past.1 h.half]
    have := h.fut.order
    rwa [← pathL_eq h.shape] at this

end IGBlueprint.Lib.N17_1Fin
