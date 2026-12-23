import IGBlueprint.Lib.N15_8FinWalk

/-!
# Node 15.8: the walls of the gaps under the reflection

For a pair `a` of the shape of the strip arms, `turnMap a` carries the left wall `pathL a` of the future
gaps of `a` onto the left wall of the past gaps of the reflected pair, and the positive ray onto itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- The first arm is landed, the second one is read from a good path which misses the negative rational
points. -/
structure Shape (a : Arms) (E : Curve) : Prop where
  land : landed a.1
  good : Good E
  miss : ∀ x : ℚ, (x : ℝ) < 0 → realPt (x : ℝ) ∉ E.trace
  eq : a.2 = E.map (incomingChart a.1)

/-- The chart of the left domain, moved by the old mark. -/
def undo (a : Arms) : SphereMap := incomingChart a.1 ∘ up

/-- The reflected chart. -/
def turnMap (a : Arms) : SphereMap := stripMirror ∘ undo a

/-- The left wall of the future gaps. -/
def pathL (a : Arms) : Curve := (futureLeft a).map (translate (-(oldEnd a.1 : ℂ)))

variable {a : Arms} {E E' : Curve}

theorem unroll_eq (h : landed a.1) : unroll a = undo a := by
  unfold unroll undo
  rw [(exists_inc h).old]
  rfl

theorem undo_facts (h : landed a.1) : ContinuousOn (undo a) (closure half) ∧
    InjOn (undo a) (closure half) ∧ MapsTo (undo a) (closure half) (closure half) ∧
    undo a (pt 0) = realPt (-1) ∧ undo a pole = pt 0 := by
  have hi := exists_inc h
  refine ⟨hi.cont.comp cont_up.continuousOn fun _ hz => up_closure hz,
    hi.strip.2.comp inj_up.injOn fun _ hz => up_closure hz, fun _ hz => hi.maps (up_closure hz), ?_, ?_⟩
  · show incomingChart a.1 (up (pt 0)) = _
    rw [up_zero, hi.mark_one]
  · show incomingChart a.1 (up pole) = _
    rw [up_pole, hi.pole']

theorem turn_facts (h : landed a.1) : ContinuousOn (turnMap a) (closure half) ∧
    InjOn (turnMap a) (closure half) ∧ MapsTo (turnMap a) (closure half) (closure half) ∧
    turnMap a (pt 0) = pole ∧ turnMap a pole = pt 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := undo_facts h
  refine ⟨sm_cont.comp_continuousOn h1, sm_inj.comp_injOn h2, fun _ hz => sm_closure (h3 hz), ?_, ?_⟩
  · show stripMirror (undo a (pt 0)) = _
    rw [h4, sm_mark]
  · show stripMirror (undo a pole) = _
    rw [h5, sm_zero]

namespace Shape

variable (h : Shape a E)
include h

theorem second : a.2.trace = incomingChart a.1 '' E.trace ∧ a.2.trace ⊆ closure half ∧
    a.2.start = a.1.finish ∧ a.2.finish = pt 0 := by
  have hi := exists_inc h.land
  have h1 : a.2.trace = incomingChart a.1 '' E.trace := by
    rw [h.eq, N6_4Fin.trace_map_on isClosed_closure.isCompact h.good.2.2.2 hi.cont]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; rintro _ ⟨z, hz, rfl⟩; exact hi.maps (h.good.2.2.2 hz)
  · rw [h.eq, N6_4Fin.start_map_on h.good.2.2.2 hi.cont, h.good.2.1, hi.zero]
  · rw [h.eq, N6_4Fin.finish_map_on h.good.2.2.2 hi.cont, h.good.2.2.1, hi.pole']

/-- The first arm of the reflected pair. -/
theorem past : (reflectArms a).1.trace = stripMirror '' a.2.trace ∧
    (reflectArms a).1.finish = stripMirror a.1.finish := by
  obtain ⟨-, h2, h3, -⟩ := h.second
  have ht : a.2.rev.trace ⊆ closure half := by rw [N14_1.trace_rev_eq]; exact h2
  constructor
  · show (a.2.rev.map stripMirror).trace = _
    rw [N6_3Fin.map_trace_of sm_cont, N14_1.trace_rev_eq]
  · show (a.2.rev.map stripMirror).finish = _
    rw [N6_4Fin.finish_map_on ht sm_cont.continuousOn, N31_6.finish_rev, h3]

theorem ends : ∃ x < -1, a.1.finish = realPt x ∧ (reflectArms a).1.finish = realPt ((x + 1)⁻¹ - 1) ∧
    (x + 1)⁻¹ - 1 < -1 := by
  obtain ⟨x, hx, hf⟩ := (lands_of h.land).finish
  have hx' : x < -1 := hx
  refine ⟨x, hx', hf.symm, ?_, ?_⟩
  · rw [h.past.2, ← hf, sm_real hx'.ne]
  · have : (x + 1)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    linarith

/-- The path of the second arm misses `(0,1]`. -/
theorem clear (hl : landed (reflectArms a).1) {z : Sph} (h1 : z ∈ realPt '' Icc 0 1)
    (h2 : z ∈ E.trace) : z = pt 0 := by
  have hi := exists_inc h.land
  obtain ⟨x, hx, hf, hf', hy⟩ := h.ends
  by_contra hne
  have hz : z ∈ closure half := h.good.2.2.2 h2
  obtain ⟨w, hw, he⟩ : incomingChart a.1 z ∈ realPt '' Icc x (-1) := by
    rw [← hi.low hf]; exact mem_image_of_mem _ h1
  have hwx : w ≠ x := by
    rintro rfl
    refine hne (hi.strip.2 hz (by rw [pt_zero']; exact N9_8.realPt_mem_closure_half 0) ?_)
    rw [← he, hi.zero, hf]
  have hm : stripMirror (realPt w) ∈ (reflectArms a).1.trace := by
    rw [h.past.1, h.second.1, he]
    exact ⟨_, ⟨z, h2, rfl⟩, rfl⟩
  have hL := lands_of hl
  rcases hw.2.lt_or_eq with h3 | h3
  · rw [sm_real h3.ne] at hm
    have h4 : (w + 1)⁻¹ < (x + 1)⁻¹ :=
      (inv_lt_inv_of_neg (by linarith) (by linarith)).2 (by linarith [lt_of_le_of_ne hw.1 hwx.symm])
    rcases hL.cases hm with h5 | h5 | ⟨u, hu, h5⟩
    · rw [hf'] at h5
      have := N9_8.realPt_injective h5
      linarith
    · exact N15_6P.realPt_not_half _ h5
    · have := N9_8.realPt_injective h5
      have hu' : (0 : ℝ) ≤ u := hu
      linarith
  · rw [h3, sm_mark] at hm
    rcases hL.cases hm with h5 | h5 | ⟨u, hu, h5⟩
    · rw [hf'] at h5; exact OnePoint.coe_ne_infty _ h5.symm
    · exact not_pole_half h5
    · exact OnePoint.coe_ne_infty _ h5

theorem back_path : a.2.map (InverseOn (incomingChart a.1) (closure half)) = E := by
  have hi := exists_inc h.land
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  rw [h.eq, N17_2Chart.map_map (K := closure half) (L := incomingChart a.1 '' closure half) hK
    (hK.image_of_continuousOn hi.cont) h.good.2.2.2 hi.cont (mapsTo_image _ _)
    (N14_1.continuousOn_inverseOn hK hi.cont hi.strip.2)]
  refine (N17_2Chart.map_congr (g := id) h.good.2.2.2 fun z hz => ?_).trans (N1_1.map_id E)
  exact N6_4Fin.inverseOn_eq hi.strip.2 hz

/-- **The left wall of the future gaps.** -/
theorem wall_facts (hl : landed (reflectArms a).1) : (pathL a).Simple ∧
    (pathL a).trace = down '' (realPt '' Icc 0 1 ∪ E.trace) ∧ (pathL a).trace ⊆ closure half ∧
    (pathL a).start = pt 0 ∧ (pathL a).finish = pole := by
  obtain ⟨p1, p2, p3, p4⟩ := piece_facts
  obtain ⟨j1, j2, j3, j4⟩ := join_facts p1 h.good.1 (by rw [p4, h.good.2.1, pt_zero'])
    fun z hz hz' => by rw [h.good.2.1]; exact h.clear hl (p2 ▸ hz) hz'
  have e : pathL a = ((linePiece 1 0).join E).map down := by
    unfold pathL futureLeft
    rw [h.back_path, (exists_inc h.land).old]
    rfl
  have hs : ((linePiece 1 0).join E).trace ⊆ closure half := by
    rw [j2, p2]
    refine union_subset ?_ h.good.2.2.2
    rintro _ ⟨s, -, rfl⟩
    exact N9_8.realPt_mem_closure_half s
  have ht : (pathL a).trace = down '' (realPt '' Icc 0 1 ∪ E.trace) := by
    rw [e, N6_3Fin.map_trace_of cont_down, j2, p2]
  refine ⟨by rw [e]; exact simple_down j1 hs, ht, ?_, ?_, ?_⟩
  · rw [ht, ← p2, ← j2]; rintro _ ⟨z, hz, rfl⟩; exact down_closure (hs hz)
  · rw [e, N6_4Fin.start_map_on hs cont_down.continuousOn, j3, p3, down_real, sub_self, pt_zero']
  · rw [e, N6_4Fin.finish_map_on hs cont_down.continuousOn, j4, h.good.2.2.1, down_pole]

/-- **The left wall is carried onto the left wall.** -/
theorem wall_image (hl : landed (reflectArms a).1) :
    (escaping (reflectArms a).1).trace = turnMap a '' (pathL a).trace := by
  obtain ⟨x, hx, hf, hf', hy⟩ := h.ends
  have hL := lands_of hl
  have hLand : N15_6P.Land (reflectArms a).1 ((x + 1)⁻¹ - 1) :=
    ⟨hL.simple, hL.start, hf', hy, hL.before⟩
  rw [esc_trace hLand, h.past.1, (h.wall_facts hl).2.1, h.second.1, ← image_comp, ← image_comp,
    show turnMap a ∘ down = stripMirror ∘ incomingChart a.1 from funext fun z => by
      show stripMirror (incomingChart a.1 (up (down z))) = _
      rw [up_down]; rfl,
    image_union, image_comp stripMirror _ (realPt '' Icc 0 1), (exists_inc h.land).low hf,
    image_comp stripMirror _ E.trace, union_comm]
  congr 1
  ext z
  constructor
  · rintro (rfl | ⟨y, hy', rfl⟩)
    · exact ⟨_, ⟨-1, ⟨hx.le, le_rfl⟩, rfl⟩, sm_mark⟩
    · have hy1 : y ≤ (x + 1)⁻¹ - 1 := hy'
      have hy2 : y + 1 < 0 := by linarith
      refine ⟨_, ⟨(y + 1)⁻¹ - 1, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have h1 : (x + 1)⁻¹⁻¹ ≤ (y + 1)⁻¹ :=
          (inv_le_inv_of_neg (inv_lt_zero.2 (by linarith)) hy2).2 (by linarith)
        rw [inv_inv] at h1
        linarith
      · have := inv_lt_zero.2 hy2
        linarith
      · rw [← sm_real (by linarith), sm_invol]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw.2.lt_or_eq with h3 | h3
    · refine Or.inr ⟨_, ?_, (sm_real h3.ne).symm⟩
      have h1 : (w + 1)⁻¹ ≤ (x + 1)⁻¹ :=
        (inv_le_inv_of_neg (by linarith) (by linarith)).2 (by linarith [hw.1])
      show (w + 1)⁻¹ - 1 ≤ (x + 1)⁻¹ - 1
      linarith
    · rw [h3, sm_mark]; exact Or.inl rfl

omit h in
/-- **The positive ray is carried onto itself.** -/
theorem ray_image (h : landed a.1) :
    (alongRay .right).trace = turnMap a '' (alongRay .right).trace := by
  have e : turnMap a '' (alongRay .right).trace = stripMirror '' (realPt '' Icc (-1) 0) := by
    rw [← (exists_inc h).high, ← image_comp]; rfl
  rw [e, N7_3Fin.alongRay_trace]
  ext z
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨_, ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩, sm_mark⟩
    · have hy1 : 0 ≤ y := by simpa [Side.sign] using hy
      refine ⟨_, ⟨(y + 1)⁻¹ - 1, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have := inv_pos.2 (show 0 < y + 1 by linarith)
        linarith
      · have := inv_le_one_of_one_le₀ (show 1 ≤ y + 1 by linarith)
        linarith
      · rw [← sm_real (by linarith), sm_invol]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw.1.lt_or_eq with h3 | h3
    · refine Or.inr ⟨_, ?_, (sm_real h3.ne').symm⟩
      have := (one_le_inv₀ (show 0 < w + 1 by linarith)).2 (by linarith [hw.2])
      show 0 ≤ (1 : ℝ) * ((w + 1)⁻¹ - 1)
      linarith
    · rw [← h3, sm_mark]; exact Or.inl rfl

end Shape

end IGBlueprint.Lib.N15_8Fin
