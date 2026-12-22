import IGBlueprint.Lib.N17_1FinBet

/-!
# Node 17.1: the two interior boundaries

`rim_of`: the pocket of an arm is a component of the complement whose interior boundary is the arm.
`future_off`: the reflected pocket misses the future.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open InteractingSLE (leftSideOf betweenComponents)

local notation "I" => unitInterval

/-- `D` is a component of the half-plane off `A` with interior boundary `A`. -/
structure Rim (A D : Set Sph) : Prop where
  region : IsRegion D
  sub : D ⊆ half \ A
  closed : closure D ∩ (half \ A) ⊆ D
  rim : frontier D ∩ half = A ∩ half

theorem Rim.comp {A D P : Set Sph} (h : Rim A D) (hP : A ⊆ P) (hd : Disjoint D P) : IsComp (half \ P) D := by
  obtain ⟨z, hz⟩ := h.region.2.1
  have h1 : D ⊆ half \ P := fun w hw => ⟨(h.sub hw).1, Set.disjoint_left.1 hd hw⟩
  refine ⟨z, h1 hz, (h.region.2.isPreconnected.subset_connectedComponentIn hz h1).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closure D)ᶜ) h.region.1
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_)
    ⟨z, mem_connectedComponentIn (h1 hz), hz⟩
  by_cases hc : w ∈ closure D
  · have h2 := connectedComponentIn_subset _ _ hw
    exact Or.inl (h.closed ⟨hc, h2.1, fun h => h2.2 (hP h)⟩)
  · exact Or.inr hc

/-- A connected set off `A` which meets `D` lies in `D`. -/
theorem Rim.absorb {A D S : Set Sph} (h : Rim A D) (hS : IsPreconnected S) (h1 : S ⊆ half \ A)
    (h2 : (S ∩ D).Nonempty) : S ⊆ D := by
  refine hS.subset_left_of_subset_union (v := (closure D)ᶜ) h.region.1
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) h2
  by_cases hc : w ∈ closure D
  · exact Or.inl (h.closed ⟨hc, h1 hw⟩)
  · exact Or.inr hc

/-- **The pocket of an arm.** -/
theorem rim_of {A : Curve} {q : Pocket} (h : Inc A q) : Rim A.trace (onSphere q.dom) := by
  have hs := h.spec.1
  refine ⟨N6_6Region.dom_region hs, N6_6Region.dom_in hs, N6_6Region.dom_closed hs, ?_⟩
  have ho := (N6_6Region.dom_region hs).1
  ext z
  constructor
  · rintro ⟨hz, hzh⟩
    rw [ho.frontier_eq] at hz
    exact ⟨by_contra fun hn => hz.2 (N6_6Region.dom_closed hs ⟨hz.1, hzh, hn⟩), hzh⟩
  · rintro ⟨hz, hzh⟩
    refine ⟨?_, hzh⟩
    rw [ho.frontier_eq]
    refine ⟨?_, fun hd => (N6_6Region.dom_in hs hd).2 hz⟩
    have h0 : q.first = 0 := by
      have e1 : q.chart (pt 0) = pt 0 := by
        have := h.pole'
        rw [h.eq] at this
        change q.chart (exchange pole) = pt 0 at this
        rwa [N6_3.exchange_pole] at this
      have e2 : A.run q.first = A.run 0 := by
        rw [← hs.2.2.2.2.1.1.2.1, e1]; exact h.land.start.symm
      exact h.land.simple ⟨hs.1, hs.2.1.le.trans hs.2.2.1⟩ ⟨le_rfl, zero_le_one⟩ e2
    have hb := hs.2.2.2.2.2.2.2.1
    have harc : q.arc A = A := by
      show A.part q.first q.last = A
      rw [h0, h.last]; exact StrongMarkov.part_zero_one' A
    rw [harc] at hb
    obtain ⟨t, ht, rfl⟩ := hz
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [show A.run 0 = pt 0 from h.land.start] at hzh
      exact N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact hzh)
    have ht1 : t ≠ 1 := by
      rintro rfl
      obtain ⟨y, -, hy⟩ := h.land.finish
      rw [show A.run 1 = realPt y from hy.symm] at hzh
      exact N7_3Fin.realPt_not_half y hzh
    have h1 : A.run t ∈ A.openTrace := ⟨t, ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, rfl⟩
    rw [← hb] at h1
    obtain ⟨_, ⟨s, -, rfl⟩, hs'⟩ := h1
    rw [← hs', ← N6_6Branch.closed_image hs]
    exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half s)

/-- The reflection as a homeomorphism. -/
def smH : Sph ≃ₜ Sph where
  toFun := stripMirror
  invFun := stripMirror
  left_inv := sm_invol
  right_inv := sm_invol
  continuous_toFun := sm_cont
  continuous_invFun := sm_cont

theorem smH_half : smH '' half = half :=
  Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact sm_half hz) fun z hz => ⟨_, sm_half hz, sm_invol z⟩

theorem Rim.mirror {A D : Set Sph} (h : Rim A D) : Rim (stripMirror '' A) (stripMirror '' D) := by
  have hd : smH '' (half \ A) = half \ (smH '' A) := by
    rw [image_sdiff smH.injective, smH_half]
  change Rim (smH '' A) (smH '' D)
  refine ⟨⟨smH.isOpenMap _ h.region.1, h.region.2.image _ smH.continuous.continuousOn⟩, ?_, ?_, ?_⟩
  · rw [← hd]; exact image_mono h.sub
  · rw [← hd, ← smH.image_closure, ← image_inter smH.injective]; exact image_mono h.closed
  · conv_lhs => rw [← smH_half]
    conv_rhs => rw [← smH_half]
    rw [← smH.image_frontier, ← image_inter smH.injective, ← image_inter smH.injective, h.rim]

section Future

variable {A B f : Curve}

theorem undo_wall (h : Shape (A, inread (A, B)) B) (hw : (wallB B).trace = down '' (realPt '' Icc 0 1 ∪ B.trace))
    {v : Sph} (hv : v ∈ closure half) :
    (undo (A, inread (A, B)) v ∈ (inread (A, B)).trace → v ∈ (wallB B).trace) ∧
      (v ∈ (wallB B).trace → undo (A, inread (A, B)) v ∈ half →
        undo (A, inread (A, B)) v ∈ (inread (A, B)).trace) := by
  have hi := exists_inc h.land
  have h1 : (inread (A, B)).trace = incomingChart A '' B.trace := h.second.1
  rw [h1, hw]
  constructor
  · rintro ⟨e, he, hx⟩
    have : e = up v := hi.strip.2 (h.good.2.2.2 he) (up_closure hv) hx
    exact ⟨e, Or.inr he, by rw [this, down_up]⟩
  · rintro ⟨e, he, rfl⟩ hh
    have e1 : undo (A, inread (A, B)) (down e) = incomingChart A e := by
      show incomingChart A (up (down e)) = _
      rw [up_down]
    rw [e1] at hh ⊢
    rcases he with he | he
    · exfalso
      obtain ⟨x, -, hf, -, -⟩ := h.ends
      have h2 := mem_image_of_mem (incomingChart A) he
      rw [hi.low hf] at h2
      obtain ⟨y, -, hy⟩ := h2
      rw [← hy] at hh
      exact N7_3Fin.realPt_not_half y hh
    · exact mem_image_of_mem _ he

/-- **The reflected pocket misses the future.** -/
theorem future_off (h : Shape (A, inread (A, B)) B) (hB : Back B)
    (hF : Front (wallB B) (alongRay .right) f) (hf : f.trace ⊆ closure half) {q : Pocket}
    (hq : Inc (reflectArms (A, inread (A, B))).1 q) :
    Disjoint (stripMirror '' onSphere q.dom) (undo (A, inread (A, B)) '' f.trace) := by
  set a := (A, inread (A, B)) with ha
  obtain ⟨u1, u2, u3, u4, u5⟩ := undo_facts (a := a) h.land
  have hR : Rim (inread (A, B)).trace (stripMirror '' onSphere q.dom) := by
    have h1 := (rim_of hq).mirror
    rwa [h.past.1, image_image, show (fun x => stripMirror (stripMirror x)) = id from funext sm_invol,
      image_id] at h1
  have hg := hB.wall
  rw [Set.disjoint_left]
  rintro _ hu ⟨v, hv, rfl⟩
  have hvc := hf hv
  have huh := (hR.sub hu).1
  have hvw : v ∉ (wallB B).trace := fun hm => (hR.sub hu).2 ((undo_wall h hB.trace hvc).2 hm huh)
  -- the point is in the half-plane
  have hup : ∀ s : ℝ, 0 < s → ∃ t < 0, -1 < t ∧ undo a (realPt s) = realPt t := fun s hs => by
    obtain ⟨t, h1, h2, h3, -⟩ := (exists_inc h.land).real (s := s + 1) (by linarith)
    exact ⟨t, h1, h3 (by linarith), by show incomingChart A (up (realPt s)) = _; rw [up_real, h2]⟩
  have hvh : v ∈ half := by
    rcases N5_2Fin.closure_half_cases' hvc with h1 | rfl | ⟨x, rfl⟩
    · exact h1
    · exact absurd (hg.2.2.1 ▸ finish_mem (wallB B)) hvw
    · exfalso
      rcases le_or_gt x 0 with hx | hx
      · exact hvw (hF.floorL.symm.subset ⟨show (x : ℂ) ∈ f.finiteTrace from hv, x, hx, rfl⟩).1
      · obtain ⟨t, -, -, ht⟩ := hup x hx
        rw [ht] at huh
        exact N7_3Fin.realPt_not_half t huh
  have ho := hF.order
  -- a gap at the point
  obtain ⟨C, ⟨hC, hvC, -⟩, -⟩ := ho.2.2.2.2.2.2.2.2.2.2.2.2 v ⟨hv, fun hz => hvw hz.1⟩
  obtain ⟨⟨g, hgc⟩, ⟨V, ⟨z, hz, -, -, hVe⟩, hCV⟩, hp1, hp2, hfr, -⟩ := hC
  have hCsub : C.U ⊆ half \ (wallB B).trace := by
    rw [hCV, hVe]
    rintro _ ⟨w, hw, rfl⟩
    have h1 := connectedComponentIn_subset _ _ hw
    exact ⟨⟨w, h1.1, rfl⟩, fun hm => h1.2 (Or.inr hm)⟩
  have hCc : IsPreconnected C.U := hgc.1.1.1.2.1.2.isPreconnected
  -- a free point of the floor
  obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ ((alongRay .right).between C.leave C.enter).trace, y ∉ (wallB B).trace := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m1, m2, m3⟩ := hp2
    obtain ⟨l1, l2⟩ := N17_2Step.firstTime_spec m1
    obtain ⟨e1, e2⟩ := N17_2Step.firstTime_spec m2
    have hlt : (alongRay .right).firstTime {C.leave} < (alongRay .right).firstTime {C.enter} := by
      refine lt_of_le_of_ne m3 fun he => ?_
      have h1 : C.leave = C.enter := by rw [← l2, ← e2, he]
      rw [← hgc.1.2.1, ← hgc.1.2.2] at h1
      exact OnePoint.infty_ne_coe _ (hgc.2 N17_2Chart.pole_mem
        (show pt 0 ∈ closure half by rw [← N7_3Fin.realPt_zero]; exact N9_8.realPt_mem_closure_half 0) h1)
    refine ho.2.2.2.2.2.1 _ (N4_5B.simple_part ho.2.1 l1.1 hlt e1.2) fun w hw => ⟨hcon w hw, ?_⟩
    have h2 : w ∈ (alongRay .right).run '' _ := N15_1.trace_part (alongRay .right) l1.1 hlt.le e1.2 ▸ hw
    obtain ⟨s, -, rfl⟩ := h2
    exact N9_8.run_mem_trace _ s
  have hyC : y ∈ closure C.U := frontier_subset_closure (hfr.symm.subset (Or.inr hy1))
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 < x ∧ y = realPt x := by
    have h1 : y ∈ (alongRay .right).trace := by
      obtain ⟨l1, -⟩ := N17_2Step.firstTime_spec hp2.1
      obtain ⟨e1, -⟩ := N17_2Step.firstTime_spec hp2.2.1
      have h2 : y ∈ (alongRay .right).run '' _ := N15_1.trace_part (alongRay .right) l1.1 hp2.2.2 e1.2 ▸ hy1
      obtain ⟨s, -, rfl⟩ := h2
      exact N9_8.run_mem_trace _ s
    rcases N5_2Fin.closure_half_cases' (ho.2.2.2.1.2.2 h1) with h2 | rfl | ⟨x, rfl⟩
    · exfalso
      rw [N7_3Fin.alongRay_trace] at h1
      rcases h1 with rfl | ⟨s, -, rfl⟩
      · exact N17_2Comp.pole_not_mem_half h2
      · exact N7_3Fin.realPt_not_half _ h2
    · exact absurd (hg.2.2.1 ▸ finish_mem (wallB B)) hy2
    · refine ⟨x, lt_of_le_of_ne (ray_mem.1 h1) ?_, rfl⟩
      rintro rfl
      exact hy2 (by rw [N7_3Fin.realPt_zero, ← hg.2.1]; exact start_mem _)
  -- the image of the gap lies in the reflected pocket
  set S := insert v C.U with hS
  have hSc : IsPreconnected S := hCc.subset_closure (subset_insert _ _) (insert_subset hvC subset_closure)
  have hSh : S ⊆ half \ (wallB B).trace := insert_subset ⟨hvh, hvw⟩ hCsub
  have hScl : S ⊆ closure half := fun w hw => subset_closure (hSh hw).1
  have himg : undo a '' S ⊆ half \ (inread (A, B)).trace := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, fun hm => (hSh hw).2 ((undo_wall h hB.trace (hScl hw)).1 hm)⟩
    have h1 : up w ∈ half := up_half (hSh hw).1
    have h2 := (exists_inc h.land).strip.1.1.1.2.2.1.mapsTo h1
    exact (N6_6Region.dom_in (exists_inc h.land).spec.1 h2).1
  have h3 := hR.absorb (hSc.image _ (u1.mono hScl)) himg ⟨_, mem_image_of_mem _ (mem_insert _ _), hu⟩
  have h4 : undo a (realPt x) ∈ closure (stripMirror '' onSphere q.dom) := by
    refine closure_mono ((image_mono (subset_insert _ _)).trans h3) ?_
    exact (u1.mono (closure_mono fun w hw => (hCsub hw).1)).image_closure (mem_image_of_mem _ hyC)
  obtain ⟨t, ht0, ht1, ht⟩ := hup x hx
  rw [ht] at h4
  have h5 : stripMirror (realPt t) ∈ closure (onSphere q.dom) := by
    have h6 : smH '' closure (onSphere q.dom) = closure (smH '' onSphere q.dom) := smH.image_closure _
    change realPt t ∈ closure (smH '' onSphere q.dom) at h4
    rw [← h6] at h4
    obtain ⟨w, hw, he⟩ := h4
    rw [← he]; show stripMirror (stripMirror w) ∈ _; rw [sm_invol]; exact hw
  rw [sm_real (by linarith)] at h5
  refine N9_8.not_mem_closure hq.spec.1 hq.side (sub_pos.2 ((one_lt_inv₀ (by linarith)).2 (by linarith))) ?_ h5
  rw [h.past.1, ← sm_real (by linarith)]
  rintro ⟨w, hw, he⟩
  rw [sm_inj he, ← ht] at hw
  exact hy2 ((undo_wall h hB.trace (N9_8.realPt_mem_closure_half x)).1 hw)

end Future

end IGBlueprint.Lib.N17_1Fin
