import IGBlueprint.Lib.N34_4RoomEndsDefs
import InteractingSLE.Spec.Supplement.S7ArcUnion

/-! # 34.4 `room_ends`: what lies between the two cuts is the room. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1

/-- The band between the two cuts of a room lies in the room. -/
theorem room_between (a c : Passage) (ha : a.line) (hc : c.line) (hac : Above a.pos c.pos)
    (D : Set ℂ) (hD : IsComp (a.gapRegion c) D) (c0 c1 : ℂ) (s0 s1 t0 t1 : ℝ)
    (hr : RoomCorners a c D c0 c1 s0 s1 t0 t1) (V0 W0 V1 W1 : Set ℂ)
    (h0 : CutSides a c s0 t0 V0 W0) (h1 : CutSides a c s1 t1 V1 W1) :
    a.gapRegion c ∩ W0 ∩ V1 ⊆ D := by
  rintro u ⟨⟨huG, huW⟩, huV⟩
  have pa := N29_5.properLine_of_line ha
  have pc := N29_5.properLine_of_line hc
  set G := a.gapRegion c with hGdef
  have hG : IsOpen G := pa.sides.1.inter pc.sides.2.1
  have hna : ∀ v, a.pos v ∉ G := fun v h => N29_5.notMem_of_mem_up pa h.1 ⟨v, rfl⟩
  have hnc : ∀ v, c.pos v ∉ G := fun v h => N29_5.notMem_of_mem_down pc h.2 ⟨v, rfl⟩
  set J : Set ℂ := a.pos '' Icc s0 s1 ∪ c.pos '' Icc t0 t1 with hJdef
  -- the two arcs make a closed curve
  have hJ : LQGMetric.JordanMap.IsJordanCurve J := by
    set A : unitInterval → ℂ := fun w => a.pos (s0 + (w : ℝ) * (s1 - s0)) with hA
    set B : unitInterval → ℂ := fun w => c.pos (t0 + (w : ℝ) * (t1 - t0)) with hB
    have hs : 0 < s1 - s0 := sub_pos.2 hr.s_lt
    have ht : 0 < t1 - t0 := sub_pos.2 hr.t_lt
    have param : ∀ (f : ℝ → ℂ) (p q : ℝ), p < q →
        range (fun w : unitInterval => f (p + (w : ℝ) * (q - p))) = f '' Icc p q := by
      intro f p q hpq
      have hq : 0 < q - p := sub_pos.2 hpq
      apply Subset.antisymm
      · rintro _ ⟨w, rfl⟩
        refine mem_image_of_mem _ ⟨?_, ?_⟩
        · nlinarith [w.2.1]
        · nlinarith [w.2.2]
      · rintro _ ⟨v, hv, rfl⟩
        refine ⟨⟨(v - p) / (q - p), div_nonneg (sub_nonneg.2 hv.1) hq.le,
          (div_le_one hq).2 (by linarith [hv.2])⟩, ?_⟩
        dsimp only
        rw [div_mul_cancel₀ _ hq.ne']
        congr 1
        ring
    have hrA : range A = a.pos '' Icc s0 s1 := param a.pos s0 s1 hr.s_lt
    have hrB : range B = c.pos '' Icc t0 t1 := param c.pos t0 t1 hr.t_lt
    have hAc : Continuous A := pa.cont.comp (by fun_prop)
    have hBc : Continuous B := pc.cont.comp (by fun_prop)
    have hAi : Function.Injective A := fun v w h => by
      have := pa.inj h
      exact Subtype.ext (mul_right_cancel₀ hs.ne' (by linarith))
    have hBi : Function.Injective B := fun v w h => by
      have := pc.inj h
      exact Subtype.ext (mul_right_cancel₀ ht.ne' (by linarith))
    have hA0 : A 0 = c0 := by simp [hA, hr.a0]
    have hA1 : A 1 = c1 := by
      have : s0 + (1 : ℝ) * (s1 - s0) = s1 := by ring
      simp only [hA, Set.Icc.coe_one, this, hr.a1]
    have hB0 : B 0 = c0 := by simp [hB, hr.b0]
    have hB1 : B 1 = c1 := by
      have : t0 + (1 : ℝ) * (t1 - t0) = t1 := by ring
      simp only [hB, Set.Icc.coe_one, this, hr.b1]
    have hAB : range A ∩ range B = {A 0, A 1} := by
      rw [hA0, hA1]
      apply Subset.antisymm
      · rintro z ⟨hz1, hz2⟩
        rw [hrA] at hz1
        rw [hrB] at hz2
        obtain ⟨v, hv, rfl⟩ := hz1
        obtain ⟨w, hw, e⟩ := hz2
        rcases eq_or_lt_of_le hv.1 with h | h
        · exact Or.inl (h ▸ hr.a0)
        rcases eq_or_lt_of_le hv.2 with h' | h'
        · exact Or.inr (h' ▸ hr.a1)
        rcases eq_or_lt_of_le hw.1 with k | k
        · left
          rw [← e, ← k, hr.b0]
        rcases eq_or_lt_of_le hw.2 with k' | k'
        · right
          rw [mem_singleton_iff, ← e, k', hr.b1]
        exact (hr.apart.le_bot ⟨mem_image_of_mem a.pos ⟨h, h'⟩, ⟨w, ⟨k, k'⟩, e⟩⟩).elim
      · rintro z (rfl | rfl)
        · exact ⟨⟨0, hA0⟩, ⟨0, hB0⟩⟩
        · exact ⟨⟨1, hA1⟩, ⟨1, hB1⟩⟩
    rw [hJdef, ← hrA, ← hrB]
    exact InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs hAc hAi hBc hBi
      (by rw [hA0, hB0]) (by rw [hA1, hB1]) hAB
  obtain ⟨x₁, -, x₀, -, hbdd, -, -, hsplit, -, -⟩ := InteractingSLE.jordan_curve_components hJ
  -- the lower end of the first line is outside
  set R : Set ℂ := a.pos '' Iio s0 with hR
  have hRJ : R ⊆ Jᶜ := by
    rintro _ ⟨v, hv, rfl⟩ (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
    · have := pa.inj e
      exact absurd (hw.1.trans this.le) (not_le.2 hv)
    · rcases eq_or_lt_of_le hw.1 with k | k
      · have : a.pos s0 = a.pos v := by rw [hr.a0, ← hr.b0, ← e, ← k]
        exact absurd (pa.inj this) (ne_of_gt hv)
      · exact h0.disj.le_bot ⟨h0.a_lo v hv, e ▸ h0.b_hi w k⟩
  have hRc : IsPreconnected R := isPreconnected_Iio.image _ pa.cont.continuousOn
  have hR0 : R ⊆ connectedComponentIn Jᶜ x₀ := by
    obtain ⟨w, hw⟩ : R.Nonempty := ⟨a.pos (s0 - 1), mem_image_of_mem _ (sub_one_lt s0)⟩
    have hw' : w ∈ connectedComponentIn Jᶜ x₁ ∪ connectedComponentIn Jᶜ x₀ := hsplit ▸ hRJ hw
    have hRw := hRc.subset_connectedComponentIn hw hRJ
    rcases hw' with h | h
    · rw [← connectedComponentIn_eq h] at hRw
      obtain ⟨r, hr'⟩ := hbdd.subset_closedBall 0
      obtain ⟨v, hv1, hv2⟩ := ((pa.lo.eventually (eventually_lt_atBot (-r))).and
        (eventually_lt_atBot s0)).exists
      have := hr' (hRw (mem_image_of_mem _ hv2))
      rw [mem_closedBall, dist_zero_right] at this
      have h1 := (abs_re_le_norm (a.pos v)).trans this
      rw [abs_le] at h1
      exact absurd h1.1 (not_le.2 hv1)
    · rwa [← connectedComponentIn_eq h] at hRw
  -- a part of the gap with its edge on the curve is the inside of the curve
  have key : ∀ X : Set ℂ, IsOpen X → IsPreconnected X → X.Nonempty → X ⊆ G →
      closure X \ X ⊆ J → X = connectedComponentIn Jᶜ x₁ := by
    intro X hXo hXc ⟨y, hy⟩ hXG hXf
    have hXJ : X ⊆ Jᶜ := by
      rintro z hz (⟨v, -, e⟩ | ⟨v, -, e⟩)
      · exact hna v (e ▸ hXG hz)
      · exact hnc v (e ▸ hXG hz)
    have hXy : X = connectedComponentIn Jᶜ y := by
      refine Subset.antisymm (hXc.subset_connectedComponentIn hy hXJ) ?_
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hXo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun p hp => ?_) ⟨y, mem_connectedComponentIn (hXJ hy), hy⟩
      by_cases hpc : p ∈ closure X
      · left
        by_contra hpX
        exact connectedComponentIn_subset _ _ hp (hXf ⟨hpc, hpX⟩)
      · exact Or.inr hpc
    have hy' : y ∈ connectedComponentIn Jᶜ x₁ ∪ connectedComponentIn Jᶜ x₀ := hsplit ▸ hXJ hy
    rcases hy' with h | h
    · rw [hXy, ← connectedComponentIn_eq h]
    · rw [← connectedComponentIn_eq h] at hXy
      have : a.pos (s0 - 1) ∈ X := by
        rw [hXy]
        exact hR0 (mem_image_of_mem _ (sub_one_lt s0))
      exact absurd (hXG this) (hna _)
  -- the room
  have hDin : D = connectedComponentIn Jᶜ x₁ := by
    obtain ⟨y, hy, e⟩ := hD
    refine key D (e ▸ hG.connectedComponentIn) (e ▸ isPreconnected_connectedComponentIn)
      ⟨y, e ▸ mem_connectedComponentIn hy⟩ (e ▸ connectedComponentIn_subset _ _) ?_
    intro p hp
    have ho : IsOpen D := e ▸ hG.connectedComponentIn
    exact hr.front (ho.frontier_eq ▸ hp)
  -- the component of the point
  set E := connectedComponentIn G u with hE
  have hEG : E ⊆ G := connectedComponentIn_subset _ _
  have huE : u ∈ E := mem_connectedComponentIn huG
  have hEW : E ⊆ W0 := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    h0.open_hi h0.open_lo h0.disj.symm (by rw [union_comm]; exact hEG.trans h0.cover) ⟨u, huE, huW⟩
  have hEV : E ⊆ V1 := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    h1.open_lo h1.open_hi h1.disj (hEG.trans h1.cover) ⟨u, huE, huV⟩
  have hEin : E = connectedComponentIn Jᶜ x₁ := by
    refine key E hG.connectedComponentIn isPreconnected_connectedComponentIn ⟨u, huE⟩ hEG ?_
    rintro p ⟨hpc, hpE⟩
    have hpG : p ∉ G := by
      intro hpG
      have ho : IsOpen (connectedComponentIn G p) := hG.connectedComponentIn
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hpc _ ho (mem_connectedComponentIn hpG)
      apply hpE
      rw [hE, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
      exact mem_connectedComponentIn hpG
    have hcW : p ∈ closure W0 := closure_mono hEW hpc
    have hcV : p ∈ closure V1 := closure_mono hEV hpc
    have dW : Disjoint (closure W0) V0 := h0.disj.symm.closure_left h0.open_lo
    have dV : Disjoint (closure V1) W1 := h1.disj.closure_left h1.open_hi
    have hline : p ∈ range a.pos ∨ p ∈ range c.pos := by
      obtain ⟨-, had, haj, hac', -⟩ := pa.sides
      obtain ⟨hcu, -, hcj, hcc, -⟩ := pc.sides
      have e1 : p ∈ closure (upSet a.pos) :=
        closure_mono (hEG.trans inter_subset_left) hpc
      have e2 : p ∈ closure (downSet c.pos) :=
        closure_mono (hEG.trans inter_subset_right) hpc
      have e3 : p ∉ downSet a.pos := fun h => (haj.closure_left had).le_bot ⟨e1, h⟩
      have e4 : p ∉ upSet c.pos := fun h => (hcj.symm.closure_left hcu).le_bot ⟨e2, h⟩
      by_contra hn
      push Not at hn
      refine hpG ⟨?_, ?_⟩
      · have : p ∈ (range a.pos)ᶜ := hn.1
        rw [← hac'] at this
        exact this.resolve_right e3
      · have : p ∈ (range c.pos)ᶜ := hn.2
        rw [← hcc] at this
        exact this.resolve_left e4
    rcases hline with ⟨v, hv⟩ | ⟨v, hv⟩
    · refine Or.inl ⟨v, ⟨?_, ?_⟩, hv⟩
      · by_contra h
        exact dW.le_bot ⟨hcW, hv ▸ h0.a_lo v (not_le.1 h)⟩
      · by_contra h
        exact dV.le_bot ⟨hcV, hv ▸ h1.a_hi v (not_le.1 h)⟩
    · refine Or.inr ⟨v, ⟨?_, ?_⟩, hv⟩
      · by_contra h
        exact dW.le_bot ⟨hcW, hv ▸ h0.b_lo v (not_le.1 h)⟩
      · by_contra h
        exact dV.le_bot ⟨hcV, hv ▸ h1.b_hi v (not_le.1 h)⟩
  rw [hDin, ← hEin]
  exact huE

end IGBlueprint.Lib.N34_4
