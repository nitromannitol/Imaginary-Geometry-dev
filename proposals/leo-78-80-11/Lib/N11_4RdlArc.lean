import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N11_4RdlTop

/-! # Node 11.4, `LivePart`: a shield, its record and its two ends

`Split`: a chord is the end at the bottom, the record, and the end at the top; an end meets the record in the point of the cut only, and
the two ends lie on the two sides of the level 0. `split_walk`: so it is for the shields of a walk of the test. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

local notation "I" => unitInterval

structure Split (c : Curve) (g : PairOfCuts) : Prop where
  trace : c.trace = (c.ends g .bottom).trace ∪ (c.betweenCuts g).trace ∪ (c.ends g .top).trace
  bot : ∀ z ∈ (c.ends g .bottom).trace, z ∈ (c.betweenCuts g).trace → z = (c.betweenCuts g).start
  top : ∀ z ∈ (c.ends g .top).trace, z ∈ (c.betweenCuts g).trace → z = (c.betweenCuts g).finish
  bot_mem : (c.betweenCuts g).start ∈ (c.ends g .bottom).trace
  top_mem : (c.betweenCuts g).finish ∈ (c.ends g .top).trace
  zero_mem : pt 0 ∈ (c.ends g .bottom).trace
  pole_mem : pole ∈ (c.ends g .top).trace
  low : ∀ e, ∀ z ∈ (c.ends g e).trace, low 0 (e.turn z)

theorem part_trace {c : Curve} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (c.part s t).trace = c.run '' Icc s t := N15_1.trace_part c hs.1 hst ht.2

/-- The end piece is the piece up to the last visit of the cut. -/
theorem ends_trace {c : Curve} (hc : c.Simple) (hh : halfChord c) {g : PairOfCuts} {e : End} {θ : ℝ}
    (h : LastIn (e.outward c) (g e) θ) : (c.ends g e).trace = (e.outward c).run '' Icc 0 θ := by
  have : c.ends g e = (e.outward c).part 0 θ := cut_eq (outward_facts hc hh e).1 h
  rw [this, prefix_trace (Ioo_subset_Icc_self h.mem)]

theorem split_of {c : Curve} (hc : c.Simple) (hh : halfChord c) {g : PairOfCuts} {θ : End → ℝ}
    (h : ∀ e, LastIn (e.outward c) (g e) (θ e)) (hlow : ∀ e, ∀ u ∈ Icc 0 (θ e), low 0 (turned e c u)) : Split c g := by
  obtain ⟨ψ, hψ, hs, hrun⟩ := rev_clock hc
  set s := θ .bottom with es
  set r := θ .top with er
  have hsep := sep_of_low θ hlow
  have hb : LastIn c (g .bottom) s := h .bottom
  have ht : LastIn c.rev (g .top) r := h .top
  have hr : r ∈ I := Ioo_subset_Icc_self ht.mem
  have hsI : s ∈ I := Ioo_subset_Icc_self hb.mem
  set t := 1 - ψ r with et
  have htI : t ∈ I := symm_mem (hψ.maps hr)
  have hst : s < t := by
    by_contra hn
    exact hsep t ⟨htI.1, not_lt.1 hn⟩ r ⟨hr.1, le_rfl⟩ (hrun r hr).symm
  have eb : c.ends g .bottom = c.part 0 s := cut_eq hc hb
  have eu : c.ends g .top = c.rev.part 0 r := cut_eq hs ht
  have em : c.betweenCuts g = c.part s t := by
    unfold Curve.betweenCuts Curve.between
    rw [eb, eu, N1_1J.part_finish, N1_1J.part_finish, hrun r hr,
      N15_8Fin.firstTime_run hc hsI, N15_8Fin.firstTime_run hc htI]
  have er' : (c.rev.part 0 r).rev = c.part t 1 := by
    obtain ⟨α, hα, a0, a1⟩ := along_rev_part hc unitInterval.zero_mem hr ht.mem.1 hψ hs hrun
    rw [along_eq hα, a0, a1, hψ.zero, sub_zero]
  have tb : (c.ends g .bottom).trace = c.run '' Icc 0 s := by rw [eb]; exact prefix_trace hsI
  have tu : (c.ends g .top).trace = c.run '' Icc t 1 := by
    rw [eu, ← N14_1.trace_rev_eq, er']
    exact part_trace htI unitInterval.one_mem htI.2
  have tm : (c.betweenCuts g).trace = c.run '' Icc s t := by rw [em]; exact part_trace hsI htI hst.le
  have m0 : (c.betweenCuts g).start = c.run s := by rw [em]; exact N1_1J.part_start c s t
  have m1 : (c.betweenCuts g).finish = c.run t := by rw [em]; exact N1_1J.part_finish c s t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tb, tm, tu, ← image_union, ← image_union, Icc_union_Icc_eq_Icc hsI.1 hst.le, Icc_union_Icc_eq_Icc htI.1 htI.2]
    rfl
  · rw [tb, tm, m0]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have := hc ⟨hsI.1.trans hv.1, hv.2.trans htI.2⟩ ⟨hu.1, hu.2.trans hsI.2⟩ e
    rw [le_antisymm hu.2 (this ▸ hv.1)]
  · rw [tu, tm, m1]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have := hc ⟨hsI.1.trans hv.1, hv.2.trans htI.2⟩ ⟨htI.1.trans hu.1, hu.2⟩ e
    rw [le_antisymm (this ▸ hv.2) hu.1]
  · rw [tb, m0]; exact ⟨s, ⟨hsI.1, le_rfl⟩, rfl⟩
  · rw [tu, m1]; exact ⟨t, ⟨le_rfl, htI.2⟩, rfl⟩
  · rw [tb]; exact ⟨0, ⟨le_rfl, hsI.1⟩, hh.1⟩
  · rw [tu]; exact ⟨1, ⟨htI.2, le_rfl⟩, hh.2.1⟩
  · intro e
    rw [ends_trace hc hh (h e)]
    rintro _ ⟨u, hu, rfl⟩
    exact hlow e u hu

variable {A : Scheme} {p : Profile} {L D : ℝ}

/-- The last visits of the cuts, for the shields. -/
theorem walk_last (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w : Walks}
    (hw : w ∈ C.wTest p L D) (s : Side) (e : End) : ∃ θ, LastIn (e.outward (walkArc w s false)) (C.wCut p L D s false e) θ ∧
      ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc w s false) u) := by
  have hd : 40 * L < C.shieldHeight L D e := hD.trans_le ((height_ge C hL D false e).trans (le_max_left _ _))
  have hc := walk_cut (A := A e) hL hd (C.h e) (fun s h => (hA e).2.1 (C.h e) s h) hw.1 (hw.2 e) s false
  unfold Copy.wCut Copy.edges
  dsimp only
  split_ifs with k
  · exact hc.1 k
  · exact hc.2 k

theorem split_walk (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w : Walks}
    (hw : w ∈ C.wTest p L D) (s : Side) : Split (walkArc w s false) (C.wCut p L D s false) := by
  choose θ hθ using walk_last hL hA C hD hw s
  exact split_of (hw.1.2 s false).1 (hw.1.2 s false).2 (fun e => (hθ e).1) fun e => (hθ e).2

/-- Equal records are equal records of the two shields. -/
theorem same_between {C : Copy A} {w w' : Walks} (h : (recEnds C p L D w').1 = (recEnds C p L D w).1) (s : Side) :
    (walkArc w' s false).betweenCuts (C.wCut p L D s false) = (walkArc w s false).betweenCuts (C.wCut p L D s false) := by
  have := congrArg (fun v => walkArc v s false) h
  simpa only [recEnds, Walks.record, walk_all] using this

/-- The two shields meet at 0 and at infinity only. -/
theorem shields_meet {S : Shields} (hS : usable S) {z : Sph} (h1 : z ∈ S.1.trace) (h2 : z ∈ S.2.trace) : z = pt 0 ∨ z = pole := by
  have B := N13_1Fin.btw_of_usable hS
  obtain ⟨hL, hR, -, -, -⟩ := hS
  rcases N9_3Fin.trace_split _ h1 with a | a | a
  · rcases N9_3Fin.trace_split _ h2 with b | b | b
    · exfalso
      rw [← B.left] at a
      rw [← B.right] at b
      obtain ⟨_, ⟨x, hx, rfl⟩, ex⟩ := a
      obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := b
      have := B.emb.inj (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem y) (ex.trans ey.symm)
      exact N9_3Fin.disj_rays .left ⟨x, hx, rfl⟩ (this ▸ ⟨y, hy, rfl⟩)
    · exact Or.inl (b.trans hR.1)
    · exact Or.inr (b.trans hR.2.1)
  · exact Or.inl (a.trans hL.1)
  · exact Or.inr (a.trans hL.2.1)

end IGBlueprint.Lib.N11_4Rdl
