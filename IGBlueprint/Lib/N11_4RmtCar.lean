import IGBlueprint.Lib.N11_4RmtKey
import IGBlueprint.Lib.N11_4RmtChd
import IGBlueprint.Lib.N11_4RokStep

/-!
# Node 11.4: `CarryStepA`

`flanks_at`: walks with the same missing ends whose records match near an end have shields which match there.
`placed_bound`, `cross_ends`: the path of the departure is bounded, and its crossing ends where it ends.
`tidy_of_placed`: a placed chord is tidy. `carryStepA`: **part 5**, in its words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdr
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.R11w.Rdm IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N11_4Rok (dep_facts area_high box_far fin_half halfStepA)

theorem rev_start' (c : Curve) : c.rev.start = c.finish := by
  have h := N11_3Fin.seg_ends (N11_3Fin.run_cont c) N11_3Fin.I1 N11_3Fin.I0
  exact h.1

theorem rev_finish' (c : Curve) : c.rev.finish = c.start := by
  have h := N11_3Fin.seg_ends (N11_3Fin.run_cont c) N11_3Fin.I1 N11_3Fin.I0
  exact h.2

theorem arc_flank (w : Walks) (t : Side) : walkArc w t false = flanks w t := by cases t <;> rfl

section
variable {k : ℝ} {p : Profile} {L D D₀ D₁ : ℝ} {A : Scheme} {J₀ J₁ : Junction} {C : Copy A} {w w' : Walks}
  {u m m' y : Curve} {d : ChordData}

/-- **Walks with the same missing ends whose records match near the end `e` have shields which match there.** -/
theorem flanks_at (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (hD : 40 * L < D) {e : End} {r : ℝ} (hw : w ∈ C.wTest p L D)
    (hw' : w' ∈ C.wTest p L D) (he : (recEnds C p L D w).2 = (recEnds C p L D w').2)
    (hm : (recEnds C p L D w).1.agree (e.near r) (recEnds C p L D w').1) (t : Side) :
    OrderedMatch (e.near r) (flanks w t) (flanks w' t) := by
  have cuts : ∀ v ∈ C.wTest p L D, ∃ θ : End → ℝ, (∀ e, LastIn (e.outward (walkArc v t false)) (C.wCut p L D t false e) (θ e)) ∧
      ∀ u ∈ Icc 0 (θ .bottom), ∀ u' ∈ Icc 0 (θ .top), (walkArc v t false).run u ≠ (walkArc v t false).rev.run u' := by
    rintro v ⟨hv, hok⟩
    have h : ∀ e, ∃ θ, LastIn (e.outward (walkArc v t false)) (C.wCut p L D t false e) θ ∧
        ∀ u ∈ Icc 0 θ, low 0 (turned e (walkArc v t false) u) := by
      intro e
      have hd : 40 * L < C.shieldHeight L D e := hD.trans_le ((height_ge C hL D false e).trans (le_max_left _ _))
      have hc := walk_cut (A := A e) hL hd (C.h e) (fun s h => (hA e).2.1 (C.h e) s h) hv (hok e) t false
      unfold Copy.wCut Copy.edges
      dsimp only
      split_ifs with k
      · exact hc.1 k
      · exact hc.2 k
    choose θ hθ using h
    exact ⟨θ, fun e => (hθ e).1, sep_of_low θ fun e => (hθ e).2⟩
  obtain ⟨θ, h1, h2⟩ := cuts w hw
  obtain ⟨θ', h1', h2'⟩ := cuts w' hw'
  have h3 := hm t false
  rw [show (recEnds C p L D w).1 = w.record (C.wCut p L D) from rfl, show (recEnds C p L D w').1 = w'.record (C.wCut p L D) from rfl,
    Walks.record, Walks.record, walk_all, walk_all] at h3
  have h4 : (walkArc w t false).ends (C.wCut p L D t false) = (walkArc w' t false).ends (C.wCut p L D t false) :=
    congrFun (congrFun he t) false
  rw [← arc_flank, ← arc_flank]
  exact N11_4Rdp.restore_match (hw.1.2 t false).1 (hw'.1.2 t false).1 _ _ θ θ' h1 h1' h2 h2' h4 h3

/-- The path of the departure is bounded. -/
theorem placed_bound (hB : Based p L A J₀ J₁) (T : Tied p L J₀ J₁ C D D₀ D₁) (hD : 0 ≤ D) (P : PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y) :
    ∀ q ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ Real.exp (max (4 * J₀.L) J₀.H) := by
  have o0 : D₀ ≤ h₀ J₀ D₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hB.ends.ok₀.pos.le)
  exact depart_bound hB.ends.ok₀ hB.bot (h := h₀ J₀ D₀) (hD.trans (T.low₀.trans o0)) P.dep.1 rfl (dep_facts P.test.1.1 P.dep).2.1

/-- The arc starts at the end of the path of the departure. -/
theorem placed_start (P : PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y) : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = m.start := by
  rw [P.arc.start]
  exact P.dep.2.2.1.symm

/-- The crossing of the departure ends where the departure ends, and it runs in its trace. -/
theorem cross_ends (hB : Based p L A J₀ J₁) (hu : (box₀ J₀).front u) :
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).finish = (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish ∧
      (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).trace ⊆ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace := by
  have hv : (box₀ J₀).box.valid := (box_valid hB.ends.ok₀ (κ := .free) trivial).1
  have hc := cont_zoom J₀.e (-(h₀ J₀ D₀))
  have e : ((box₀ J₀).box.crossing u).finish = u.finish := by
    obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hv u
    have hσ : σ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
    have hz := N11_3Fin.run_cont u
    have e1 : ((box₀ J₀).box.crossing u).finish = u.run T := by
      rw [c.cross]; exact (N11_3Fin.seg_ends hz hσ c.T_mem).2
    have e2 : ((box₀ J₀).box.toW u).finish = u.run T := by
      rw [c.toW]; exact (N11_3Fin.seg_ends hz N11_3Fin.I0 c.T_mem).2
    rw [e1, ← e2, ← hu.1]
  constructor
  · rw [show (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).finish = dilation _ ((box₀ J₀).box.crossing u).finish from
      N62_6Fin.finish_map' hc.continuousOn, e]
    exact (N62_6Fin.finish_map' hc.continuousOn).symm
  · show (Curve.map _ _).trace ⊆ (Curve.map _ _).trace
    rw [N6_3Fin.map_trace_of hc, N6_3Fin.map_trace_of hc]
    exact image_mono (crossing_trace_sub _ _)

/-- **A placed chord is tidy.** -/
theorem tidy_of_placed (hB : Based p L A J₀ J₁) (T : Tied p L J₀ J₁ C D D₀ D₁) (hD : 0 ≤ D) (P : PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y)
    (H : (acd J₀ J₁ D₀ D₁ w u m d y).P.trace ⊆ closure half) : Tidy (acd J₀ J₁ D₀ D₁ w u m d y) := by
  refine ⟨H, fun h => ?_, fun q h1 h2 => N11_4Rdl.shields_meet P.test.1.1 h1 h2⟩
  have hj := placed_start P
  have hf : ∀ {q : Sph}, q ∈ half → q ≠ pole := fun hq e => N14_1FinTrcFwd.pole_not (e ▸ hq)
  have h' : pole ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace ∪ m.trace := by
    rw [← IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj]
    exact h
  have hP : pole ∉ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace := fun h => by
    obtain ⟨z, e, -⟩ := placed_bound hB T hD P _ h
    exact N15_1.pt_ne_pole z e.symm
  rcases h' with h | ⟨s, hs, e⟩
  · exact hP h
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0] at e
    exact hP (((hj.trans e : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = pole)) ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1] at e
    exact hf (fin_half hB.ends.ok₁ P.arc.finish) e
  · exact hf (P.dep.2.1.2.2 (P.arc.inside ⟨s, ⟨h0, h1⟩, rfl⟩)) e

/-- The arc, seen from the top box: its end is high and its start is low. -/
theorem arc_levels (hB : Based p L A J₀ J₁) (T : Tied p L J₀ J₁ C D D₀ D₁) (hD : 0 ≤ D)
    (hfar : Real.exp (max (4 * J₀.L) J₀.H) < Real.exp (h₁ J₁ D₁ - 20 * J₁.L)) (P : PlacedBy C p k L D J₀ J₁ D₀ D₁ w u m d y) :
    high (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * h₁ J₁ D₁))) (m.rev.run 0)) ∧
      low (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * h₁ J₁ D₁))) (m.rev.run 1)) := by
  have ok := hB.ends.ok₁
  have r0 : m.rev.run 0 = m.finish := rev_start' m
  have r1 : m.rev.run 1 = m.start := rev_finish' m
  constructor
  · rw [r0]
    have e : (zoomEnd J₁.e (h₁ J₁ D₁) m).finish = dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) m.finish :=
      N62_6Fin.finish_map' (cont_zoom J₁.e (h₁ J₁ D₁)).continuousOn
    have h1 := (area_high ok (image_mono (fun _ h => h.1) P.arc.finish : (zoomEnd J₁.e (h₁ J₁ D₁) m).finish ∈ (box₁ J₁).box.area)).2
    rw [e, hB.top] at h1
    exact N14_1FinTrcFwd.high_of_not_low (by linarith [ok.pos]) h1
  · rw [r1, ← placed_start P]
    obtain ⟨z, e, hz⟩ := placed_bound hB T hD P _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have e' : (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish = pt z := e
    rw [e', show End.top.sign * h₁ J₁ D₁ = h₁ J₁ D₁ from one_mul _]
    exact box_far hfar hz

end

/-- **Part 5**, for any path back. -/
theorem carryStepA {k : ℝ} (p : Profile) : CarryStepA k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ hB
  have ok₁ := hB.ends.ok₁
  have L1 := ok₁.pos
  have eL : J₁.L = L := hB.ends.scale.symm.trans hB.len
  have val : ∀ e, (A e).valid p e L := hA.used.1.redraw.1
  refine ⟨40 * L + 1 + 2 * |max (4 * J₀.L) J₀.H|, 21 * J₁.L, by linarith, ?_⟩
  intro C D D₀ D₁ hD T R hR hc w w' u m m' d d' y y' P P' he hmt
  have a0 := abs_nonneg (max (4 * J₀.L) J₀.H)
  have a1 := le_abs_self (max (4 * J₀.L) J₀.H)
  have hD0 : 0 ≤ D := by linarith
  have hD4 : 40 * L < D := by linarith
  have hcl : 0 < D - 2 * (R + 21 * J₁.L) := hc.1
  have o1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L1.le)
  have low₁ := T.low₁
  -- the shield is at most one step higher than the box
  have hdeep : J₁.deep D₁ ≤ h₁ J₁ D₁ + J₁.L := by
    show D₁ + ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L ≤ D₁ + J₁.a * J₁.L + J₁.L
    have hab : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le ok₁.small.1 ok₁.small.2.1
    have ha0 : (0 : ℝ) ≤ J₁.a := Nat.cast_nonneg _
    nlinarith
  obtain ⟨g1, -, -, g4⟩ := hmt .top
  simp only [T.deep₁, T.hgt₁] at g1 g4
  have fm := flanks_at hL val hD4 P.test P'.test he g1
  -- the paths
  set ρ := h₁ J₁ D₁ - (R + 21 * J₁.L) with hρ
  have hρ0 : max (4 * J₀.L) J₀.H < ρ := by linarith
  have hfar : Real.exp (max (4 * J₀.L) J₀.H) < Real.exp (h₁ J₁ D₁ - 20 * J₁.L) := Real.exp_lt_exp.2 (by linarith)
  have bd : ∀ q ∈ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace, q ∈ {z | low ρ z} := fun q hq => by
    obtain ⟨z, rfl, hz⟩ := placed_bound hB T hD0 P q hq
    have h1 := box_far (h := 0) (ℓ := -ρ) (R := Real.exp (max (4 * J₀.L) J₀.H)) (Real.exp_lt_exp.2 (by linarith)) hz
    have e : dilation (Real.exp (-0)) (pt z) = pt z := by
      show pt (((Real.exp (-0) : ℝ) : ℂ) * z) = pt z
      simp
    rwa [e, neg_neg] at h1
  have off : ∀ z ∈ {z | low ρ z}, z ∉ End.top.near ρ := fun z hz h => N10_8Fin.high_not_low (IGBlueprint.Lib.N11_4.near_top.1 h) hz
  obtain ⟨c1, c2⟩ := cross_ends (D₀ := D₀) hB P.dep.1
  have s := placed_start P
  have s' := placed_start P'
  have pm : ∀ {b b' : Curve}, b.trace ⊆ {z | low ρ z} → b'.trace ⊆ {z | low ρ z} → b.finish = m.start → b'.finish = m'.start →
      OrderedMatch (End.top.near ρ) (b.join m) (b'.join m') := fun h1 h2 h3 h4 =>
    swap_head (N11_4Rdp.isOpen_low ρ) off P.arc.simple P'.arc.simple (c2.trans bd) (c2.trans bd) h1 h2 (c1.trans s) (c1.trans s') h3 h4 g4
  have path := pm bd bd s s'
  have mm : OrderedMatch (End.top.near ρ) m m' :=
    drop_head (N11_4Rdp.isOpen_low ρ) off P.arc.simple P'.arc.simple (c2.trans bd) (c2.trans bd) (c1.trans s) (c1.trans s') g4
  refine ⟨fun t => ?_, ?_, Prod.ext (funext fun t => ?_) ?_⟩
  · rw [hB.top]
    exact ordered_anti (N10_9Fin.near_mono (by linarith)) (fm t)
  · rw [hB.top]
    exact ordered_anti (N10_9Fin.near_mono (by linarith)) path
  · -- the shields in the key
    have hf : halfChord (flanks w t) := arc_flank w t ▸ (P.test.1.2 t false).2
    have hf' : halfChord (flanks w' t) := arc_flank w' t ▸ (P'.test.1.2 t false).2
    have sm : (flanks w t).Simple := arc_flank w t ▸ (P.test.1.2 t false).1
    have sm' : (flanks w' t).Simple := arc_flank w' t ▸ (P'.test.1.2 t false).1
    have e : ∀ c : Curve, J₁.nearArc (J₁.deep D₁) c = (zoomEnd .top (J₁.deep D₁) c.rev).through (atLevel (-(20 * J₁.L))) := fun c => by
      unfold Junction.nearArc
      rw [hB.top, zoom_rev]
      show (Curve.rev _).through (atLevel ((1 : ℝ) * (-(20 * J₁.L)))) = _
      rw [one_mul]
    have hi : ∀ c : Curve, halfChord c → high (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * J₁.deep D₁))) (c.rev.run 0)) := fun c hc => by
      rw [show c.rev.run 0 = pole from (rev_start' c).trans hc.2.1]
      exact Or.inl rfl
    have lo : ∀ c : Curve, halfChord c → low (-(20 * J₁.L)) (dilation (Real.exp (-(End.top.sign * J₁.deep D₁))) (c.rev.run 1)) := fun c hc => by
      rw [show c.rev.run 1 = pt 0 from (rev_finish' c).trans hc.1]
      refine Or.inl ?_
      show pt (_ * 0) = pt 0
      rw [mul_zero]
    show J₁.nearArc _ _ = J₁.nearArc _ _
    rw [e, e]
    exact top_through (by linarith) (orderedMatch_rev sm sm' (fm t)) (hi _ hf) (hi _ hf') (lo _ hf) (lo _ hf')
  · -- the path in the key
    obtain ⟨h1, h2⟩ := arc_levels hB T hD0 hfar P
    obtain ⟨h1', h2'⟩ := arc_levels hB T hD0 hfar P'
    have e : ∀ c : Curve, J₁.nearSlit (h₁ J₁ D₁) c = (zoomEnd .top (h₁ J₁ D₁) c.rev).through (atLevel (-(20 * J₁.L))) := fun c => by
      unfold Junction.nearSlit
      rw [hB.top]
      show (Curve.through _ (atLevel ((1 : ℝ) * (-(20 * J₁.L))))) = _
      rw [one_mul]
    show J₁.nearSlit _ _ = J₁.nearSlit _ _
    rw [e, e]
    exact top_through (by linarith) (orderedMatch_rev P.arc.simple P'.arc.simple mm) h1 h1' h2 h2'

end IGBlueprint.Lib.N11_4Rmt
