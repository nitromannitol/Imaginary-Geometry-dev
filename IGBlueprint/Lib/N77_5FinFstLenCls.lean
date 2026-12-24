import IGBlueprint.Lib.N77_5FinFstSwp
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5Tips

/-!
# Node 77.5, `LensStep`: finitely many lenses decide whether two first paths are close

`lenses_close`: for one path `X'` ordered with `Y` and `ε > 0` there are finitely many lenses `F` and `η > 0` such that every ordered `X₁`, whose
chords in the lenses of `F` are equal to those of `X'` or `η`-close to them, is `ε`-close to `X'`. This is the deterministic part of
`N77_5Second.support_of_components`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N77_5FinFst.Len

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N29_1 (Above)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5Second (Span Triple Lenses gap pl)

/-- The inverse chart of a lens. -/
abbrev inv (l : Lens) : SphereMap := InverseOn l.chart (closure half)

theorem cpt_room (l : Lens) : IsCompact (closure l.room) := isClosed_closure.isCompact

section Inv

variable {l : Lens} (hv : l.valid)
include hv

theorem inv_spec {y : Sph} (hy : y ∈ closure l.room) : inv l y ∈ closure half ∧ l.chart (inv l y) = y := by
  obtain ⟨x, hx, e⟩ := hv.2.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) ⟨x, hx, e⟩

theorem inv_left {x : Sph} (hx : x ∈ closure half) : inv l (l.chart x) = x := by
  have h := inv_spec hv (hv.2.2.2.1.mapsTo hx)
  exact hv.2.2.2.1.injOn h.1 hx h.2

theorem inv_inj : InjOn (inv l) (closure l.room) := by
  intro x hx y hy e
  rw [← (inv_spec hv hx).2, ← (inv_spec hv hy).2, e]

theorem inv_cont : ContinuousOn (inv l) (closure l.room) := by
  have h := N77_5Tips.inverseOn_continuousOn N6_4Fin.cpt_half hv.2.2.1 hv.2.2.2.1.injOn
  rwa [hv.2.2.2.1.image_eq] at h

/-- The inverse chart maps the open room into the open half-plane. -/
theorem inv_room {y : Sph} (hy : y ∈ l.room) : inv l y ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨h, hh, e⟩ := hv.1.2.2.1.surjOn (show pt z ∈ onSphere l.dom from ⟨z, hz, rfl⟩)
  obtain ⟨w, hw, ew⟩ := hv.2.1 hh
  have h1 : unpack (l.chart h) = z := OnePoint.coe_injective e
  rw [← ew, N29_5.unpack_packed] at h1
  rw [← h1, show packed w = l.chart h from ew, inv_left hv (subset_closure hh)]
  exact hh

end Inv

/-- The gap over `Y` and the ordered lift of a first path in it. -/
structure Lift (Y : Curve) {ι : Type} (L : ι → Lens) (X : Curve) (b : Passage) : Prop where
  lifts : b.packedLine.map expPacked = X
  ord : N77_5Second.Ordered (heldLift Y) b ((heldLift Y).translate 1) L
  held : relativeLift (heldLift Y) X = b
  core : N77_2Fin.Core (heldLift Y).pos b.pos

variable {Y : Curve} {ι : Type} {L : ι → Lens}

theorem lift_of (hL : Fam Y L) {X : Curve} (h : Ordered (X, Y)) : Lift Y L X (relativeLift (heldLift Y) X) := by
  have ho := ord_lifts h
  obtain ⟨T, -, hlp⟩ := N77_5Second.triple_of ho
  exact ⟨ho.2.1.2, ⟨T, fun i => hlp.2.2.2.2.2.1 _ (hL.inc i).1, fun i j e => (hlp.2.2.2.2.2.2 _ _ (hL.inc i).1 (hL.inc j).1 e).2⟩, rfl,
    N77_2Fin.core_of_ordered ho⟩

theorem lenses_of (hL : Fam Y L) : Lenses (heldLift Y) ((heldLift Y).translate 1) L :=
  ⟨fun i => (hL.inc i).1, fun _ _ e => hL.inj (TopologicalSpace.Opens.ext e), hL.all⟩

/-- The piece in the lens, before the chart. -/
abbrev btw (b : Passage) (l : Lens) : Curve := b.packedLine.between l.entry l.exit

theorem btw_sub {X : Curve} {b : Passage} (h : Lift Y L X b) (i : ι) : (btw b (L i)).trace ⊆ closure (L i).room := by
  rw [btw, (h.ord.crosses i).2.1]
  exact inter_subset_right

theorem ch_eq {X : Curve} {b : Passage} (h : Lift Y L X b) (i : ι) : ch Y (L i) X = (btw b (L i)).map (inv (L i)) := by
  unfold ch
  rw [h.held]
  rfl

theorem ch_sub (hL : Fam Y L) {X : Curve} {b : Passage} (h : Lift Y L X b) (i : ι) : (ch Y (L i) X).trace ⊆ closure half := by
  rw [ch_eq h, N6_4Fin.trace_map_on (cpt_room _) (btw_sub h i) (inv_cont (hL.inc i).1.1)]
  rintro _ ⟨y, hy, rfl⟩
  exact (inv_spec (hL.inc i).1.1 (btw_sub h i hy)).1

theorem back (hL : Fam Y L) {X : Curve} {b : Passage} (h : Lift Y L X b) (i : ι) :
    (ch Y (L i) X).map (L i).chart = btw b (L i) := by
  have hv := (hL.inc i).1.1
  rw [ch_eq h, N17_2Chart.map_map (cpt_room _) N6_4Fin.cpt_half (btw_sub h i) (inv_cont hv)
    (fun y hy => (inv_spec hv hy).1) hv.2.2.1]
  exact N77_5Second.map_id_on (cpt_room _) (btw_sub h i) fun y hy => (inv_spec hv hy).2

theorem fd_rep (c c' : Curve) : c.fd c' = matchCost c.rep c'.rep := by
  conv_lhs => rw [← N17_2Chart.ofRaw_rep c, ← N17_2Chart.ofRaw_rep c']
  exact IGBlueprint.Lib.fd_ofRaw _ _

theorem sdist_bdd (S : Set Sph) : BddAbove {d | ∃ x ∈ S, ∃ y ∈ S, d = sdist x y} := by
  refine ⟨Real.pi, ?_⟩
  rintro _ ⟨x, -, y, -, rfl⟩
  unfold sdist
  have := Real.arcsin_le_pi_div_two
    (x.elim (y.elim 0 (fun w => 1 / Real.sqrt (1 + ‖w‖ ^ 2)))
      (fun z => y.elim (1 / Real.sqrt (1 + ‖z‖ ^ 2))
        (fun w => ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)))))
  linarith

/-- Only finitely many lenses are large. -/
theorem finite_large (hL : Fam Y L) {X : Curve} {b : Passage} (h : Lift Y L X b) (hac : Above (heldLift Y).pos ((heldLift Y).translate 1).pos)
    {δ : ℝ} (hδ : 0 < δ) : {i | δ < sDiam (closure (L i).room)}.Finite := by
  have T := h.ord.triple
  have hinc := fun i => (hL.inc i).1
  generalize heldLift Y = a at *
  obtain ⟨α, β, A⟩ : ∃ α β : ι → ℝ, ∀ U, Span (L U) a (α U) (β U) := by
    choose α β hh using fun U => N77_5Second.exists_span (hinc U).1 T.ha (hinc U).2.2.1
    exact ⟨α, β, hh⟩
  obtain ⟨γ, κ, C⟩ : ∃ γ κ : ι → ℝ, ∀ U, Span (L U) (a.translate 1) (γ U) (κ U) := by
    choose γ κ hh using fun U => N77_5Second.exists_span (hinc U).1 T.hc (hinc U).2.2.2.1
    exact ⟨γ, κ, hh⟩
  set ρ := δ / 8 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hρ' : ∀ z w : ℂ, dist z w < ρ → sdist (pt z) (pt w) < δ := by
    intro z w hzw
    rw [dist_eq_norm, hρdef] at hzw
    refine (N77_5Second.sdist_le_norm z w).trans_lt ?_
    nlinarith [Real.pi_le_four, norm_nonneg (z - w), Real.pi_pos]
  have short : ∀ e : Passage, e.line → ∃ η > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      dist x y < η → dist (lineArc e.pos x) (lineArc e.pos y) < ρ / 3 := by
    intro e he
    exact Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
      (N29_5Fin.lineArc_continuousOn (pl he))) _ (by linarith)
  obtain ⟨η1, hη1, h1⟩ := short a T.ha
  obtain ⟨η2, hη2, h2⟩ := short _ T.hc
  have small : ∀ U, β U - α U < η1 → κ U - γ U < η2 → sDiam (closure (L U).room) ≤ δ := by
    intro U hA hC
    set x0 := lineArc a.pos (α U) with hx0
    have hx1 : lineArc (a.translate 1).pos (γ U) = x0 := by
      apply OnePoint.coe_injective
      exact (C U).entry.symm.trans (A U).entry
    have hr := N77_5Second.room_small T.ha T.hc (hinc U) (A U) (C U) (r := ρ / 3) (by
      intro x hx
      refine (h1 x ⟨(A U).s0.1.trans hx.1, hx.2.trans (A U).t1.2⟩ _ (A U).s0 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]) (by
      intro x hx
      rw [← hx0, ← hx1]
      refine (h2 x ⟨(C U).s0.1.trans hx.1, hx.2.trans (C U).t1.2⟩ _ (C U).s0 ?_).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2])
    refine Real.sSup_le ?_ hδ.le
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hr hx
    obtain ⟨w, hw, rfl⟩ := hr hy
    refine (hρ' z w ?_).le
    have h3 := dist_triangle_right z w x0
    rw [Metric.mem_closedBall] at hz hw
    linarith
  have wallA : ∀ U, (a.packedLine.between (L U).entry (L U).exit).openTrace ⊆ closure (L U).room := by
    intro U
    rw [(hinc U).2.2.2.2.1]
    exact N77_5Second.openTrace_closure (hinc U).1 _
  have wallC : ∀ U, ((a.translate 1).packedLine.between (L U).entry (L U).exit).openTrace ⊆ closure (L U).room := by
    intro U
    rw [(hinc U).2.2.2.2.2]
    exact N77_5Second.openTrace_closure (hinc U).1 _
  have hpts : ∀ U V : ι, U ≠ V → points (L U).dom ≠ points (L V).dom := fun U V h e => h (hL.inj (TopologicalSpace.Opens.ext e))
  have f1 := N77_5Second.finite_long (univ : Set ι) α β hη1 (fun U _ => ⟨(A U).s0.1, (A U).t1.2⟩)
    (fun U _ V _ h' => N77_5Second.wall_disjoint T hac (hinc U) (hinc V) (hpts U V h') a (Or.inl rfl) (A U) (A V)
      (wallA U) (wallA V) (h.ord.crosses U) (h.ord.crosses V))
  have f2 := N77_5Second.finite_long (univ : Set ι) γ κ hη2 (fun U _ => ⟨(C U).s0.1, (C U).t1.2⟩)
    (fun U _ V _ h' => N77_5Second.wall_disjoint T hac (hinc U) (hinc V) (hpts U V h') _ (Or.inr rfl) (C U) (C V)
      (wallC U) (wallC V) (h.ord.crosses U) (h.ord.crosses V))
  refine (f1.union f2).subset fun U hU => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, mem_univ, true_and, not_or, not_le] at hn
  exact absurd (small U hn.1 hn.2) (not_le.2 hU)

/-- **Finitely many lenses decide whether two first paths are close.** -/
theorem lenses_close [Countable ι] (hL : Fam Y L) {X' : Curve} (hX : Ordered (X', Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ι) (η : ℝ), 0 < η ∧ ∀ X₁, Ordered (X₁, Y) →
      (∀ i ∈ F, ch Y (L i) X₁ = ch Y (L i) X' ∨ (ch Y (L i) X').fd (ch Y (L i) X₁) < η) → X'.fd X₁ < ε := by
  have hb := lift_of hL hX
  have T := hb.ord.triple
  have hac := (N77_5Second.triple_of (ord_lifts hX)).2.1
  have hne : Nonempty ι := by
    obtain ⟨x, -, hx⟩ := N77_5Second.exists_gap T zero_lt_one
    obtain ⟨i, -⟩ := hL.all _ ⟨_, hx, rfl⟩
    exact ⟨i⟩
  set K := closure (packed '' gap (heldLift Y) ((heldLift Y).translate 1)) with hKdef
  have hK : IsCompact K := isClosed_closure.isCompact
  have hexp : ContinuousOn expPacked K := by
    refine (N34_3.continuousOn_expPacked_gap (closure (gap (heldLift Y) ((heldLift Y).translate 1)))).mono ?_
    exact N34_3.closure_packed_gap (pl T.ha) (pl T.hc)
  obtain ⟨δ, hδ, hδ'⟩ := N17_2Chart.matchCost_comp_le hK hexp (half_pos hε)
  have hFf := finite_large hL hb hac (δ := δ / 4) (by linarith)
  have modulus : ∀ U : ι, ∃ η > 0, ∀ (q r : RawCurve) (hq : ∀ u, q u ∈ closure half)
      (hr : ∀ u, r u ∈ closure half), matchCost q r < η →
      matchCost (N17_2Chart.comp (L U).chart q (hL.inc U).1.1.2.2.1 hq)
        (N17_2Chart.comp (L U).chart r (hL.inc U).1.1.2.2.1 hr) ≤ δ / 4 :=
    fun U => N17_2Chart.matchCost_comp_le N6_4Fin.cpt_half (hL.inc U).1.1.2.2.1 (by linarith)
  choose η hη hmod using modulus
  obtain ⟨η₀, hη₀, hη₁⟩ : ∃ η₀ > 0, ∀ i ∈ hFf.toFinset, η₀ ≤ η i := by
    rcases hFf.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun i hi => by rw [h] at hi; exact absurd hi (Finset.notMem_empty i)⟩
    · obtain ⟨j, -, hj⟩ := hFf.toFinset.exists_min_image η h
      exact ⟨η j, hη j, hj⟩
  refine ⟨hFf.toFinset, η₀, hη₀, fun X₁ h₁ hF => ?_⟩
  have hd := lift_of hL h₁
  set b := relativeLift (heldLift Y) X' with hbdef
  set d := relativeLift (heldLift Y) X₁ with hddef
  have close : b.packedLine.fd d.packedLine ≤ δ / 2 := by
    refine N77_5Second.fd_le_of_lenses hb.ord hd.ord hac (lenses_of hL) fun U => ?_
    by_cases hU : U ∈ hFf.toFinset
    · have h5 := N17_2Raw.fd_map N6_4Fin.cpt_half (ch_sub hL hb U) (ch_sub hL hd U) (hL.inc U).1.1.2.2.1
      rw [back hL hb U, back hL hd U] at h5
      rcases hF U hU with h3 | h3
      · have h6 : btw b (L U) = btw d (L U) := by rw [← back hL hb U, ← back hL hd U, h3]
        change (btw b (L U)).fd (btw d (L U)) ≤ _
        rw [h6, N1_1J.fd_self]
        linarith
      · refine h5.le.trans ((hmod U _ _ _ _ ?_).trans (by linarith))
        rw [fd_rep] at h3
        exact h3.trans_le (hη₁ U hU)
    · have h3 : sDiam (closure (L U).room) ≤ δ / 4 := by
        by_contra hn
        exact hU (hFf.mem_toFinset.2 (not_le.1 hn))
      exact (N17_2Glue.fd_le_sDiam (btw_sub hb U) (btw_sub hd U) (sdist_bdd _)).trans (h3.trans (by linarith))
  have h5 := N17_2Raw.fd_map hK (N77_5Second.trace_gap T) (N77_5Second.trace_gap hd.ord.triple) hexp
  rw [hb.lifts, hd.lifts] at h5
  rw [h5]
  refine (hδ' _ _ _ _ ?_).trans_lt (half_lt_self hε)
  rw [← fd_rep]
  exact close.trans_lt (by linarith)

end IGBlueprint.Lib.N77_5FinFst.Len
