import IGBlueprint.Lib.N11_4RdlMid

/-! # Node 11.4, `LivePart`: the region meets the box, seen in the record

`box_step`: if two walks of the test have the same record and a middle of the test runs between the shields of the one, then the region
between the shields of the OTHER meets the middle box at the top. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke

/-! ### The far side of the level 0 -/

/-- What is not on the side of the end `e` of the level 0. -/
def Far (e : End) : Set Sph := {z | ¬ low 0 (e.turn z)}

theorem low_pt {w : ℂ} (hw : w ≠ 0) : low 0 (pt w) ↔ ‖w‖ < 1 := by
  have h0 : pt w ≠ pt 0 := fun h => hw (OnePoint.coe_injective h)
  have hp : pt w ≠ pole := OnePoint.coe_ne_infty _
  have hl : level (pt w) = Real.log ‖w‖ := rfl
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h h0
    · rw [hl] at h
      exact (Real.log_neg_iff (norm_pos_iff.2 hw)).1 h
  · intro h
    refine Or.inr ⟨hp, ?_⟩
    rw [hl]
    exact (Real.log_neg_iff (norm_pos_iff.2 hw)).2 h

theorem not_low_pole : ¬ low 0 pole := by
  rintro (h | ⟨h, -⟩)
  · exact pt_ne_pole 0 h.symm
  · exact h rfl

theorem far_top : Far .top = pt '' Metric.closedBall 0 1 := by
  ext z
  show ¬ low 0 (End.top.turn z) ↔ _
  rw [turn_top]
  induction z using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => h ?_) ?_
    · rw [show (OnePoint.infty : Sph) = pole from rfl, exch_pole]; exact Or.inl rfl
    · rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
  | coe w =>
    show ¬ low 0 (exchange (pt w)) ↔ pt w ∈ _
    have r : pt w ∈ pt '' Metric.closedBall 0 1 ↔ ‖w‖ ≤ 1 := by
      constructor
      · rintro ⟨v, hv, h⟩
        rw [← OnePoint.coe_injective h]
        exact mem_closedBall_zero_iff.1 hv
      · exact fun h => ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [r]
    by_cases hw : w = 0
    · rw [hw, exch_zero, norm_zero]
      exact iff_of_true not_low_pole zero_le_one
    · rw [exch_pt hw, low_pt (neg_ne_zero.2 (inv_ne_zero hw)), norm_neg, norm_inv, not_lt, one_le_inv₀ (norm_pos_iff.2 hw)]

theorem far_bot : Far .bottom = exchange '' Far .top := by
  ext z
  show ¬ low 0 (End.bottom.turn z) ↔ _
  rw [turn_bottom]
  constructor
  · intro h
    refine ⟨exchange z, ?_, N3_2.exchange_exchange z⟩
    show ¬ low 0 (End.top.turn _)
    rw [turn_top, N3_2.exchange_exchange]
    exact h
  · rintro ⟨y, hy, rfl⟩
    have : ¬ low 0 (End.top.turn y) := hy
    rwa [turn_top] at this

theorem far_conn (e : End) : IsPreconnected (Far e) := by
  have h : IsPreconnected (Far .top) := far_top ▸
    (convex_closedBall (0:ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  cases e
  · exact far_bot ▸ h.image _ N17_2Rev.continuous_exchange.continuousOn
  · exact h

/-- A point off the closed half plane, on the level 0. -/
def low_l : Sph := pt (-Complex.I)

theorem l_off : low_l ∉ closure half := by
  intro h
  have h1 : closure half ⊆ {pole} ∪ pt '' {z : ℂ | 0 ≤ z.im} := by
    refine closure_minimal ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨z, (show 0 < z.im from hz).le, rfl⟩
    · have e : ({pole} ∪ pt '' {z : ℂ | 0 ≤ z.im} : Set Sph)ᶜ = pt '' {z : ℂ | z.im < 0} := by
        ext z
        induction z using OnePoint.rec with
        | infty =>
          refine iff_of_false (fun h => h (Or.inl rfl)) ?_
          rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty _ h
        | coe w =>
          constructor
          · intro h; exact ⟨w, show w.im < 0 from not_le.1 fun k => h (Or.inr ⟨w, k, rfl⟩), rfl⟩
          · rintro ⟨v, hv, h⟩ (k | ⟨u, hu, k⟩)
            · exact OnePoint.coe_ne_infty _ k
            · have := OnePoint.coe_injective (k.trans h.symm)
              rw [this] at hu
              exact not_lt.2 (show 0 ≤ v.im from hu) hv
      rw [← isOpen_compl_iff, e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  rcases h1 h with k | ⟨u, hu, k⟩
  · exact OnePoint.coe_ne_infty _ k
  · have := OnePoint.coe_injective k
    rw [this] at hu
    have h2 : (0:ℝ) ≤ (-Complex.I).im := hu
    rw [Complex.neg_im, Complex.I_im] at h2
    linarith

theorem l_far (e : End) : low_l ∈ Far e := by
  have h1 : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  cases e
  · show ¬ low 0 (End.bottom.turn _)
    rw [turn_bottom]
    show ¬ low 0 (pt _)
    rw [low_pt h1, norm_neg, Complex.norm_I]
    exact lt_irrefl _
  · rw [far_top]
    exact ⟨_, by rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_I], rfl⟩

/-! ### The ends of the shields of two walks with one record -/

variable {A : Scheme} {p : Profile} {L D : ℝ}

/-- The end pieces of the two shields at one end. -/
def tips (C : Copy A) (p : Profile) (L D : ℝ) (w : Walks) (e : End) : Set Sph :=
  ⋃ s, ((walkArc w s false).ends (C.wCut p L D s false) e).trace

theorem mem_pair {w : Walks} {z : Sph} : z ∈ pair (shields w) ↔ ∃ s, z ∈ (walkArc w s false).trace :=
  ⟨fun h => h.elim (fun h => ⟨.left, h⟩) fun h => ⟨.right, h⟩, fun ⟨s, h⟩ => by cases s; exacts [Or.inl h, Or.inr h]⟩

theorem closed_tips (C : Copy A) (w : Walks) (e : End) : IsClosed (tips C p L D w e) := by
  have : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
    (by intro a b; cases a <;> cases b <;> simp)
  exact isClosed_iUnion_of_finite fun s => (N4_1.isCompact_trace _).isClosed

theorem tips_low (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w : Walks}
    (hw : w ∈ C.wTest p L D) {e : End} {z : Sph} (hz : z ∈ tips C p L D w e) : low 0 (e.turn z) := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  exact (split_walk hL hA C hD hw s).low e z hs

/-- The end of a turn. -/
theorem tips_tip (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w : Walks}
    (hw : w ∈ C.wTest p L D) (e : End) (s : Side) : e.turn (pt 0) ∈ ((walkArc w s false).ends (C.wCut p L D s false) e).trace := by
  have h := split_walk hL hA C hD hw s
  cases e
  · rw [turn_bottom]; exact h.zero_mem
  · rw [turn_top, exch_zero]; exact h.pole_mem

theorem tips_conn (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w : Walks}
    (hw : w ∈ C.wTest p L D) (e : End) : IsPreconnected (tips C p L D w e) :=
  isPreconnected_iUnion ⟨e.turn (pt 0), mem_iInter.2 fun s => tips_tip hL hA C hD hw e s⟩ fun _ =>
    isPreconnected_Icc.image _ (N11_3Fin.run_cont _)

theorem not_both {z : Sph} {e e' : End} (he : e ≠ e') (h : low 0 (e.turn z)) (h' : low 0 (e'.turn z)) : False := by
  cases e <;> cases e'
  · exact he rfl
  · rw [turn_bottom] at h
    rw [turn_top] at h'
    exact not_low_low h h'
  · rw [turn_top] at h
    rw [turn_bottom] at h'
    exact not_low_low h' h
  · exact he rfl

/-- The cut point of a shield at an end, the end piece and the record. -/
theorem split_at {c : Curve} {g : PairOfCuts} (h : Split c g) (e : End) :
    ∃ q ∈ (c.ends g e).trace, (∀ z ∈ (c.ends g e).trace, z ∈ (c.betweenCuts g).trace → z = q) ∧
      q = e.casesOn (c.betweenCuts g).start (c.betweenCuts g).finish := by
  cases e
  · exact ⟨_, h.bot_mem, h.bot, rfl⟩
  · exact ⟨_, h.top_mem, h.top, rfl⟩

theorem split_mem {c : Curve} {g : PairOfCuts} (h : Split c g) {z : Sph} :
    z ∈ c.trace ↔ (∃ e, z ∈ (c.ends g e).trace) ∨ z ∈ (c.betweenCuts g).trace := by
  rw [h.trace]
  constructor
  · rintro ((k | k) | k)
    exacts [Or.inl ⟨_, k⟩, Or.inr k, Or.inl ⟨_, k⟩]
  · rintro (⟨e, k⟩ | k)
    · cases e
      exacts [Or.inl (Or.inl k), Or.inr k]
    · exact Or.inl (Or.inr k)

/-- **The shields of `w` meet the end pieces of a walk with the same record in the end pieces of `w` only.** -/
theorem pair_tips (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) {w w' : Walks}
    (hw : w ∈ C.wTest p L D) (hw' : w' ∈ C.wTest p L D)
    (hr : (recEnds C p L D w').1 = (recEnds C p L D w).1) {e : End} {z : Sph}
    (hz : z ∈ pair (shields w)) (h : z ∈ tips C p L D w' e) : z ∈ tips C p L D w e := by
  obtain ⟨s, hs⟩ := mem_pair.1 hz
  have S := split_walk hL hA C hD hw s
  rcases (split_mem S).1 hs with ⟨e', k⟩ | k
  · by_cases he : e' = e
    · exact mem_iUnion.2 ⟨s, he ▸ k⟩
    · exact (not_both he (S.low e' z k) (tips_low hL hA C hD hw' h)).elim
  · have k' := k
    rw [← same_between hr s] at k'
    obtain ⟨s', h'⟩ := mem_iUnion.1 h
    have S' := split_walk hL hA C hD hw' s
    have S'' := split_walk hL hA C hD hw' s'
    by_cases hs' : s' = s
    · subst hs'
      obtain ⟨q', -, e1, e2⟩ := split_at S' e
      obtain ⟨q, m, -, e3⟩ := split_at S e
      rw [e1 z h' k', e2, same_between hr s', ← e3]
      exact mem_iUnion.2 ⟨_, m⟩
    · have m1 : z ∈ (walkArc w' s false).trace := (split_mem S').2 (Or.inr k')
      have m2 : z ∈ (walkArc w' s' false).trace := (split_mem S'').2 (Or.inl ⟨e, h'⟩)
      have hm : z = pt 0 ∨ z = pole := by
        cases s <;> cases s'
        · exact absurd rfl hs'
        · exact shields_meet hw'.1.1 m1 m2
        · exact shields_meet hw'.1.1 m2 m1
        · exact absurd rfl hs'
      have hl := tips_low hL hA C hD hw' h
      refine mem_iUnion.2 ⟨s, ?_⟩
      have : z = e.turn (pt 0) := by
        cases e
        · rw [turn_bottom] at hl ⊢
          exact hm.resolve_right fun k => not_low_pole (k ▸ hl)
        · rw [turn_top] at hl ⊢
          rw [exch_zero]
          exact hm.resolve_left fun k => not_low_pole (exch_zero ▸ k ▸ hl)
      rw [this]
      exact tips_tip hL hA C hD hw e s

end IGBlueprint.Lib.N11_4Rdl
