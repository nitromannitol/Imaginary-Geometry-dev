import IGBlueprint.Lib.N11_4SqfCls
import IGBlueprint.Lib.N11_4SqfTxt
import IGBlueprint.Lib.N11_4ScwRea
import IGBlueprint.Lib.N11_4SqmTxt

/-! # Node 11.4, the middle of a walk, `RecStep`: the last domain is known from the records

`same_region`: two states which are about to draw a stroke and look the same to the reference have the same last domain. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_3Fin (run_cont)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z z' : Pt}

/-! ### The records are parts of the curves -/

theorem part_sub (c : Curve) {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) : (c.part s t).trace ⊆ c.trace := by
  rw [N11_4Ssn.part_run, N11_3Fin.seg_trace (run_cont c) hs ht]
  exact image_mono ((convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hs ht)

theorem btw_sub (c : Curve) (p q : Sph) : (c.between p q).trace ⊆ c.trace := part_sub c (cut_mem c _) (cut_mem c _)

theorem mid_rec (x : Curve) : (Φ.C.middle Φ.L Φ.D false x).trace ⊆ x.trace := btw_sub _ _ _

theorem seen_sub (hi : Φ.i = false) (y : Curve) : (Φ.seen y).1.trace ⊆ y.trace := by
  unfold Strand.seen
  rw [ite_eq_right (by simp [hi])]
  exact btw_sub _ _ _

theorem P_eq (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.P = way z.u z.m ∧ z.m.finish = z.d.launch := by
  have h1 := linked_u h
  have h2 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ h1).trans h.link.symm
  have hl : z.m.finish = z.d.launch := by
    cases hz : z.μ with
    | fresh => obtain ⟨-, e1, e2⟩ := h.fresh hz; rw [e2, e1]; exact (N8_4Fin.const_ends _).2
    | launch => exact (h.launch hz).1.symm
    | idle => exact absurd hz hi
  refine ⟨?_, hl⟩
  have e : (way z.u z.m).finish = z.m.finish := N1_1.join_finish _ _ h2
  have : z.P = (way z.u z.m).through {(way z.u z.m).finish} := by rw [e, hl]; rfl
  rw [this, N11_4Ssn.thr_finish h.way.simple]

theorem P_trace (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.P.trace = (z.u.2.trace ∪ z.u.1.trace) ∪ z.m.trace := by
  have h1 := linked_u h
  have h2 : (z.u.2.join z.u.1).finish = z.m.start := (N1_1.join_finish _ _ h1).trans h.link.symm
  rw [(P_eq h hi).1, way, N7_3Fin.trace_join h2, N7_3Fin.trace_join h1]

/-- All that is seen. -/
def Recd (Φ : Strand A) (z : Pt) : Set Sph := (recX Φ z ∪ recW Φ z) ∪ recP z

theorem x_bdr : z.x.trace ⊆ Bdr Φ z := fun p hp => .inl (mem_iUnion.2 ⟨Φ.s.opp, by
  rw [show flk Φ z.x z.y Φ.s.opp = z.x from ite_eq_right (by cases Φ.s <;> simp [Side.opp])]; exact hp⟩)

theorem wal_bdr : wal Φ z.y ⊆ Bdr Φ z := fun p hp => .inl (mem_iUnion.2 ⟨Φ.s, by rw [wal_flk]; exact hp⟩)

theorem y_wal (hi : Φ.i = false) (y : Curve) : wal Φ y = y.trace := by simp [wal, flk, hi]

theorem recX_sub : recX Φ z ⊆ z.x.trace := mid_rec _

theorem recW_sub (h : Ready Φ N₀ B₀ z) : recW Φ z ⊆ wal Φ z.y := by
  refine union_subset ?_ (N11_4Sqm.ray_wal h.around.first)
  split_ifs with hi
  · exact Subset.rfl
  · have hi : Φ.i = false := by simpa using hi
    exact y_wal hi z.y ▸ seen_sub hi _

theorem recP_sub (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : recP z ⊆ z.P.trace := by
  rw [P_trace h hi]
  rintro p (hp | hp)
  · exact .inl (.inr hp)
  · exact .inr hp

theorem recd_bdr (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : Recd Φ z ⊆ Bdr Φ z :=
  union_subset (union_subset (recX_sub.trans x_bdr) ((recW_sub h).trans wal_bdr)) ((recP_sub h hi).trans subset_union_right)

theorem bdr_or {q : Sph} (h : q ∈ Bdr Φ z) : q ∈ z.x.trace ∨ q ∈ wal Φ z.y ∨ q ∈ z.P.trace := by
  rcases h with h | h
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h
    by_cases e : t = Φ.s
    · subst e; exact .inr (.inl (wal_flk z.x z.y ▸ ht))
    · exact .inl (by rwa [show flk Φ z.x z.y t = z.x from ite_eq_right e] at ht)
  · exact .inr (.inr h)

theorem recs_recd {q : Sph} (h : Recs Φ z q) (hq : q ∈ Bdr Φ z) : q ∈ Recd Φ z := by
  rcases bdr_or hq with k | k | k
  · exact .inl (.inl (h.x k))
  · exact (h.w k).elim (fun k => .inl (.inr k)) fun k => .inr (h.p k.2.2)
  · exact .inr (h.p k)

theorem reg_off (h : Ready Φ N₀ B₀ z) : Disjoint (Bdr Φ z) z.d.region := by
  obtain ⟨q, -, e⟩ := h.region
  refine disjoint_left.2 fun p hp hr => ?_
  rw [e] at hr
  exact (connectedComponentIn_subset _ _ hr).2 hp

theorem recX_eq (h : z.rf Φ = z'.rf Φ) : recX Φ z = recX Φ z' := congrArg (fun r => r.1.1.1.trace) h

theorem recW_eq (h : z.rf Φ = z'.rf Φ) : recW Φ z = recW Φ z' := by
  have h2 : (Φ.seen z.y).1 = (Φ.seen z'.y).1 := congrArg (fun r => r.1.1.2) h
  have h5 : Φ.i = true → wal Φ z.y = wal Φ z'.y := fun hi => by simp [wal, flk, hi]
  unfold recW
  rw [h2]
  split_ifs with hi
  · rw [h5 hi]
  · rfl

theorem recP_eq (h : z.rf Φ = z'.rf Φ) : recP z = recP z' := by
  have h3 : z.u.1 = z'.u.1 := congrArg (fun r => r.1.2) h
  have h4 : z.m = z'.m := congrArg (fun r => r.2) h
  unfold recP
  rw [h3, h4]

theorem recd_eq (h : z.rf Φ = z'.rf Φ) : Recd Φ z = Recd Φ z' := by
  unfold Recd; rw [recX_eq h, recW_eq h, recP_eq h]

theorem launch_recd (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.d.launch ∈ Recd Φ z :=
  .inr (.inr ((P_eq h hi).2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))

theorem goal_bdr (h : Ready Φ N₀ B₀ z) : z.d.goal ∈ Bdr Φ z := by
  refine x_bdr ?_
  obtain ⟨φ, V, L, -⟩ := h.lane
  have hc := L.mid.1
  have e0 : exchange (pt 0) = pole := N15_7.stripChart_exchange.1.2.1
  have e1 : Φ.b.turn (pt 0) = pt 0 ∨ Φ.b.turn (pt 0) = pole := by
    show (endB Φ.i).turn _ = _ ∨ (endB Φ.i).turn _ = _
    cases Φ.i <;> simp [endB, End.turn, e0]
  rw [h.goal]
  rcases e1 with e | e <;> rw [e]
  · exact hc.1 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · exact hc.2.1 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- A point of the closed domain which is not in the domain lies on the boundary curves. -/
theorem cl_bdr (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {p : Sph} (hp : p ∈ closure z.d.region) (hn : p ∉ z.d.region) : p ∈ Bdr Φ z := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have h1 : closure z.d.region ⊆ z.d.f '' closure half :=
    closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn h.good.2.1.2).isClosed
  obtain ⟨q, hq, rfl⟩ := h1 hp
  have hq' : q ∉ half := fun k => hn ⟨q, k, rfl⟩
  have line : q = pole ∨ ∃ v : ℝ, q = realPt v := by
    induction q using OnePoint.rec with
    | infty => exact .inl rfl
    | coe w =>
      refine .inr ⟨w.re, congrArg _ ?_⟩
      have h2 : 0 ≤ w.im := N10_8Fin.mem_closed.1 hq
      have h3 : ¬ 0 < w.im := fun k => hq' ⟨w, k, rfl⟩
      exact Complex.ext rfl (by simpa using le_antisymm (not_lt.1 h3) h2)
  rcases line with rfl | ⟨v, rfl⟩
  · exact goal_bdr h
  · rcases eq_or_ne v 0 with rfl | h0
    · have : z.d.f (realPt 0) = z.d.launch := by rw [N7_3Fin.realPt_zero]; rfl
      rw [this]; exact recd_bdr h hi (launch_recd h hi)
    · obtain ⟨t, ht⟩ := ray_or h0
      rcases h.banks t ⟨_, ⟨v, ht, rfl⟩, rfl⟩ with k | k
      · exact .inl (mem_iUnion.2 ⟨_, k⟩)
      · exact .inr k

/-! ### The last domain -/

/-- What is used of the last chord `d` of the state `z` with the gates `γ`. -/
structure Lst (Φ : Strand A) (z : Pt) (γ : Fin 3 → ℂ → Sph) (d : ChordData) : Prop where
  cl : Cl z.d d (used z γ)
  center : γ 2 rCenter ∈ d.region
  goal : d.goal = γ 2 ⟨4, 1/2⟩
  chart : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ d.f (pt p) = γ 2 rCenter
  word : Tight d.w
  edge : ∀ q ∈ closure d.region, q ∈ Bdr Φ z → Recs Φ z q
  lau : ∀ v : ℝ, d.f (realPt v) = d.launch → v = 0
  closed : ∀ j, Act j z → IsClosed (γ j '' long)
  dis : ∀ j j', Act j z → Act j' z → j ≠ j' → Disjoint (γ j '' long) (γ j' '' long)
  offL : ∀ j, Act j z → z.d.launch ∉ γ j '' long
  offM : ∀ j, Act j z → ∀ v ∈ z.d.w.marks, z.d.f (realPt v) ∉ γ j '' long

theorem openRg {d : ChordData} (h : d.good) : IsOpen d.region := h.2.1.1.2.1.1

theorem connRg {d : ChordData} (h : d.good) : IsPreconnected d.region := by
  have h1 : IsPreconnected (half : Set Sph) := by
    have e : (half : Set Sph) = pt '' {w : ℂ | 0 < w.im} := by ext q; exact Iff.rfl
    rw [e]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  exact h1.image _ (h.2.1.2.mono subset_closure)

theorem Lst.fr (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {γ : Fin 3 → ℂ → Sph} {d : ChordData} (l : Lst Φ z γ d) {p : Sph} (hp : p ∈ closure d.region) (hn : p ∉ d.region) :
    p ∈ Recd Φ z ∨ ∃ j, Act j z ∧ ∃ y ∈ Ioo (0 : ℝ) 1, p = γ j ⟨4, y⟩ := by
  by_cases hr : p ∈ z.d.region
  · rcases l.cl.bd p hp hr with k | ⟨_, ⟨j, hj, rfl⟩, k⟩
    · exact absurd k hn
    · exact .inr ⟨j, hj, k⟩
  · have hb := cl_bdr h hi (closure_mono l.cl.sub hp) hr
    exact .inl (recs_recd (l.edge p hp hb) hb)

/-- One inclusion. -/
theorem sub_region (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (h' : Ready Φ N₀ B₀ z') (hi' : z'.μ ≠ .idle) (hr : z.rf Φ = z'.rf Φ) {γ γ' : Fin 3 → ℂ → Sph}
    (ha : ∀ j, Act j z' → Act j z) (hγ : ∀ j, Act j z → Act j z' → EqOn (γ j) (γ' j) long) {d d' : ChordData} (l : Lst Φ z γ d) (l' : Lst Φ z' γ' d') :
    d.region ⊆ d'.region := by
  have hc : γ 2 rCenter = γ' 2 rCenter := hγ 2 (act_two z) (act_two z') (rect_sub_long N11_4.rCenter_rect)
  by_contra hn
  obtain ⟨p, hp, hp'⟩ := not_subset.1 hn
  obtain ⟨q, hq, hf⟩ : ∃ q ∈ d.region, q ∈ closure d'.region ∧ q ∉ d'.region := by
    by_contra k
    push Not at k
    obtain ⟨q, -, h1, h2⟩ := connRg l.cl.good d'.region (closure d'.region)ᶜ (openRg l'.cl.good) isClosed_closure.isOpen_compl
      (fun q hq => (em (q ∈ closure d'.region)).imp (k q hq) id) ⟨_, l.center, hc ▸ l'.center⟩ ⟨p, hp, fun h => hp' (k p hp h)⟩
    exact h2 (subset_closure h1)
  rcases l'.fr h' hi' hf.1 hf.2 with k | ⟨j, hj, y, hy, rfl⟩
  · rw [← recd_eq hr] at k
    exact disjoint_left.1 (reg_off h) (recd_bdr h hi k) (l.cl.sub hq)
  · refine l.cl.out (γ j) ⟨j, ha j hj, rfl⟩ y hy ?_
    rwa [hγ j (ha j hj) hj (posS_long (Stp.end_pos hy))]

end IGBlueprint.Lib.N11_4Sqf
