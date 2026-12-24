import IGBlueprint.Lib.N11_4SrlCom
import IGBlueprint.Lib.N11_4SrlRay
import IGBlueprint.Lib.N11_4SrlTxt
import IGBlueprint.Lib.N10_9CtFinFlat

/-! # Node 11.4, the second end: the two sets (`NestStep`)

`N₀` is the closure of the cap beyond `11/2 L` with the beginnings of all chords which use the labels and with the wall; it lies in the levels beyond `-3L` and,
at a boxed end, in the tube of the middle and the levels beyond `5L`. `C₀` is the opposite cap with the arcs of the shield which come from it.
The two are closed, connected and disjoint; `fat_pair` makes a `Pair` of them. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Srl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Wlk IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (oth)
open IGBlueprint.Lib.N11_4Sqm (off rayTop rayArc)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff)

attribute [-instance] IGBlueprint.curveTopology

variable {J : Junction} {s : Side} {tw bx : Prop}

theorem shift_tip (J : Junction) (e : End) : shiftH J (tip e) = tip e := by
  cases e
  · show pt (((Real.exp (J.e.sign * lag J) : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  · rfl

theorem off_iff (x : Curve) {q : Sph} : q ∈ (movedTo J.e (off J) x).trace ↔ shiftH J q ∈ x.trace := moved_iff x

theorem trace_conn (c : Curve) : IsPreconnected c.trace := isPreconnected_Icc.image _ (N11_3Fin.run_cont c)

/-! ### The near set -/

variable (J s tw bx) in
/-- What has to lie in `N`. -/
def raw : Set Sph := cap J.e (11 / 2 * J.L) ∪ {q | ∃ c, Uses (J.A.mid J.i) J.e c ∧ q ∈ (movedTo J.e (off J) ((J.A.mid J.i).B.toV (J.e.outward c))).trace} ∪
  {q | tw ∧ ∃ c, Uses (J.A.edge J.h s) J.e c ∧ q ∈ ((J.A.edge J.h s).B.toV (J.e.outward c)).trace} ∪
  {q | ¬tw ∧ q ∈ closure s.physicalRay ∩ (J.e.near (rayTop J bx) ∪ extendedLevel J.e (rayTop J bx))}

theorem ray_cl (s : Side) : closure s.physicalRay ⊆ closure half := by
  rw [← N11_4Sdy.ray_tr]; exact (N11_4Sdy.ray_half s).2.2

theorem raw_half (hJ : J.OK) (hs : tw → J.e.wallValue (J.p.wall s) ≠ 0) : raw J s tw bx ⊆ closure half := by
  rintro q (((h | ⟨c, hc, h⟩) | ⟨ht, c, hc, h⟩) | ⟨-, h⟩)
  · exact cap_half h
  · have h1 := ((front_near (hJ.valid.1 J.i) hc).1 ((off_iff _).1 h)).1
    have h2 := N6_5.dilation_mapsTo_closure_half (Real.exp_pos (J.e.sign * ((J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L))) h1
    rwa [back_shift] at h2
  · exact ((front_near (hJ.valid.2.1 J.h s (hs ht)) hc).1 h).1
  · exact ray_cl s h.1

theorem top_nonneg (hL : 0 < J.L) : 0 ≤ rayTop J bx := by unfold rayTop; split_ifs <;> linarith

theorem raw_near (hJ : J.OK) (hs : tw → J.e.wallValue (J.p.wall s) ≠ 0) : raw J s tw bx ⊆ J.e.near (-(2 * J.L)) := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  rintro q (((h | ⟨c, hc, h⟩) | ⟨ht, c, hc, h⟩) | ⟨-, -, h⟩)
  · exact cap_near (by linarith) h
  · exact N10_9Fin.near_mono (by linarith) ((shift_near J _ _).1 ((front_near (hJ.valid.1 J.i) hc).1 ((off_iff _).1 h)).2)
  · exact N10_9Fin.near_mono (by linarith) ((front_near (hJ.valid.2.1 J.h s (hs ht)) hc).1 h).2
  · have h0 := top_nonneg (bx := bx) hL
    rcases h with h | h
    · exact N10_9Fin.near_mono (by linarith) h
    · exact N12_2Fin.level_near (by linarith) h

theorem raw_conn (hJ : J.OK) (hs : tw → J.e.wallValue (J.p.wall s) ≠ 0) : IsPreconnected (raw J s tw bx) := by
  refine isPreconnected_of_forall (tip J.e) fun q hq => ?_
  have start : ∀ c : Curve, c.start ∈ c.trace := fun c => ⟨0, N11_3Fin.I0, rfl⟩
  rcases hq with ((h | ⟨c, hc, h⟩) | ⟨ht, c, hc, h⟩) | ⟨ht, h⟩
  · exact ⟨_, fun p hp => Or.inl (Or.inl (Or.inl hp)), cap_mem (tip_cl _) (tip_in _ _), h, cap_conn _ _⟩
  · refine ⟨_, fun p hp => Or.inl (Or.inl (Or.inr ⟨c, hc, hp⟩)), ?_, h, trace_conn _⟩
    rw [off_iff, shift_tip, ← (front_near (hJ.valid.1 J.i) hc).2]; exact start _
  · refine ⟨_, fun p hp => Or.inl (Or.inr ⟨ht, c, hc, hp⟩), ?_, h, trace_conn _⟩
    have := start ((J.A.edge J.h s).B.toV (J.e.outward c))
    rwa [(front_near (hJ.valid.2.1 J.h s (hs ht)) hc).2] at this
  · refine ⟨_, fun p hp => Or.inr ⟨ht, hp⟩, ⟨?_, beyond_iff.2 (Or.inl rfl)⟩, h, ray_conn J.e s (rayTop J bx)⟩
    have := start (J.e.outward (alongRay s))
    rwa [N12_2Fin.out_start (N11_4Sdy.ray_half s), N12_2Fin.out_trace, N11_4Sdy.ray_tr] at this

/-- At a boxed end `N₀` keeps off the arcs of the shield. -/
theorem raw_off (hJ : J.OK) (hb : bx) (ht : ¬tw) (hs : J.e.wallValue (J.p.wall s) ≠ 0) {x y : Curve} (hx : x ∈ J.midK J.i) (hy : y ∈ J.edgeK J.h s) :
    Disjoint (closure (raw J s tw bx)) y.trace := by
  have hL := hJ.pos
  have hc : IsClosed (closure (J.e.near (5 * J.L)) ∪ shiftH J ⁻¹' mtube J) := isClosed_closure.union ((closed_mtube J).preimage (shiftH J).continuous)
  have h1 : raw J s tw bx ⊆ closure (J.e.near (5 * J.L)) ∪ shiftH J ⁻¹' mtube J := by
    rintro q (((h | ⟨c, hc, h⟩) | ⟨k, -⟩) | ⟨-, -, h⟩)
    · exact Or.inl (subset_closure (cap_near (by linarith) h))
    · exact Or.inr (front_mtube hJ hc ((off_iff _).1 h))
    · exact absurd k ht
    · have e1 : rayTop J bx = 11 / 2 * J.L := ite_eq_left hb
      rw [e1] at h
      refine Or.inl (subset_closure ?_)
      rcases h with h | h
      · exact N10_9Fin.near_mono (by linarith) h
      · exact N12_2Fin.level_near (by linarith) h
  refine disjoint_left.2 fun q hq hq' => ?_
  rcases closure_minimal h1 hc hq with h | h
  · exact disjoint_left.1 ((hJ.central.edgeCompact J.h s hs).2 y hy).2.2.2.1.1 hq' h
  · exact mtube_off hJ hs hx hy hq' h

/-! ### The far set -/

variable (J s) in
/-- The arcs of the shield which come from beyond `20L`. -/
def come : Set Curve := {c ∈ J.edgeK J.h s | c.trace ⊆ closure half} ∩ {c | c.finish ∉ J.e.near (-(20 * J.L))}

variable (J s bx) in
/-- What has to lie in `C`. -/
def far : Set Sph := cap (oth J.e) (11 / 2 * J.L) ∪ {q | bx ∧ ∃ c ∈ come J s, q ∈ c.trace}

theorem far_closed (hJ : J.OK) (hs : bx → J.e.wallValue (J.p.wall s) ≠ 0) : IsClosed (far J s bx) := by
  refine isClosed_closure.union ?_
  by_cases hb : bx
  · have e1 : {q : Sph | bx ∧ ∃ c ∈ come J s, q ∈ c.trace} = {q | ∃ c ∈ come J s, q ∈ c.trace} := by ext q; exact and_iff_right hb
    rw [e1]
    refine isClosed_traces (N10_9Fin.compact_curves ?_)
    refine (N11_4Ar.isCompact_of_compactCurves (halfs_compact (hJ.central.edgeCompact J.h s (hs hb)).1)).inter_right ?_
    exact ((N10_9Fin.isOpen_near _ _).preimage N17_2Ends.continuous_finish).isClosed_compl
  · have e1 : {q : Sph | bx ∧ ∃ c ∈ come J s, q ∈ c.trace} = ∅ := by ext q; simp [hb]
    rw [e1]; exact isClosed_empty

theorem far_half : far J s bx ⊆ closure half := by
  rintro q (h | ⟨-, c, hc, h⟩)
  · exact cap_half h
  · exact hc.1.2 h

theorem far_conn (hL : 0 < J.L) : IsPreconnected (far J s bx) := by
  refine isPreconnected_of_forall (tip (oth J.e)) fun q hq => ?_
  have t0 : tip (oth J.e) ∈ cap (oth J.e) (11 / 2 * J.L) := cap_mem (tip_cl _) (tip_in _ _)
  rcases hq with h | ⟨hb, c, hc, h⟩
  · exact ⟨_, fun p hp => Or.inl hp, t0, h, cap_conn _ _⟩
  · have hf : c.finish ∈ c.trace := ⟨1, N11_3Fin.I1, rfl⟩
    exact ⟨cap (oth J.e) (11 / 2 * J.L) ∪ c.trace, union_subset (fun p hp => Or.inl hp) fun p hp => Or.inr ⟨hb, c, hc, hp⟩, Or.inl t0, Or.inr h,
      (cap_conn _ _).union c.finish (cap_mem (hc.1.2 hf) (far_near (by linarith) hc.2)) hf (trace_conn c)⟩

/-! ### The step -/

/-- **B1. The two sets exist.** -/
theorem nestStep : NestStep := by
  intro J s tw bx hJ hU _ act ex
  have hL := hJ.pos
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨t, -, hx, -⟩ := hJ.central.midArc J.i x₀ hx₀
  have ht : tw → J.e.wallValue (J.p.wall s) ≠ 0 := fun h => act (Or.inl h)
  have hb : bx → J.e.wallValue (J.p.wall s) ≠ 0 := fun h => act (Or.inr h)
  have nn : closure (raw J s tw bx) ⊆ J.e.near (-(3 * J.L)) := (closure_mono (raw_near hJ ht)).trans (closure_near_sub (by linarith))
  have hd : Disjoint (closure (raw J s tw bx)) (far J s bx) := by
    refine disjoint_left.2 fun q hq hq' => ?_
    rcases hq' with h | ⟨h1, c, hc, h⟩
    · exact not_two (by linarith) (nn hq) (cap_near (show 5 * J.L < 11 / 2 * J.L by linarith) h)
    · exact disjoint_left.1 (raw_off hJ h1 (fun k => ex ⟨k, h1⟩) (hb h1) hx hc.1.1) hq h
  obtain ⟨N, C, hP, hN, hC⟩ := fat_pair isClosed_closure (raw_conn hJ ht).closure (closure_minimal (raw_half hJ ht) isClosed_closure)
    ⟨tip J.e, subset_closure (Or.inl (Or.inl (Or.inl (cap_mem (tip_cl _) (tip_in _ _))))), tip_off _⟩ (far_closed hJ hb) (far_conn hL) far_half
    ⟨tip (oth J.e), Or.inl (cap_mem (tip_cl _) (tip_in _ _)), tip_off _⟩ hd
  have hN : raw J s tw bx ⊆ N := subset_closure.trans hN
  have top : ∀ p ∈ closure half, p ∈ J.e.near (11 / 2 * J.L) → p ∈ N := fun p hp h => hN (Or.inl (Or.inl (Or.inl (cap_mem hp h))))
  have low : ∀ p ∈ closure half, p ∉ J.e.near (-(6 * J.L)) → p ∈ C := fun p hp h => hC (Or.inl (cap_mem hp (far_near (by linarith) h)))
  have mid := hJ.central.midCompact J.i
  have ra := ray_arc J hL s bx
  refine ⟨N, C, movedTo J.e (off J) '' J.midK J.i, if tw then {c ∈ J.edgeK J.h s | c.trace ⊆ closure half} else {rayArc J s bx}, ⟨⟨hP, ⟨_, lies_of top low⟩, ?_, ?_, ?_, ?_, ?_⟩,
    top, low, fun h1 c hc hh hf => ?_, fun c hc q hq => ?_, fun h1 c hc q hq => ?_, fun h1 q hq hn => ?_, fun c hc => mem_image_of_mem _ hc, fun h1 => ?_, fun h1 => ?_⟩⟩
  · exact moved_compact mid.1 _ _
  · split_ifs with h
    · exact halfs_compact (hJ.central.edgeCompact J.h s (ht h)).1
    · exact one_compact _
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨moved_simple _ _ (mid.2 c hc).1, fun q hq => subset_closure ?_⟩
    exact (shift_half J q).1 ((mid.2 c hc).2.1 ((off_iff _).1 hq))
  · intro c hc
    split_ifs at hc with h
    · exact ⟨((hJ.central.edgeCompact J.h s (ht h)).2 c hc.1).1, hc.2⟩
    · rw [mem_singleton_iff.1 hc]; exact ⟨ra.1, ra.2.trans (ray_cl s)⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy q ⟨h1, h2⟩
    have h1 := (off_iff _).1 h1
    have hq : q ∈ half := (shift_half J q).1 ((mid.2 x hx).2.1 h1)
    split_ifs at hy with h
    · exact low q (subset_closure hq) fun k => meet_far hJ (ht h) hx hy.1 h1 h2 (N10_9Fin.near_mono (by linarith) k)
    · rw [mem_singleton_iff.1 hy] at h2
      exact (N10_9Fin.ray_not_half (ra.2 h2) hq).elim
  · exact fun q hq => hC (Or.inr ⟨h1, c, ⟨⟨hc, hh⟩, hf⟩, hq⟩)
  · exact hN (Or.inl (Or.inl (Or.inr ⟨c, hc, hq⟩)))
  · exact hN (Or.inl (Or.inr ⟨h1, c, hc, hq⟩))
  · exact hN (Or.inr ⟨h1, hq, hn⟩)
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]; rfl

end IGBlueprint.Lib.N11_4Srl
