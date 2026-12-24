import IGBlueprint.Lib.N12_2FinOscCut
import IGBlueprint.Lib.N12_2FinRec

/-!
# Node 12.2: good updates with the same ends

`rec_unint`: the records of tested walks are uninterrupted at the same depth. `GoodU n H D u`: the paths of `u` are tame and uninterrupted
at depth `D / 2`. `good_match`: the records of two good updates with the same `steO n` match near the ends, as in the locality of 11.4.
`whole_obs`: the records with their ends are `Whole`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin
open IGBlueprint.Lib.N12_1Fin (Mat)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem arc_all (f : Side → Bool → Curve) (s : Side) (i : Bool) : walkArc (allWalks f) s i = f s i := by
  cases s <;> cases i
  · exact N14_1.rev_rev_curve _
  · rfl
  · exact N14_1.rev_rev_curve _
  · rfl

theorem cut_in (S : Sys k p) (C : Copy S.A) (D : ℝ) (s : Side) (i : Bool) (e : End) :
    C.wCut p S.L D s i e ⊆ e.near (C.shieldHeight S.L D e - S.L) := by
  have hL := S.hL
  show (if e.activePart (p.wall s) i then (C.edges e s).gate e (C.shieldHeight S.L D e) else extendedLevel e (C.shieldHeight S.L D e)) ⊆ _
  split_ifs with h
  · refine gate_near ((S.av e).2.1 _ s ?_) (by linarith)
    cases i
    · exact h
    · exact ne_of_gt h
  · exact level_near (by linarith)

/-- **The records of tested walks are uninterrupted.** -/
theorem rec_unint (S : Sys k p) {C : Copy S.A} {D : ℝ} (hD : 40 * S.L ≤ D) {w : Walks} (hw : w ∈ C.wTest p S.L D) {e : End} {v : ℝ}
    (h1 : v ≤ C.shieldHeight S.L D e - S.L) (h2 : 0 ≤ v) (hu : w.uninterrupted p e v) :
    (w.record (C.wCut p S.L D)).uninterrupted p e v := by
  intro s
  obtain ⟨c1, c2, c3, c4⟩ := hu s
  have hR : ∀ i, ∃ τ σ, Rcd e (e.outward (walkArc w s i)) (e.outward (walkArc (w.record (C.wCut p S.L D)) s i)) (C.wCut p S.L D s i e) v τ σ := fun i => by
    obtain ⟨a, b, hm⟩ := mid_walk S hD hw s i
    rw [show walkArc (w.record (C.wCut p S.L D)) s i = _ from arc_all _ s i]
    exact out_rec (hw.1.2 s i).1 hm (by linarith) e
  have hs := fun i => out_simple (e := e) (hw.1.2 s i).1
  have h0 : ∀ i, (e.outward (walkArc w s i)).start ∈ e.near v := fun i => by rw [out_start (hw.1.2 s i).2]; exact tip_near _ _
  have hZ := fun i => (cut_in S C D s i e).trans (near_anti h1)
  obtain ⟨τ, σ, ha⟩ := hR true
  obtain ⟨τ', σ', hb⟩ := hR false
  have key : C.wCut p S.L D s true e = C.wCut p S.L D s false e → SameEndVisits (e.near v) (e.outward (walkArc w s true)) (e.outward (walkArc w s false)) →
      SameEndVisits (e.near v) (e.outward (walkArc (w.record (C.wCut p S.L D)) s true)) (e.outward (walkArc (w.record (C.wCut p S.L D)) s false)) :=
    fun he h => rec_same (hs true) (hs false) ha (he ▸ hb) (hZ true) (h0 _) (h0 _) h
  have sub : (e.outward (walkArc (w.record (C.wCut p S.L D)) s true)).trace ⊆ (e.outward (walkArc w s true)).trace := by
    rw [ha.eq, N15_1.trace_part _ ha.pos.le ha.lt.le ha.one.le]
    exact image_mono (Icc_subset_Icc ha.pos.le ha.one.le)
  refine ⟨fun h => key ?_ (c1 h), fun h => ⟨(inter_subset_inter_left _ sub).trans (c2 h).1, ?_⟩, fun h => key ?_ (c3 h), fun h => ?_⟩
  · show (if e.activePart (p.wall s) true then _ else _) = if e.activePart (p.wall s) false then _ else _
    rw [ite_eq_left (show e.activePart (p.wall s) true from h), ite_eq_left (show e.activePart (p.wall s) false from h.ne')]
  · exact rec_prefix (hs true) ha (hZ true) (Q := fun d => d.trace ⊆ closure s.physicalRay) (fun c d h1 h2 => h1.trans h2) (c2 h).2
  · show (if e.activePart (p.wall s) true then _ else _) = if e.activePart (p.wall s) false then _ else _
    rw [ite_eq_right (show ¬ e.activePart (p.wall s) true from fun h' => (show 0 < e.wallValue (p.wall s) from h').ne' h),
      ite_eq_right (show ¬ e.activePart (p.wall s) false from fun h' => (show e.wallValue (p.wall s) ≠ 0 from h') h)]
  · refine rec_prefix (hs false) hb (hZ false) (Q := fun d => noRealInterval d s) (fun c d h1 h2 => ?_) (c4 h)
    exact subset_empty_iff.1 ((interior_mono (inter_subset_inter_left _ (preimage_mono h1))).trans h2.subset)

/-! ### Good updates -/

/-- The paths are tame and uninterrupted deep in the ends. -/
def GoodU (p : Profile) (n : ℕ) (H D : ℝ) (u : Update) : Prop :=
  (∀ s i, Tame (1 / (n + 1)) H (walkArc u.draws s i)) ∧ Tame (1 / (n + 1)) H u.new ∧ ∀ e, u.draws.uninterrupted p e (D / 2)

/-- The record of a tame path. -/
theorem rec_tame {c : Curve} (hc : c.Simple) {g : PairOfCuts} {D s t : ℝ} (hm : Mid c g D s t) {n : ℕ} {H : ℝ}
    (hn : ∀ e : End, ∀ z ∈ e.near D, sdist (tip e) z ≤ 1 / (n + 1) / 2) (ht : Tame (1 / (n + 1)) H c) :
    (c.betweenCuts g).Simple ∧ (c.betweenCuts g).start ∈ sBall (pt 0) (1 / (n + 1)) ∧ (c.betweenCuts g).finish ∈ sBall pole (1 / (n + 1)) ∧
      Tame (1 / (n + 1)) H (c.betweenCuts g) := by
  have hr : (0 : ℝ) < 1 / (n + 1) := by positivity
  rw [hm.mid]
  refine ⟨N4_5B.simple_part hc hm.pos.le hm.lt hm.one.le, ?_, ?_, ht.part hc hm.pos.le hm.lt hm.one.le⟩
  · rw [N1_1J.part_start]
    exact lt_of_le_of_lt (hn .bottom _ (hm.low (mem_image_of_mem _ ⟨hm.pos.le, le_rfl⟩))) (half_lt_self hr)
  · rw [N1_1J.part_finish]
    exact lt_of_le_of_lt (hn .top _ (hm.high (mem_image_of_mem _ ⟨le_rfl, hm.one.le⟩))) (half_lt_self hr)

/-- **Good updates with the same ends** match near the ends. -/
theorem good_match (S : Sys k p) (n : ℕ) (H R : ℝ) (hR : 40 * S.L < R) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ (C : Copy S.A) (u v : Update),
    u ∈ S.fit D C → v ∈ S.fit D C → GoodU p n H D u → GoodU p n H D v → steO n (S.obs D C u).2 = steO n (S.obs D C v).2 →
      MatO H (S.obs D C u).2 (S.obs D C v).2 ∧ C.matchEnds p S.L D R (S.obs D C u).2 (S.obs D C v).2 := by
  have hL := S.hL
  obtain ⟨D₁, hD0, h1⟩ := near_small (ε := 1 / ((n : ℝ) + 1) / 2) (by positivity)
  refine ⟨max (D₁ + 40 * S.L) (2 * R + |H|), fun D hD C u v hu hv gu gv hs => ?_⟩
  have d1 : D₁ + 40 * S.L ≤ D := (le_max_left _ _).trans hD
  have d2 : 2 * R + |H| ≤ D := (le_max_right _ _).trans hD
  have hH := abs_nonneg H
  have hn : ∀ {r : ℝ}, D₁ ≤ r → ∀ e : End, ∀ z ∈ e.near r, sdist (tip e) z ≤ 1 / ((n : ℝ) + 1) / 2 := fun hr e z hz => h1 e z (near_anti hr hz)
  have hs1 : ((ste n ((S.obs D C u).2.1.1.1), ste n ((S.obs D C u).2.1.1.2.rev)), (ste n ((S.obs D C u).2.1.2.1), ste n ((S.obs D C u).2.1.2.2.rev)),
      ste n (S.obs D C u).2.2) = ((ste n ((S.obs D C v).2.1.1.1), ste n ((S.obs D C v).2.1.1.2.rev)),
        (ste n ((S.obs D C v).2.1.2.1), ste n ((S.obs D C v).2.1.2.2.rev)), ste n (S.obs D C v).2.2) := hs
  simp only [Prod.mk.injEq] at hs1
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ := hs1
  have ea : ∀ s i, ste n (walkArc (S.obs D C u).2.1 s i) = ste n (walkArc (S.obs D C v).2.1 s i) := fun s i => by
    cases s <;> cases i
    exacts [e2, e1, e4, e3]
  have arc : ∀ {u : Update}, u ∈ S.fit D C → GoodU p n H D u → ∀ s i, (walkArc (S.obs D C u).2.1 s i).Simple ∧
      (walkArc (S.obs D C u).2.1 s i).start ∈ sBall (pt 0) (1 / (n + 1)) ∧ (walkArc (S.obs D C u).2.1 s i).finish ∈ sBall pole (1 / (n + 1)) ∧
      Tame (1 / (n + 1)) H (walkArc (S.obs D C u).2.1 s i) := fun {u} hu gu s i => by
    obtain ⟨a, b, hm⟩ := mid_walk S (by linarith) hu.2.1 s i
    rw [show walkArc (S.obs D C u).2.1 s i = _ from arc_all _ s i]
    exact rec_tame (hu.2.1.1.2 s i).1 hm (hn (by linarith)) (gu.1 s i)
  have ma : ∀ s i, Mat H (walkArc (S.obs D C u).2.1 s i) (walkArc (S.obs D C v).2.1 s i) := fun s i => by
    obtain ⟨a1, a2, a3, a4⟩ := arc hu gu s i
    obtain ⟨b1, b2, b3, b4⟩ := arc hv gv s i
    exact mat_of_ste a1 b1 a2 a3 b2 b3 a4 b4 (ea s i)
  have mm : Mat H (S.obs D C u).2.2 (S.obs D C v).2.2 := by
    obtain ⟨a, b, hm⟩ := mid_middle S (by linarith) hu.2.2
    obtain ⟨a', b', hm'⟩ := mid_middle S (by linarith) hv.2.2
    obtain ⟨a1, a2, a3, a4⟩ := rec_tame hu.2.2.1.2.1 hm (hn (by linarith)) gu.2.1
    obtain ⟨b1, b2, b3, b4⟩ := rec_tame hv.2.2.1.2.1 hm' (hn (by linarith)) gv.2.1
    exact mat_of_ste a1 b1 a2 a3 b2 b3 a4 b4 e5
  have rv : ∀ s, Mat H (walkArc (S.obs D C u).2.1 s false).rev (walkArc (S.obs D C v).2.1 s false).rev := fun s =>
    (ma s false).rev (arc hu gu s false).1 (arc hv gv s false).1
  refine ⟨⟨⟨⟨ma .left true, ?_⟩, ma .right true, ?_⟩, mm⟩, fun e => ?_⟩
  · have := rv .left
    rwa [show walkArc (S.obs D C u).2.1 .left false = (S.obs D C u).2.1.1.2.rev from rfl,
      show walkArc (S.obs D C v).2.1 .left false = (S.obs D C v).2.1.1.2.rev from rfl, N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
  · have := rv .right
    rwa [show walkArc (S.obs D C u).2.1 .right false = (S.obs D C u).2.1.2.2.rev from rfl,
      show walkArc (S.obs D C v).2.1 .right false = (S.obs D C v).2.1.2.2.rev from rfl, N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
  · have hsh := shield_ge S C D e
    have hhe : D ≤ C.height S.L D true e := by
      have : 0 ≤ ((C.y e : ℕ) : ℝ) * S.L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      show D ≤ D + (C.y e : ℕ) * S.L
      linarith
    exact ⟨fun s i => ordered_of_mat (ma s i) (by linarith) e,
      rec_unint S (by linarith) hu.2.1 (by linarith) (by linarith) (unint_mono (by linarith) (gu.2.2 e)),
      rec_unint S (by linarith) hv.2.1 (by linarith) (by linarith) (unint_mono (by linarith) (gv.2.2 e)),
      ordered_of_mat mm (by linarith) e⟩

/-! ### The records with their ends -/

theorem fits_mid {c : Curve} {g : PairOfCuts} {D s t : ℝ} (hm : Mid c g D s t) : Fits (c.betweenCuts g) (c.ends g) := by
  rw [Fits, hm.mid, hm.bot, hm.top]
  exact ⟨by rw [N1_1J.part_finish, N1_1J.part_start], by rw [N31_6.finish_rev, N1_1J.part_start, N1_1J.part_finish]⟩

theorem whole_obs (S : Sys k p) {C : Copy S.A} {D : ℝ} (hm : C.measurable p S.L D) (hD : 40 * S.L ≤ D) {z : Output} (hz : FineO z)
    (h : z ∈ C.wTest p S.L D ×ˢ C.mTest S.L D true false) : Whole (C.observe p S.L D z) := by
  have hL := S.hL
  have h2 : whole (C.observe p S.L D z) = z := Prod.ext (hm.2.2.2 _ h.1) (hm.2.2.1 true _ h.2)
  obtain ⟨a, b, hb⟩ := mid_middle S (by linarith) h.2
  refine ⟨by rw [h2]; exact hz, fits_mid hb, fun s i => ?_⟩
  obtain ⟨a, b, hb⟩ := mid_walk S hD h.1 s i
  show Fits (walkArc (z.1.record (C.wCut p S.L D)) s i) _
  rw [show walkArc (z.1.record (C.wCut p S.L D)) s i = _ from arc_all _ s i]
  exact fits_mid hb

end IGBlueprint.Lib.N12_2Fin.Osc
