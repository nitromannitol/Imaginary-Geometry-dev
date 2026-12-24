import IGBlueprint.Lib.N12_2FinViwSel

/-!
# Node 12.2: the records of matching chords

* `record_mat`: the records of two chords which match off a band match, for cuts beyond the band (also if a cut is not visited).
* `ste_mat`: matching records have the same ends, seen in balls off the band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N12_1Fin (Mat)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {H : ℝ}

/-! ### The records -/

theorem cut_finish {c : Curve} (hc : c.Simple) (Z : Region) :
    (c.cutTo .bottom Z).finish = c.rev.run (c.rev.firstTime Z) ∧ (c.cutTo .top Z).finish = c.run (c.firstTime Z) := by
  have key : ∀ a : Curve, a.Simple → ((a.after (a.through Z)).rev).finish = a.run (a.firstTime Z) := fun a ha => by
    rw [N14_1.after_through_simple ha, N31_6.finish_rev, N1_1J.part_start]
  refine ⟨key _ (N14_1.simple_rev hc), ?_⟩
  have h := key c.rev.rev (by rwa [N14_1.rev_rev_curve])
  rw [N14_1.rev_rev_curve] at h
  show ((c.rev.rev.after (c.rev.rev.through Z)).rev).finish = _
  rw [N14_1.rev_rev_curve]; exact h

theorem first_in {c : Curve} {Z N : Set Sph} (hZ : IsClosed Z) (h : Z ⊆ N) (h1 : c.finish ∈ N) : c.run (c.firstTime Z) ∈ N := by
  rw [fst_run]
  rcases fst_hit (c := c) hZ with h2 | h2
  · exact h h2
  · rw [h2]; rwa [show c.finish = c.rep 1 from N1_2.run_eq_rep c 1] at h1

/-- **The records match.** -/
theorem record_mat {c d : Curve} (hc : Good c) (hd : Good d) (hm : Mat H c d) {g : PairOfCuts} {R : ℝ} (hR : |H| ≤ R)
    (h1 : ∀ e, IsClosed (g e)) (h2 : ∀ e, g e ⊆ e.near R) :
    (c.betweenCuts g).Simple ∧ (d.betweenCuts g).Simple ∧ Mat H (c.betweenCuts g) (d.betweenCuts g) ∧
      (c.betweenCuts g).start ∈ End.bottom.near R ∧ (c.betweenCuts g).finish ∈ End.top.near R := by
  obtain ⟨e', he'⟩ := hm.rev hc.1 hd.1
  obtain ⟨e, he⟩ := hm
  have he : MatE H c d e := he
  have he' : MatE H c.rev d.rev e' := he'
  have off : ∀ (e : End) (x : Sph), x ∈ e.near R → x ∉ band 0 |H| := fun e x hx => disjoint_left.1 (near_band hR) hx
  have f1 : c.rev.finish ∈ End.bottom.near R := by rw [N31_6.finish_rev, hc.2.1]; exact tip_near .bottom R
  have f2 : c.finish ∈ End.top.near R := by rw [hc.2.2.1]; exact tip_near .top R
  have gd : ∀ e, Disjoint (g e) (band 0 |H|) := fun e => (near_band hR).mono_left (h2 e)
  set x := c.rev.run (c.rev.firstTime (g .bottom)) with hx
  set y := c.run (c.firstTime (g .top)) with hy
  have x' : d.rev.run (d.rev.firstTime (g .bottom)) = x := (point_mat he' (h1 _) (gd _) (off _ _ f1)).symm
  have y' : d.run (d.firstTime (g .top)) = y := (point_mat he (h1 _) (gd _) (off _ _ f2)).symm
  have xN : x ∈ End.bottom.near R := first_in (h1 _) (h2 _) f1
  have yN : y ∈ End.top.near R := first_in (h1 _) (h2 _) f2
  have ec : c.betweenCuts g = c.part (fst' c {x}) (fst' c {y}) := by
    show c.part (c.firstTime {(c.cutTo .bottom (g .bottom)).finish}) (c.firstTime {(c.cutTo .top (g .top)).finish}) = _
    rw [(cut_finish hc.1 _).1, (cut_finish hc.1 _).2]; rfl
  have ed : d.betweenCuts g = d.part (fst' d {x}) (fst' d {y}) := by
    show d.part (d.firstTime {(d.cutTo .bottom (g .bottom)).finish}) (d.firstTime {(d.cutTo .top (g .top)).finish}) = _
    rw [(cut_finish hd.1 _).1, (cut_finish hd.1 _).2, x', y']; rfl
  have on : ∀ z ∈ c.trace, c.rep (fst' c {z}) = z := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← fst_run, N15_1.firstTime_run hc.1 ht]
  have sx : c.rep (fst' c {x}) = x := on x (by rw [← N14_1.trace_rev_eq]; exact N9_8.run_mem_trace _ _)
  have sy : c.rep (fst' c {y}) = y := on y (N9_8.run_mem_trace _ _)
  have hne : fst' c {x} ≠ fst' c {y} := fun h => by
    rw [h, sy] at sx
    rw [sx] at yN
    exact disjoint_left.1 (near_disj (by linarith [abs_nonneg H])) xN yN
  have dx : fst' d {x} = e (fst' c {x}) := first_iso isClosed_singleton e (he.iff_off (disjoint_singleton_left.2 (off _ _ xN)))
  have dy : fst' d {y} = e (fst' c {y}) := first_iso isClosed_singleton e (he.iff_off (disjoint_singleton_left.2 (off _ _ yN)))
  rw [ec, ed, dx, dy]
  refine ⟨part_simple hc.1 hne, part_simple hd.1 (e.injective.ne hne), part_mat hc.1 hd.1 he hne, ?_, ?_⟩
  · rw [N1_1J.part_start, N1_2.run_eq_rep, sx]; exact xN
  · rw [N1_1J.part_finish, N1_2.run_eq_rep, sy]; exact yN

/-! ### The ends of the records -/

theorem ste_mat {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hm : Mat H a b) {n : ℕ}
    (hB : ∀ e, band 0 |H| ⊆ (sBall (tip e) (1 / (n + 1)))ᶜ) (h0 : a.start ∈ sBall (pt 0) (1 / (n + 1)))
    (h1 : a.finish ∈ sBall pole (1 / (n + 1))) : ste n a = ste n b := by
  obtain ⟨e', he'⟩ := hm.rev ha hb
  obtain ⟨e, he⟩ := hm
  refine Prod.ext (through_mat ha hb he (N6_3.isClosed_outside _ _) (hB .bottom) fun h => h h0)
    (through_mat (N14_1.simple_rev ha) (N14_1.simple_rev hb) he' (N6_3.isClosed_outside _ _) (hB .top) fun h => h ?_)
  rw [N31_6.start_rev]; exact h1

end IGBlueprint.Lib.N12_2Fin
