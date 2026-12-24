import IGBlueprint.Lib.N47_4FinWhd
import IGBlueprint.Lib.N40_1FinTrace
import IGBlueprint.Lib.N47_2FinPieStp
import IGBlueprint.Lib.N48_4FinSrv

/-!
# Node 47.4, `StopStep`: single steps

`firstHit_mem`, `firstHit_le`: the first hit of a closed set. `flow_same`, `walk_same`: a test which does not fire before the natural end of a step gives the
step without a test. `flow_stop`: a step whose test fires. `flow_end_ready`: if the tip is inside, the letter can go on, so the step had no natural end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N7_3Fin (map_facts)

variable {k : ℝ} {x : Outward} {i j : BoundaryTurn} {b : Steps} {v : BoundaryPlan}

/-! ### First hits -/

theorem firstHit_le {A : Region} {X : ℝ≥0 → Sph} {t : ℝ≥0} (h : X t ∈ A) : HitProgram.firstHit A X ≤ t := sInf_le ⟨t, h, rfl⟩

theorem firstHit_mem {A : Region} {X : ℝ≥0 → Sph} (hA : IsClosed A) (hX : Continuous X) (h : HitProgram.firstHit A X < ⊤) :
    X (HitProgram.firstHit A X).toNNReal ∈ A := by
  set S := {t | X t ∈ A} with hS
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    unfold HitProgram.firstHit at h
    rw [show {t | X t ∈ A} = ∅ from hn, image_empty, sInf_empty] at h
    exact lt_irrefl _ h
  have h1 : sInf S ∈ S := (hA.preimage hX).csInf_mem hne (OrderBot.bddBelow _)
  have h2 : HitProgram.firstHit A X = (sInf S : ℝ≥0) := by
    refine le_antisymm (firstHit_le h1) (le_sInf ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hr)
  rw [h2, ENNReal.toNNReal_coe]
  exact h1

theorem firstHit_empty (X : ℝ≥0 → Sph) : HitProgram.firstHit ∅ X = ⊤ := by
  unfold HitProgram.firstHit
  rw [show {t : ℝ≥0 | X t ∈ (∅ : Region)} = ∅ from rfl, image_empty, sInf_empty]

/-! ### Steps with and without a test -/

theorem flowT_same {θ : ℝ} {τ : ℝ≥0∞} (h : (x.state.strand k θ).life < τ) :
    N47_3Fin.flowT x k θ τ = N47_3Fin.flowT x k θ ⊤ := by
  have h1 : min τ (x.state.strand k θ).life = (x.state.strand k θ).life := min_eq_right h.le
  have h2 : ¬ τ ≤ (x.state.strand k θ).life := not_le.2 h
  have h3 : ¬ (x.state.strand k θ).life = ⊤ := (h.trans_le le_top).ne
  unfold N47_3Fin.flowT Outward.push SwitchState.advance
  simp only [h1, h.le, h2, min_top_left, le_top, top_le_iff, h3, decide_true, decide_false, ite_false]

theorem flow_same (hθ : i.θ = j.θ) (hj : j.test x.log (x.state.strand k j.θ) = ⊤)
    (h : (x.state.strand k i.θ).life < i.test x.log (x.state.strand k i.θ) ∨ i.test x.log (x.state.strand k i.θ) = ⊤) :
    x.flow k i = x.flow k j := by
  have h1 : ∀ i : BoundaryTurn, x.flow k i = N47_3Fin.flowT x k i.θ (i.test x.log (x.state.strand k i.θ)) := fun i => rfl
  rw [h1, h1 j, hj, ← hθ]
  rcases h with h | h
  · exact flowT_same h
  · rw [h]

theorem walk_same (hθ : i.θ = j.θ) (ha : i.atTie = j.atTie) (hj : j.walk x.log (wside x k i) = ⊤)
    (h : Outward.lengthToVertex (x.state.turn k i.θ) (wside x k i) < i.walk x.log (wside x k i) ∨ i.walk x.log (wside x k i) = ⊤) :
    x.goAlong k i = x.goAlong k j := by
  obtain ⟨θ, s, T, S⟩ := i
  obtain ⟨θ', s', T', S'⟩ := j
  obtain rfl : θ = θ' := hθ
  obtain rfl : s = s' := ha
  unfold wside at h hj
  unfold Outward.goAlong Outward.push
  simp only at h hj ⊢
  rcases h with h | h
  · have h1 := min_eq_right h.le
    have h2 := not_le.2 h
    have h3 := (h.trans_le le_top).ne
    simp only [hj, h1, h.le, h2, min_top_left, le_top, top_le_iff, h3, decide_true, decide_false, ite_false]
  · simp only [hj, h]

/-! ### The end of a step inside -/

/-- At an interior tip the last letter can go on. -/
theorem flow_end_ready (hk : flowing k) {y : Outward} (hfit : Fit k b v y.state.chart y.state.past y.state.w y.state.last)
    (ht : y.state.past.finish ∈ half) (hi : i ∈ v) : (y.state.turn k i.θ).ready := by
  have near : ∀ᶠ z in 𝓝 (0 : ℝ), y.state.chart (realPt z) ∈ half := by
    have h1 : Tendsto realPt (𝓝 0) (𝓝[closure half] (realPt 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0, Eventually.of_forall fun y => N6_4Fin.realPt_mem y⟩
    have h2 := (hfit.geo.cont (realPt 0) (N6_4Fin.realPt_mem 0)).tendsto.comp h1
    have h3 : y.state.chart (realPt 0) = y.state.past.finish := hfit.geo.tip
    rw [h3] at h2
    exact h2.eventually (N17_2Far.isOpen_half.mem_nhds ht)
  refine ready_iff.2 ⟨turnW_ordered hfit.ord _, fun e => ?_⟩
  refine Wal.back_read hk hfit hi (e := e) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with z hz hz'
  have h1 : z ∈ e.ray := by
    have : e.sign * 0 < e.sign * z := hz'
    rwa [mul_zero] at this
  by_contra hcon
  exact Pie.real_off hfit.geo h1 hcon hz

theorem seg_end {w : Word} {a : Stage} (h : Reg w a) (t : ℝ≥0) : (a.segment t).finish = pt (a.η t) := N40_1Fin.seg_finish h t

/-- **An active step which ends inside had no natural end.** -/
theorem flow_early (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π)
    (hfit : Fit k b v x.state.chart x.state.past x.state.w x.state.last) (hi : i ∈ v)
    (hg : N42_1Fin.Good k (x.state.turn k i.θ) (x.state.strand k i.θ)) (hl : (x.state.strand k i.θ).life < ⊤)
    (hin : x.state.chart (pt ((x.state.strand k i.θ).η (x.state.strand k i.θ).life.toNNReal)) ∈ half) : False := by
  set a := x.state.strand k i.θ with ha
  set T := a.life.toNNReal with hT
  have hT' : (T : ℝ≥0∞) ≤ a.life := (ENNReal.coe_toNNReal hl.ne).le
  have h1 := (flow_fit hk hu hfit hi hg.ok hT').1
  have hp := hg.ok.reg.pieceAll hk (turnW_ordered hfit.ord (i.θ - x.state.last)) hg.ok.pos hT'
  let y : Outward := ⟨⟨⟨x.state.chart ∘ a.zipChart T, a.reword (x.state.turn k i.θ) T, x.state.h, x.state.past.join ((a.segment T).map x.state.chart), false⟩,
    i.θ, []⟩, [], 0⟩
  have h2 : y.state.past.finish ∈ half := by
    rw [← h1.geo.tip]
    show x.state.chart (a.zipChart T (pt 0)) ∈ half
    rw [hp.geo.tip, seg_end hg.ok.reg]
    exact hin
  have h3 := flow_end_ready hk (y := y) h1 h2 hi
  rw [turn_eq, show y.state.last = i.θ from rfl, sub_self] at h3
  exact hg.thr hl (ready_same h3)

end IGBlueprint.Lib.N47_4Fin
