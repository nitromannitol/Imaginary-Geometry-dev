import IGBlueprint.Lib.N78_1FinUqg
import IGBlueprint.Lib.N78_TrlFinSlv
import IGBlueprint.Lib.N78_LshFinEnd
import IGBlueprint.Lib.N78_CcdFinAsm
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N80_5FinJnMkn4

/-!
# Node 78.1: `CutUnique` and `CutCoding` over the common words `N78_1FinWrd`

`cutUnique` is the proof of `N78_LshFin`, `cutCoding` the proof of `N78_CcdFin`, unchanged. Those two modules import the files `OP78_1_*` of the
other group and through them node files with open theorems, so they cannot be used in a proof which is to be installed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_TrlFin
open IGBlueprint.E3 IGBlueprint.Lib.N78_LshFin

section Shift

/-- What `crossing` says on one path. -/
theorem good_of {I : AnnularCut} {x B : DirectedPair} (h : crossProp I x B) : Good I B.1 ∧ Good I B.2 := by
  obtain ⟨⟨⟨h1, -⟩, -⟩, p1, p2, -⟩ := h
  obtain ⟨a1, -, a2, a3, a4, a5⟩ := h1 false
  obtain ⟨b1, -, b2, b3, b4, b5⟩ := h1 true
  exact ⟨⟨a1, a2, a3, a4, p1, fun j => a5 j false⟩, ⟨b1, b2, b3, b4, p2, fun j => b5 j false⟩⟩

theorem turn_good {I : AnnularCut} {k : ℤ} {B : Curve} (h : Good (turnCut I k) B) : Good I B := by
  refine ⟨h.simple, h.finish, h.strip, h.first, h.fin, fun j => ?_⟩
  have h1 := h.turned (j - k)
  have e : deck (j - k) (value ((turnCut I k).start false)) = deck j (value (I.start false)) := by
    show deck (j - k) (((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I) = deck j ((I.driver : ℂ) * Complex.I)
    unfold deck; push_cast; ring
  rwa [e] at h1

theorem stub_start {e : PlaneRay} (he : e.generated) (T : ℝ) : (e.prefixTo T).run 0 = pt 0 := by
  obtain ⟨φ, hm, -, hmaps, hsurj, hrun⟩ := stub_clock he T
  obtain ⟨s, hs, h⟩ := hsurj 0 ⟨le_rfl, zero_le_one⟩
  have h0 : φ 0 = 0 := le_antisymm ((hm ⟨le_rfl, zero_le_one⟩ hs hs.1).trans_eq h) (hmaps ⟨le_rfl, zero_le_one⟩).1
  rw [← h0, hrun 0 ⟨le_rfl, zero_le_one⟩]
  simp [stubFn]

/-- `0` is met at the start only. -/
theorem zero_inside {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : A.run r ≠ pt 0 := fun h =>
  disjoint_left.1 hA.2.2 ⟨r, hr, rfl⟩ (Or.inl h)

theorem starts {I : AnnularCut} {k : ℤ} {A B : Curve} {s : Bool} (h : A.start = I.start s) (h' : B.start = (turnCut I k).start s) :
    value (B.run 0) = value (A.run 0) + (k * fullTurn : ℝ) * Complex.I := by
  change A.run 0 = _ at h
  change B.run 0 = _ at h'
  rw [h, h']
  cases s
  · show (((I.driver + k * fullTurn : ℝ) : ℂ)) * Complex.I = (I.driver : ℂ) * Complex.I + _
    push_cast; ring
  · show (((I.force + k * fullTurn : ℝ) : ℂ)) * Complex.I = (I.force : ℂ) * Complex.I + _
    push_cast; ring

/-- The mark is read at the same point after a turn. -/
theorem mark_turn (I : AnnularCut) (k : ℤ) :
    (turnCut I k).logPoint ((turnCut I k).force * Complex.I) = I.logPoint (I.force * Complex.I) := by
  show I.logPoint (((I.force + k * fullTurn : ℝ) : ℂ) * Complex.I) = _
  rw [turn_height, logPoint_turn]

/-- `LiftShift`. -/
theorem liftShift : LiftShift := by
  intro o x s hx1 hx2 _ I k B B' hI hB hB'
  obtain ⟨-, -, -, hmk, hsep, hsm, -⟩ := hI
  have hn : Numbers I := ⟨hmk, hsep, hsm⟩
  obtain ⟨e, he, hse, -⟩ := hmk.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := banks hmk hsep hsm (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have s0 : I.stub.run 0 = pt 0 := by rw [hse]; exact stub_start he _
  obtain ⟨g1, g2⟩ := good_of hB
  obtain ⟨g1', g2'⟩ := good_of hB'
  obtain ⟨-, -, -, ⟨e1, i1⟩, ⟨e2, i2⟩, -⟩ := hB
  obtain ⟨-, -, -, ⟨e1', i1'⟩, ⟨e2', i2'⟩, -⟩ := hB'
  have G1' : Good I B'.1 := turn_good g1'
  have G2' : Good I B'.2 := turn_good g2'
  have E1' : B'.1.map (I.logPoint ∘ value) = x.1.part (x.1.firstTime {I.stub.finish}) (x.1.firstTime (frontier I.outer.region)) := e1'
  have E2' : B'.2.map (I.logPoint ∘ value) = x.2.part (x.2.firstTime {I.logPoint (I.force * Complex.I)})
      (x.2.firstTime (frontier I.outer.region)) := by
    rw [← mark_turn I k]; exact e2'
  have u := fun (c : Curve) (K : Set Sph) => N4_1.firstTime_mem c K
  have n1 := ends_ne H hmk g1 e1
  have n2 := ends_ne H hmk g2 e2
  refine Prod.ext ?_ ?_
  · exact shifted H hmk g1 G1' e1 E1' (fun r hr => by rw [s0]; exact zero_inside hx1 (inside_unit (u _ _) (u _ _) n1 hr)) (starts i1 i1')
  · exact shifted H hmk g2 G2' e2 E2' (fun r hr => by rw [s0]; exact zero_inside hx2 (inside_unit (u _ _) (u _ _) n2 hr)) (starts i2 i2')

/-- **`CutUnique`.** -/
theorem cutUnique : CutUnique := cutUnique_of_liftShift liftShift

end Shift

section Coding
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N79_1FedBev (run_meas)

attribute [-instance] IGBlueprint.curveTopology

theorem line_meas (j : Bool) : Measurable fun w : Pairs => lineG w.1 w.2 j := by
  have hx : Measurable fun w : Pairs => pr w.1 j := by
    cases j
    · exact measurable_fst.fst
    · exact measurable_fst.snd
  have hc : Measurable fun w : Pairs => w.2 j := (measurable_pi_apply j).comp measurable_snd
  have ha : Measurable fun w : Pairs => arriveG w.1 w.2 j := Lib.N78_CcdFin.ft_meas hx (run_meas hc measurable_const)
  exact Lib.CurveMeas.measurable_join.comp (hc.prodMk (Lib.CurveMeas.measurable_part.comp (hx.prodMk (ha.prodMk measurable_const))))

theorem obsG_meas (e : Exp) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) : Measurable fun w : Pairs => obsG e δ w.1 w.2 := by
  have hm : Measurable fun w : Pairs => (lineG w.1 w.2 false, lineG w.1 w.2 true) := (line_meas false).prodMk (line_meas true)
  have hd := (hδ e).comp hm
  exact measurable_comap_iff.2 (hm.prodMk (hd.fst.prodMk (hd.snd.fst.prodMk (hd.snd.snd.prodMk (measurable_const.prodMk measurable_const)))))

theorem cut_meas (e : Exp) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (s : ℝ) :
    Measurable fun v : (Pairs × Curve) × ((ℝ × ℝ × ℝ) × DirectedPair) =>
      (⟨obsG e δ v.1.1.1 v.1.1.2, v.1.2, s, v.2.1.1, v.2.1.2.1, v.2.1.2.2⟩ : AnnularCut) :=
  measurable_comap_iff.2 (((obsG_meas e δ hδ).comp measurable_fst.fst).prodMk (measurable_fst.snd.prodMk (measurable_const.prodMk
    (measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.fst.prodMk measurable_snd.fst.snd.snd)))))

/-- **`CutCoding`.** -/
theorem cutCoding : CutCoding := by
  intro e δ hδ s
  have hM := Lib.N78_CcdFin.marked_ana Piece.rayAnalytic
  have h := Lib.N78_CcdFin.solves_ana hM (cut_meas e δ hδ s) (x := fun v => v.1.1.1) (B := fun v => v.2.2) measurable_fst.fst.fst measurable_snd.snd
  obtain ⟨Y, i1, i2, R, hR, hP⟩ := h
  have hC : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  refine ⟨((ℝ × ℝ × ℝ) × DirectedPair) × Y, inferInstance, inferInstance, {q | R ((q.1, q.2.1), q.2.2)}, Prod.fst, ?_, measurable_fst, ?_⟩
  · exact measurableSet_setOfPred.2 (hR.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  · intro w t _ _ _ n B
    constructor
    · rintro ⟨⟨_, y⟩, h1, rfl⟩
      exact (hP ((w, t), (n, B))).2 ⟨y, h1⟩
    · intro h1
      obtain ⟨y, hy⟩ := (hP ((w, t), (n, B))).1 h1
      exact ⟨((n, B), y), hy, rfl⟩

end Coding

end IGBlueprint.Lib.N78_TrlFin
