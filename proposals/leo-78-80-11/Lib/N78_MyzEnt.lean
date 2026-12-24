import IGBlueprint.Lib.N78_MhdMis
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_LshFinCut
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N72_9FinCovCor
import IGBlueprint.Lib.N61_3FinPln
import IGBlueprint.Lib.N77_5FinFstLenLft
import IGBlueprint.Lib.N46_1DiskGood
import IGBlueprint.Lib.N9_3_CapBank
import IGBlueprint.Lib.N77_4StubsSplit
import IGBlueprint.Lib.N78_MxyTxt

/-!
# Node 78.1, `WordStepT`: the entrance of the last chamber

* `cross_read`: a point of the lifted crossing is read on the path.
* `enter_read`: the entrance of the last chamber is read on the moving path.
* `enter_start`: (first path moving) if the entrance is read at the tip of the stub, it is the start of the first path; for an entrance on the held path is read there, and
  the two parts of the left edge in the banks meet only at the driver.
* `special_cum`: in this case the marks of the word are away from 0.
* `look_start`: the start of the chart of a gap lens is read on the held path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mhd (arms_of separated_of shift_back)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A B M : Curve} {D : Chamber}

theorem cross_read (hI : I.marked) {s : Bool} (o : I.ordered (if s then (A, B) else (B, A))) (hl : logCrossing I s M B) {v : Sph} (hv : v ∈ B.trace) :
    I.logPoint (value v) ∈ M.trace := by
  have o' : I.ordered (if !s then (B, A) else (A, B)) := by cases s <;> exact o
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o'
  have hc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine (N78_LshFin.logPoint_cont I hI).comp (N9_3.continuousOn_value.mono fun s hs h => P.pole (h ▸ hs)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact P.re t ht
  have h1 : I.logPoint (value v) ∈ (B.map (I.logPoint ∘ value)).trace := by
    rw [N61_3Fin.map_trace hc]; exact ⟨_, hv, rfl⟩
  rw [hl.1] at h1
  exact N72_9FinCov.part_sub M (N77_4StubsSplit.firstTime_mem _ _) (N77_4StubsSplit.firstTime_mem _ _) h1

theorem enter_read (hI : I.marked) (hs : I.separated) {s : Bool} (o : I.ordered (if s then (A, B) else (B, A))) (hl : logCrossing I s M B)
    (hD : D ∈ I.disks A s) (hne : (closure D.U ∩ I.oneEdge).Nonempty) : I.logPoint (value D.enter) ∈ M.trace :=
  cross_read hI o hl (IGBlueprint.PassesProof.passes I hI hs A B s o D hD hne).1

/-- A piece of the left edge. -/
theorem line_trace {x y : ℝ} {z : Sph} (h : z ∈ ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace) : ∃ t ∈ uIcc x y, z = pt ((t : ℂ) * Complex.I) := by
  rw [N61_3Fin.map_trace (N79_1Rul.cont_timesI.continuousOn), N46_1.trace_linePiece] at h
  obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := h
  refine ⟨x + u * (y - x), ?_, rfl⟩
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]; exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  · rw [uIcc_of_ge h]; exact ⟨by nlinarith [u.2.2], by nlinarith [u.2.1]⟩

/-- The nearest contacts, on their sides and on the held line. -/
theorem near_facts (hI : I.marked) (o : I.ordered (B, A)) :
    pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace ∧ pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ A.trace ∧
      I.nearestBase A .right ≤ I.driver ∧ I.driver ≤ I.nearestBase A .left := by
  have hs := separated_of hI o
  obtain ⟨-, P⟩ := arms_of hI.2.2.2.1 o
  have hH : IGBlueprint.Piece.N78_LastChamber.Held I.modulus I.force A := by
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact ⟨q1, q2, q3, q4, q5, P.pole⟩
  refine ⟨IGBlueprint.Piece.near_right hs hH, IGBlueprint.Piece.near_left hs hH, ?_, ?_⟩
  · refine csSup_le ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hs.2]⟩, ?_⟩ fun y hy => hy.1.2
    have h1 := (P.shift (-1)).start
    have h2 : pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) = (AnnularCut.liftShift A (-1)).start := by
      rw [h1]; congr 3; push_cast; ring
    rw [h2]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · refine le_csInf ⟨I.force, ⟨by linarith [hs.1], le_rfl⟩, ?_⟩ fun y hy => hy.1.1
    rw [← P.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- A point of the shifted held line is read on the held path. -/
theorem shift_read (hI : I.marked) (o : I.ordered (B, A)) (hl : logCrossing I true M A) {j : ℤ} {ζ : ℂ} (h : pt ζ ∈ (AnnularCut.liftShift A j).trace) :
    I.logPoint ζ ∈ M.trace := by
  obtain ⟨-, P⟩ := arms_of hI.2.2.2.1 o
  have h1 := cross_read (s := true) (A := B) hI o hl (shift_back P.pole h)
  have h2 : I.logPoint (value (pt (ζ - fullTurn * j * Complex.I))) = I.logPoint ζ := by
    rw [← N78_LshFin.logPoint_per I j]
    congr 1
    show ζ - fullTurn * j * Complex.I + _ = ζ
    push_cast; ring
  rwa [h2] at h1

/-- **The entrance at the tip is the start of the first path.** -/
theorem enter_start (hI : I.marked) (o : I.ordered (B, A)) (hl : logCrossing I true M A) (hD : D ∈ I.disks A false) (ht : I.stub.finish ∉ M.trace)
    (he : I.logPoint (value D.enter) = I.stub.finish) : D.enter = I.start false := by
  obtain ⟨n1, n2, l1, l2⟩ := near_facts hI o
  have fin : ∀ d : Curve, d.finish ∈ d.trace := fun d => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := hD.2.2.2.1
  have h1 : D.enter ∈ (((linePiece I.driver (I.nearestBase A .right)).map (atInfinity (fun z => z*Complex.I))).join
     ((AnnularCut.liftShift A (-1)).between (pt ((I.nearestBase A .right)*Complex.I)) (AnnularCut.liftShift A (-1)).finish)).trace := h1
  have h2 : D.enter ∈ (((linePiece I.driver (I.nearestBase A .left)).map (atInfinity (fun z => z*Complex.I))).join
     (A.between (pt ((I.nearestBase A .left)*Complex.I)) A.finish)).trace := h2
  rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start (d := AnnularCut.liftShift A (-1)) n1).symm)] at h1
  rw [N7_3Fin.trace_join ((N79_1Rul.line_spec _ _).2.1.trans (IGBlueprint.Piece.between_start n2).symm)] at h2
  rcases h2 with h2 | h2
  swap
  · exact absurd (he ▸ cross_read (s := true) (A := B) hI o hl (IGBlueprint.Piece.between_sub n2 (fin _) h2)) ht
  obtain ⟨t, h3, e⟩ := line_trace h2
  rcases h1 with h1 | h1
  swap
  · have h4 := IGBlueprint.Piece.between_sub n1 (fin _) h1
    rw [e] at h4 he
    exact absurd (he ▸ shift_read hI o hl h4) ht
  obtain ⟨t', h3', e'⟩ := line_trace h1
  have h5 : t = t' := by
    have := congrArg Complex.im (OnePoint.coe_injective (e.symm.trans e'))
    simpa using this
  rw [uIcc_of_le l2] at h3
  rw [uIcc_of_ge l1] at h3'
  have h6 : t = I.driver := le_antisymm (h5 ▸ h3'.2) h3.1
  rw [e, h6]; rfl

/-- **The marks of the special word are away from 0.** -/
theorem special_cum (hI : I.marked) (o : I.ordered (B, A)) (hl : logCrossing I true M A) (hD : D ∈ I.disks A false) (ht : I.stub.finish ∉ M.trace)
    (he : D.enter = I.start false) (s : Side) : (I.word p false A D).cum s 0 = 0 := by
  obtain ⟨n1, n2, -, -⟩ := near_facts hI o
  have hc := N79_1Rul.chart_strip hD.2.1
  have hz : I.logPoint ((I.driver : ℂ) * Complex.I) = I.stub.finish := hI.2.2.2.2.2.1
  have val : ∀ σ : Side, (value (InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)))).re ≠ 0 := fun σ h => by
    obtain ⟨x, -, hx⟩ := N78_Mto.base_side (second := false) (A := A) (B := B) hI o rfl hD he σ
    have q := Classical.epsilon_spec (p := fun z => z ∈ closure half ∧ D.chart z = pt ((I.nearestBase A σ : ℂ) * Complex.I))
      ⟨_, N78_2Mark.realPt_mem_closure x, hx⟩
    have e : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)) = realPt x :=
      hc.2 q.1 (N78_2Mark.realPt_mem_closure _) (q.2.trans hx.symm)
    rw [e] at h
    have h0 : x = 0 := h
    have h1 : pt ((I.nearestBase A σ : ℂ) * Complex.I) = pt ((I.driver : ℂ) * Complex.I) := by
      rw [← hx, h0]; exact hc.1.2.1.trans he
    refine ht ?_
    rw [← hz, ← show I.logPoint ((I.nearestBase A σ : ℂ) * Complex.I) = I.logPoint ((I.driver : ℂ) * Complex.I) from congrArg I.logPoint (OnePoint.coe_injective h1)]
    cases σ
    · exact cross_read (s := true) (A := B) hI o hl n2
    · exact shift_read hI o hl n1
  have one : ∀ a b : ℝ, a ≠ 0 → (∑ i : Fin [(a, b)].length, if |([(a, b)].get i).1| ≤ 0 then ([(a, b)].get i).2 else 0) = 0 := fun a b h => by
    simp [h]
  have e : I.word p false A D = ⟨[((value (InverseOn D.chart (closure half) (pt ((I.nearestBase A .left : ℂ) * Complex.I)))).re, p.right)],
      [((value (InverseOn D.chart (closure half) (pt ((I.nearestBase A .right : ℂ) * Complex.I)))).re, p.left)]⟩ :=
    (ite_eq_right (t := p.word) Bool.false_ne_true).trans (ite_eq_left he)
  rw [e]
  cases s
  · exact one _ _ (val .left)
  · exact one _ _ (val .right)

/-- The start of the chart of a lens on the line of `q` is read on `q`. -/
theorem look_start {a c : Passage} {q : Curve} (ha : a.lifts q) {l : Lens} (hl : l.incident a c) : N78_Mxy.look l (pt 0) ∈ q.trace := by
  obtain ⟨s, t, S⟩ := N77_5Second.exists_span hl.1 ha.1 hl.2.2.1
  obtain ⟨φ, ψ, C⟩ := N77_5FinFst.Len.exists_clk ha
  have h0 : pt 0 ∈ closure half := N78_2Mark.realPt_mem_closure 0
  have h1 : N78_Mxy.look l (pt 0) = N77_5FinFst.Len.ex a s := (ite_eq_left h0).trans (congrArg expPacked S.entry)
  rw [h1, ← C.run s S.s0]
  exact ⟨_, C.mφ S.s0, rfl⟩

end IGBlueprint.Lib.N78_Myz
