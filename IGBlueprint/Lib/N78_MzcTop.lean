import IGBlueprint.Lib.N78_MzcPin
import IGBlueprint.Lib.N78_MzcTim
import IGBlueprint.Lib.N78_MzaTop
import IGBlueprint.Lib.N78_MzeWal
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N77_1FinLin
import IGBlueprint.Lib.N78_BdsEnd
import IGBlueprint.Lib.N78_BaxEnd
import IGBlueprint.Lib.N78_BtlEnd

/-!
# Node 78.1, `cx_mass`: the lens step

`lensPart`: `LensPart K` for every condition `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Muf (wOf ta)
open IGBlueprint.Lib.N78_Bds (Once SideReads)

attribute [-instance] IGBlueprint.curveTopology

/-- What holds for almost every sample on `Base`. -/
structure Smp (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : Prop where
  base : Base e x γ
  good : DecorGood p e δ x γ
  dec : δ e (two e x γ) = Datum.trueDec p e (two e x γ)
  once : Once (two e x γ)
  reads : ∀ y, SideReads e (two e x γ) y

/-- The good set. -/
def smpSet (p : PairParameters) (e : Exp) (δ : Decor) (j : Bool) : Set (DirectedPair × (Ray × Ray)) :=
  {q | (Base e q.1 q.2 → Smp p e δ q.1 q.2) ∧ SeedM.Good (ta j q.1)}

theorem smpSet_conull {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {δ : Decor} (ht : TrueData p P δ) (e : Exp) (j : Bool) :
    Conull p P e (smpSet p e δ j) := fun S => by
  have : IsProbabilityMeasure P := hP.1
  have h2 : ∀ᵐ ω ∂S.μ, SeedM.Good (ta j (S.X ω)) := ae_of_ae_map S.hX (by rw [S.law]; exact N78_Muf.good_ta hP j)
  filter_upwards [goodOn_of_pieces p P hp hP δ ht P rfl e S, h2, ht P rfl e S, N78_Bax.auxReads p P hp hP e S, N78_Bon.timesOnce p P hp hP e S] with ω a b c d f
  exact ⟨fun hB => ⟨hB, a hB, c hB, f hB, N78_Bds.side_reads hB (d hB) (N78_Btl.tailReads e _ _ hB)⟩, b⟩

variable {p : PairParameters} {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x x' : DirectedPair} {γ : Ray × Ray}

/-- The lens step on a witness. -/
theorem lens_wit (hsm : Smp p e δ x' γ) (hO : SeedM.Good (ta j x')) (hSc : Succeeds e δ u D x' γ) (hj : pr x' j = pr x j) (hs : SameLens e j (pr x j)) {D₀ : Chamber}
    (hD : D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j)) (hl : (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty) {T : Set ℂ} {tip : Sph} {F : SphereMap}
    (hF : ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ T (edgeOf (lensM e j x) (obs e δ x' γ)) tip F) :
    let I := (wOf e δ u D j x' γ).1
    let m := two e x' γ
    (∃ (N : ℤ) (E₀ : Finset ℝ), ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge →
      ∀ (i : Bool) (k : ℤ) (up : Bool), ReadAt e m I D₀ t i k up → Carried e m (lensM e j x) F i (k + N) up t) ∧
    Pinned e m I D₀ (!j) 0 ∧ Pinned e m I D₀ j 0 ∧ Pinned e m I D₀ j (far j) := by
  intro I m
  obtain ⟨c1, c2, ⟨B, c3⟩, c4⟩ := N78_Mza.wit_cross (j := j) hSc
  obtain ⟨hal, hinc⟩ := N78_Mza.lens_inc hO hj hs.1
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x' (!j))) (pr x' j, pr x' (!j)) := by
    rw [← hj]; exact hO
  have hf : Piece.Fit e m := Piece.fit_of_base e x' γ hsm.base
  have hdec : (obs e δ x' γ).receiverEnds = Datum.receiverEnds e m ∧ (obs e δ x' γ).offsets = Datum.offsets e m :=
    ⟨congrArg Prod.fst hsm.dec, congrArg (fun d => d.2.2) hsm.dec⟩
  have hTm : TrueM e m I := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show I.outer.receivers s = _
      rw [c2]; unfold OuterObservation.receivers; rw [hdec.1]
    · show I.outer.offsets s = _
      rw [c2, hdec.2]
  have hR : Rdg I D₀ (lensM e j x) F := by
    obtain ⟨z₀, -, hext⟩ := hF.ext
    refine ⟨hD.2.1, in_strip hD, hinc.1, N77_1Fin.Lin.lift_ok (N77_2Fin.core_of_ordered ho) hinc, hext.2, fun z hz => ?_, hF.same⟩
    obtain ⟨w, hw, e1⟩ := hext.1.2.2.1.mapsTo hz
    exact ⟨w, (connectedComponentIn_subset _ _ hw).1, e1⟩
  have hE : Edg I D₀ (wOf e δ u D j x' γ).2 (!j) := by
    refine ⟨c1, hD, N78_Mhg.far_pole c1 c3 hD, edge_inner c1 c3 hD hl, ?_⟩
    have key : ∀ t, D₀.chart (realPt t) ∈ I.oneEdge → pt ((I.modulus : ℂ) + (N79_1Rul.place D₀ t : ℂ) * Complex.I) ∈ closure D₀.U := fun t ht => by
      rw [← N79_1Rul.edge_place ht]; exact N79_1Rul.wall_mem hD.2.1 t
    cases h : !j
    · exact ⟨_, _, fun t ht => (N78_Mza.edge_icc c1 c3 hD (key t ht)).2 h⟩
    · exact ⟨_, _, fun t ht => (N78_Mza.edge_icc c1 c3 hD (key t ht)).1 h⟩
  have hT : ∀ z : Sph, z ∈ closure half → z ∉ half → ∀ i, {s ∈ Icc (0 : ℝ) 1 | (Datum.lineOf m i).run s = look (lensM e j x) z}.Finite := fun z h1 h2 i => by
    by_cases h0 : look (lensM e j x) z = pt 0
    · refine Set.finite_empty.subset fun s hs => hf.off_zero i s (hs.2.trans h0)
    · have h3 : look (lensM e j x) z ∈ (pr x' j).trace := N78_Mze.edge_held ho hinc h1 h2
      have := line_times hsm.base i (q := look (lensM e j x) z) (by cases j; exacts [Or.inl h3, Or.inr h3]) h0
      rwa [Piece.lineOf_line]
  refine ⟨?_, pins c1 (c2 ▸ hsm.good.2.1) c3 hD hl hf hTm (by have := c4; rwa [Bool.not_not] at this)⟩
  obtain ⟨N, E₀, h⟩ := runs hE hf (by rw [c2]; exact diskChart_obs e δ x' γ) hR hsm.once hsm.reads (hT _ N78_Myw.zero_half StrongMarkov.pt_zero_not_mem_half)
    (hT _ N78_Myw.pole_half N78_Myw.pole_not_half)
  exact ⟨N, E₀, fun t _ => h t⟩

/-- **The lens step.** -/
theorem lensPart (K : Cond) : LensPart K := by
  intro p P hp hP u _ δ _ _ ht e D j
  refine ⟨smpSet p e δ j, smpSet_conull hp hP ht e j, .of_forall fun x hs Cn _ S _ => .of_forall fun h _ x' γ W => ?_⟩
  intro _ _ _ _ D₀ hD hl v _ F hF
  exact lens_wit (W.1.1 W.2.1.1) W.1.2 W.2.1 W.2.2.1 hs hD hl hF

end IGBlueprint.Lib.N78_Mzc
