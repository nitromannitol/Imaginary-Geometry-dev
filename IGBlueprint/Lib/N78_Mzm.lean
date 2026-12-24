import IGBlueprint.Lib.N78_MzmHgt
import IGBlueprint.Lib.N78_MzcTxt
import IGBlueprint.Lib.N78_MzaEdg

/-!
# Node 78.1, `cx_mass`: `N78_Mzc.ReadPart`

`seen`: almost surely the marks are the true ones, and both sides of every angle are read. `places_finite`: finitely many heights of one turn are finitely many points of the edge
of the chamber. `readPart`: off finitely many points the terminal word has the height of the run at the angle of the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzm
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzc
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- What the observation of the pair and the two rays must have. -/
structure Seen (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : Prop where
  marks : obs e δ x γ = trueObs p e (N78_Mzc.two e x γ)
  fit : Piece.Fit e (N78_Mzc.two e x γ)
  stepped : Stepped p e (N78_Mzc.two e x γ)
  bad : {a ∈ Icc (0 : ℝ) fullTurn | ¬ Fair p e (N78_Mzc.two e x γ) a}.Finite

theorem seen {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) {δ : Decor} (ht : TrueData p P δ) (e : Exp) :
    Conull p P e {q | Base e q.1 q.2 → Seen p e δ q.1 q.2} := fun S => by
  filter_upwards [N78_Bax.auxReads p P hp hP e S, N78_Bon.timesOnce p P hp hP e S, ht P rfl e S, boundary_steps p P hp hP P rfl e S] with ω h1 h3 h5 h6 hB
  have hF := N78_Dec.fine_of_base (q := (S.X ω, S.Γ ω)) hB
  refine ⟨?_, Piece.fit_of_base e _ _ hB, h6 hB, ?_⟩
  · unfold obs trueObs
    simp only [h5 hB]
    rfl
  · exact angles_finite (N78_Bds.off_of hF) (N78_Bds.logs_of hF (N78_Rcv.midSeen e _ _ hB)) (h3 hB) (N78_Bds.side_reads hB (h1 hB) (N78_Btl.tailReads e _ _ hB))

/-- Finitely many heights of one turn, moved by whole turns into an interval. -/
theorem turns_finite {Z : Set ℝ} (hZ : Z.Finite) (a b : ℝ) : {y ∈ Icc a b | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ Z}.Finite := by
  have hT := N79_1Pos.turn_pos
  refine ((Set.finite_Icc ⌊a / fullTurn⌋ ⌊b / fullTurn⌋).image2 (fun (n : ℤ) (z : ℝ) => z + fullTurn * n) hZ).subset ?_
  rintro y ⟨hy, hz⟩
  exact ⟨⌊y / fullTurn⌋, ⟨Int.floor_le_floor (div_le_div_of_nonneg_right hy.1 hT.le), Int.floor_le_floor (div_le_div_of_nonneg_right hy.2 hT.le)⟩,
    _, hz, by simp⟩

theorem realPt_mem (t : ℝ) : realPt t ∈ closure half := by
  have h : (t : ℂ) ∈ closure H := by
    show (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h, rfl⟩

/-- **Finitely many points of the edge.** -/
theorem places_finite {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A)))
    (hD : D ∈ I.disks A second) {Z : Set ℝ} (hZ : Z.Finite) :
    {t : ℝ | ∃ y : ℝ, D.chart (realPt t) = pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∧ y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ Z}.Finite := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ y : ℝ, pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U → y ∈ Icc a b := by
    cases second
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).2 rfl⟩
    · exact ⟨_, _, fun y h => (N78_Mza.edge_icc hI o hD h).1 rfl⟩
  have hm : D.marked := hD.2.1
  have h1 := (turns_finite hZ a b).image fun y : ℝ => pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I)
  refine (h1.preimage (f := fun t : ℝ => D.chart (realPt t)) fun s _ t _ hst => ?_).subset ?_
  · have h2 : realPt s = realPt t := N79_1Rul.chart_inj hm (realPt_mem s) (realPt_mem t) hst
    exact Complex.ofReal_injective (OnePoint.coe_injective h2)
  · rintro t ⟨y, hy, hz⟩
    exact ⟨y, ⟨hab y (hy ▸ N79_1Rul.chart_image hm ⟨_, realPt_mem t, rfl⟩), hz⟩, hy.symm⟩

/-- **One chamber.** -/
theorem read_chamber {p : PairParameters} {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} (hI : I.marked)
    (hout : I.outer = trueObs p e m) (hf : Piece.Fit e m) (hs : Stepped p e m) (hbad : {a ∈ Icc (0 : ℝ) fullTurn | ¬ Fair p e m a}.Finite)
    (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) {v : Word} (hv : I.terminalWord p second A D v) :
    ∃ E₀ : Finset ℝ, ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D.chart (realPt t) ∈ I.oneEdge → ∃ (i : Bool) (k : ℤ) (up : Bool), ReadAt e m I D t i k up ∧
      v.heights p.q t = runVal p i k up + Datum.colour p second - chi p.q * (if 0 < t then π / 2 else -(3 * π / 2)) := by
  have hZ : ((I.rightBank.changes : Set ℝ) ∪ I.edgeAngle ⁻¹' {a ∈ Icc (0 : ℝ) fullTurn | ¬ Fair p e m a}).Finite :=
    I.rightBank.changes.finite_toSet.union (hbad.preimage (AnnularCut.edgeAngle_mono I hI).injective.injOn)
  have hE := places_finite hI o hD hZ
  refine ⟨v.breaks ∪ hE.toFinset, fun t _ hn he => ?_⟩
  obtain ⟨n1, n2⟩ := not_or.1 (mt Finset.mem_union.2 hn)
  obtain ⟨z, hz, hzt⟩ := he
  have hy : D.chart (realPt t) = pt ((I.modulus : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [← hzt, ← (show z.re = I.modulus from hz), Complex.re_add_im]
  have n3 := fun h => n2 (hE.mem_toFinset.2 ⟨z.im, hy, h⟩)
  obtain ⟨n4, n5⟩ := not_or.1 n3
  have hh := height_right hI hout hf hs n4 fun hin => by
    by_contra h
    exact n5 ⟨hin, h⟩
  have hval := hv.2.2 t n1 z.im hy n4
  obtain ⟨i, k, ε, hε, τ, h1, h2⟩ := hh
  rw [hval]
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨i, k, true, ⟨z.im, hy, ε, hε, τ, h1, h2⟩, by rw [h3]; rfl⟩
  · exact ⟨i, k, false, ⟨z.im, hy, ε, hε, τ, h1, h2⟩, by rw [h3]; rfl⟩

/-- The cut of the trial with the held crossing (as `N78_Mza.wit_cross`, whose module is too large to be imported together with the text). -/
theorem cut_cross {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (hS : Succeeds e δ u D x γ) :
    (wOf e δ u D j x γ).1.marked ∧ (wOf e δ u D j x γ).1.outer = obs e δ x γ ∧
      ∃ B, (wOf e δ u D j x γ).1.ordered (if !j then ((wOf e δ u D j x γ).2, B) else (B, (wOf e δ u D j x γ).2)) := by
  obtain ⟨-, -, ⟨-, -, hI, -, -⟩, -⟩ := id hS
  have h1 : cutProp (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) :=
    Classical.epsilon_spec hI
  set I := cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))
  have h2 : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec h1.2.2.2.2.2.2
  have h3 : wOf e δ u D j x γ = (I, pr (Classical.epsilon (crossProp I x)) j) := by
    show cxW j (trialMap e δ u D x γ 0) = _
    unfold trialMap
    rw [dite_eq_left hS]
    rfl
  rw [h3]
  refine ⟨h1.2.2.2.1, h1.1, ?_⟩
  cases j
  · exact ⟨_, h2.1.1⟩
  · exact ⟨_, h2.1.1⟩

/-- **`ReadPart`**, for every condition on the field. -/
theorem readPart (K : N78_Myz.Cond) : ReadPart K := by
  intro p P hp hP u _ δ _ _ ht e D j
  refine ⟨_, seen hp hP ht e, .of_forall fun x _ Cn _ S _ => .of_forall fun h _ x' γ hW => ?_⟩
  intro _ _ _ _ D₀ hD₀ _ v hv F _
  have hs := hW.1 hW.2.1.1
  obtain ⟨c1, c2, B, c3⟩ := cut_cross (j := j) hW.2.1
  exact read_chamber c1 (c2.trans hs.marks) hs.fit hs.stepped hs.bad c3 hD₀ hv

end IGBlueprint.Lib.N78_Mzm
