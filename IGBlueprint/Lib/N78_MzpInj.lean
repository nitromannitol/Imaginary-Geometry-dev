import IGBlueprint.Lib.N78_MziWld
import IGBlueprint.Lib.N78_MzfTxt
import IGBlueprint.Lib.N77_0Inj

/-!
# Node 78.1, `cx_cond`: the record and the lines know the trial

`same_moving`: the held path and the traversals of all lenses of the gap determine the moving path. **`same_trial`**: two good trials with equal `N78_Mxv.val` are the same pair
with the same auxiliaries. `succ_same`, `cxT_same`: so they succeed together, and they give the same data and the same crossings.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mzf (cxT)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {j : Bool} {sm sh : ℂ} {δ : Decor} {u D : ℝ}

/-- The pair is ordered, seen from the held path, and every component of the gap has a lens. -/
def PGood (j : Bool) (x : DirectedPair) : Prop := SeedM.Good (sj j x) ∧
  ∀ U, IsComp ((heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1)) U →
    ∃ l : Lens, (l.incident (heldLift (pr x j)) ((heldLift (pr x j)).translate 1) ∧ l.scaled) ∧ points l.dom = U

theorem ae_pgood {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) : ∀ᵐ x ∂P, PGood j x := by
  obtain ⟨κ, -, h1, -, -⟩ := moving_kernel hP j
  have h2 : ∀ᵐ q ∂P.map fun x => pr x j, ∀ U, IsComp ((heldLift q).gapRegion ((heldLift q).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift q) ((heldLift q).translate 1) ∧ l.scaled) ∧ points l.dom = U := h1.mono fun q hq => hq.1
  exact (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j)).and (ae_of_ae_map (N78_Mof.measurable_pr j).aemeasurable h2)

/-- **The held path and the traversals of the lenses determine the moving path.** -/
theorem same_moving {x x' : DirectedPair} (h : PGood j x) (h' : PGood j x') (hS : Same (pr x j) sm sh) (e1 : pr x' j = pr x j)
    (e2 : out sm (sj j x') = out sm (sj j x)) (e3 : trv sm (sj j x') = trv sm (sj j x)) : x' = x := by
  obtain ⟨hG, hU⟩ := h
  have hG' := h'.1
  unfold sj at e2 e3 hG' hG
  rw [e1] at e2 e3 hG'
  set q := pr x j with hq
  have o : orderedLifts (heldLift q) (relativeLift (heldLift q) (pr x (!j))) (q, pr x (!j)) := hG
  have o' : orderedLifts (heldLift q) (relativeLift (heldLift q) (pr x' (!j))) (q, pr x' (!j)) := hG'
  have c := N77_2Fin.core_of_ordered o
  have c' := N77_2Fin.core_of_ordered o'
  have hl : ((heldLift q).translate 1).line := by
    have pc := N77_0.proper_deck (N77_0.proper_of_line o.1.1) 1
    exact ⟨o.1.1.1, pc.cont, pc.inj, pc.lo, pc.hi⟩
  have g : gapLensProp (heldLift q) sm (gapLens (heldLift q) sm) := Classical.epsilon_spec (hS.imp fun l h => h.1)
  have hline : (relativeLift (heldLift q) (pr x' (!j))).packedLine = (relativeLift (heldLift q) (pr x (!j))).packedLine := by
    refine N77_0.line_eq_of_pieces o.1.1 hl (N77_0.betw_of_ordered o') (N77_0.betw_of_ordered o) fun U hUc => ?_
    obtain ⟨l, ⟨l1, l2⟩, l3⟩ := hU U hUc
    refine ⟨l, l1.1, l3, N77_2Fin.cross_of_core c' l1, N77_2Fin.cross_of_core c l1, ?_⟩
    by_cases hd : l.dom = (gapLens (heldLift q) sm).dom
    · rw [trav_dom o l1 g.1 l2 g.2.1 hd, trav_dom o l1 g.1 l2 g.2.1 hd]; exact e3
    · exact out_read o' e2 l1 l2 hd
  have e4 : pr x' (!j) = pr x (!j) := o'.2.1.2.symm.trans ((congrArg (fun q => q.map expPacked) hline).trans o.2.1.2)
  cases j
  · exact Prod.ext e1 e4
  · exact Prod.ext e4 e1

/-- The good trials for one pair of logarithms. -/
def TGood (e : Exp) (j : Bool) (sm sh : ℂ) (z : DirectedPair × (Ray × Ray)) : Prop :=
  PGood j z.1 ∧ z.1 ∈ Dom e j sm sh ∧ (∀ i, Landed e z.1 z.2 i) ∧ GapZero e z.1 z.2

/-- **Equal values are the same pair with the same auxiliaries.** -/
theorem same_trial {x x' : DirectedPair} {γ γ' : Ray × Ray} (h : TGood e j sm sh (x, γ)) (h' : TGood e j sm sh (x', γ'))
    (hv : val e j sm sh x' γ' = val e j sm sh x γ) : x' = x ∧ aux e x γ' = aux e x γ := by
  obtain ⟨v1, v2⟩ := Prod.ext_iff.1 hv
  obtain ⟨q1, q2⟩ := Prod.ext_iff.1 v1
  obtain ⟨t1, v3⟩ := Prod.ext_iff.1 v2
  obtain ⟨t2, v4⟩ := Prod.ext_iff.1 v3
  obtain ⟨t3, -⟩ := Prod.ext_iff.1 v4
  have hx : x' = x := same_moving h.1 h'.1 h.2.1.1 q1 q2 t1
  subst hx
  have t2 : aux e x' γ' (!j) = aux e x' γ (!j) := t2
  have t3 : aux e x' γ' j = aux e x' γ j := t3
  refine ⟨rfl, funext fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]; exact t3
  · rw [show i = !j by cases i <;> cases j <;> simp_all]; exact t2

theorem line_same {x : DirectedPair} {γ γ' : Ray × Ray} (h : aux e x γ' = aux e x γ) (i : Bool) : E3.line e x γ' i = E3.line e x γ i := by
  unfold E3.line E3.arrive; rw [h]

theorem obs_same {x : DirectedPair} {γ γ' : Ray × Ray} (h : aux e x γ' = aux e x γ) : obs e δ x γ' = obs e δ x γ := by
  unfold obs; rw [line_same h, line_same h]

theorem succ_same {x : DirectedPair} {γ γ' : Ray × Ray} (h : aux e x γ' = aux e x γ) (h1 : ∀ i, Landed e x γ' i) (h2 : GapZero e x γ')
    (hs : Succeeds e δ u D x γ) : Succeeds e δ u D x γ' := by
  obtain ⟨a1, a2⟩ := hs
  obtain ⟨b1, b2, -, b4, -⟩ := (base_iff e x γ).1 a1
  refine ⟨(base_iff e x γ').2 ⟨b1, b2, h1, by rw [h]; exact b4, h2⟩, ?_⟩
  rw [obs_same h]; exact a2

theorem cxT_congr (p : PairParameters) {y y' : OuterTrial} (h1 : y.data = y'.data) (h2 : y.crossing = y'.crossing) : cxT p j y = cxT p j y' := by
  unfold cxT cxRest cxPref cxC cxW
  rw [h1, h2]

theorem cxT_same (p : PairParameters) {x : DirectedPair} {γ γ' : Ray × Ray} (h : aux e x γ' = aux e x γ) (hs : Succeeds e δ u D x γ) (hs' : Succeeds e δ u D x γ') :
    cxT p j (trialMap e δ u D x γ' 0) = cxT p j (trialMap e δ u D x γ 0) := by
  have e1 : ∀ {γ : Ray × Ray}, Succeeds e δ u D x γ → trialMap e δ u D x γ 0 = goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ 0 := fun hs => by
    unfold trialMap; exact dite_eq_left hs
  rw [e1 hs, e1 hs', obs_same h]
  exact cxT_congr p rfl rfl

end IGBlueprint.Lib.N78_Mzp
