import IGBlueprint.Lib.N78_MzyOut
import IGBlueprint.Lib.N78_MzyRec
import IGBlueprint.Lib.N78_MzrJbk

/-!
# Node 78.1, `TrialBackStep`: `Base` for the second trial

`Gt`: what is used of a trial of the set `G`. **`second_base`**: two fields with the same lines, a witness of the first, a trial of the second: `Base` holds for it, with the same two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (Whole Moves)
open IGBlueprint.Lib.N78_Mze (junk)
open IGBlueprint.Lib.N78_Mzr (Fine Comes2)
open IGBlueprint.Lib.N78_Mxv (near near_not)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- What is used of one trial. -/
structure Gt (p : PairParameters) (δ : Decor) (e : Exp) (j : Bool) (y : DirectedPair) (γ : Ray × Ray) : Prop where
  first : y.1 ∈ properCurves
  second : y.2 ∈ properCurves
  lifts : orderedLifts (liftA y) (liftB y) y
  moves : Moves (pr y j) (pr y (!j))
  junk : ∀ i, junk.finish ∉ (pr y i).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole
  rays : ∀ i, (∃ l, lensProp e y i l) → rayOf γ i ∈ RayW.Good ∧ Ends (chartSeed e y i) (rayOf γ i)
  data : Base e y γ → δ e (line e y γ false, line e y γ true) = Datum.trueDec p e (line e y γ false, line e y γ true)

variable {p : PairParameters} {e : Exp} {δ : Decor} {j : Bool} {x x₁ y : DirectedPair} {γ₁ γ' : Ray × Ray} {h₁ h₂ : HField} {Cn : HField → Curve} {S : Stop}

/-- **The lenses of the seeds exist for the second trial.** -/
theorem lens_back (hs : SameLens e j (pr x j)) (hsd : e.side false ≠ e.side true) (hsn : ∀ i, e.seed i ≠ 0) (F₂ : Fine p e j x Cn h₂)
    (hzh : pt (zH e j x) ∉ (lineAt p j h₂).trace) (sd : Sides p e j x h₂) (gy : Gt p δ e j y γ') (fy : Fits p e j x h₂ y γ') :
    ∀ i, ∃ l, lensProp e y i l := by
  obtain ⟨f1, -, f3, -⟩ := fy
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr y (!j))) (pr y j, pr y (!j)) := by
    have := gy.moves.lifts; rwa [f1] at this ⊢
  have hc := N77_2Fin.core_of_ordered ho
  have gm := N78_Myu.gap_of hs.1
  have gh := N78_Myu.gap_of hs.2.1
  have hX := F₂.good
  obtain ⟨χ, hT⟩ := Msc.exists_tra (b := relativeLift (heldLift (pr x j)) (pr y (!j))) hc gm.1
  rw [f3] at hT
  obtain ⟨χ', hT'⟩ := Msc.exists_tra (b := relativeLift (heldLift (pr x j)) (pr y (!j))) hc gh.1
  rw [← N78_Mxv.trav_dom ho gm.1 gh.1 gm.2.1 gh.2.1 hs.2.2, f3] at hT'
  intro i
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · obtain ⟨m1, m2⟩ := N78_Mzr.point_lift hs.2.1
    refine lens_of_side (j := i) gy.lifts ho (s := liftSeed (heldLift (pr x i)) (e.seed i)) ?_ ?_
    · rw [N78_Mxv.exp_logSeed (hsn i)]; exact (N78_Myx.lens_spec hs.2.1).2
    · refine (Msc.side_chart hc gh.1 hT' m1 m2 (near e i i)).1.2 ⟨Msc.exists_at hX m1 hzh, ?_⟩
      refine sd.2.trans ?_
      rw [near_not hsd]
      show _ ↔ (!(e.side (!i) != i)) = true
      cases (e.side (!i) != i) <;> simp
  · obtain ⟨m1, m2⟩ := N78_Mzr.point_lift hs.1
    refine lens_of_side (j := j) gy.lifts ho (s := liftSeed (heldLift (pr x j)) (e.seed (!j))) ?_ ?_
    · rw [N78_Mxv.exp_logSeed (hsn _)]; exact (N78_Myx.lens_spec hs.1).2
    · exact (Msc.side_chart hc gm.1 hT m1 m2 (near e j (!j))).1.2 ⟨Msc.exists_at hX m1 F₂.fld.miss, sd.1⟩

/-- **`Base` for the second trial.** -/
theorem second_base (hW : Whole (pr x j)) (hM : Moves (pr x j) (pr x (!j))) (hs : SameLens e j (pr x j)) (F₁ : Fine p e j x Cn h₁) (F₂ : Fine p e j x Cn h₂)
    (eL : seedCurve p.q (movingWord p j) (zM e j x) 0 h₁ = seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (eC : Cn h₁ = Cn h₂)
    (eH : seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₁ = seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂)
    (hzh : pt (zH e j x) ∉ (lineAt p j h₂).trace) (b₁ : both p e j x h₁) (b₂ : both p e j x h₂) (sd : Sides p e j x h₂) (hB : Base e x₁ γ₁) (g₁ : Gt p δ e j x₁ γ₁)
    (f₁ : Fits p e j x h₁ x₁ γ₁) (hS : S.good) (hc : Comes2 p e j x S (obs e δ x₁ γ₁) h₂) (gy : Gt p δ e j y γ') (fy : Fits p e j x h₂ y γ') (gap : GapZero e y γ') :
    Base e y γ' ∧ ∀ i, line e y γ' i = line e x₁ γ₁ i := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := id f₁
  obtain ⟨c1, c2, c3, c4, c5⟩ := id fy
  have gm := N78_Myu.gap_of hs.1
  have gh := N78_Myu.gap_of hs.2.1
  have hlk : ContinuousOn (look (lensM e j x)) (closure half) := look_cont hM.lifts.1.1 gm.1
  have M₁ : Moves (pr x j) (pr x₁ (!j)) := a1 ▸ g₁.moves
  have M₂ : Moves (pr x j) (pr y (!j)) := c1 ▸ gy.moves
  have pr_mem : ∀ {y : DirectedPair} (i : Bool), y.1 ∈ properCurves → y.2 ∈ properCurves → pr y i ∈ properCurves := fun i h h' => by cases i; exacts [h, h']
  obtain ⟨T, K, hR⟩ := runs_of hW hM gm.1 gm.2.1 hlk
  obtain ⟨t₁, t₁', r₁, s₁, u₁, R₁⟩ := hR _ _ _ _ M₁ (pr_mem _ g₁.first g₁.second) a2 a3 F₁.good.1 F₁.fld.one F₁.good.2.2.2 F₁.fld.ln.shut b₁.1
    (F₁.cont (N78_Myu.Joined.merged F₁.good.1 b₁.1))
  obtain ⟨t₂, t₂', r₂, s₂, u₂, R₂⟩ := hR _ _ _ _ M₂ (pr_mem _ gy.first gy.second) c2 c3 F₂.good.1 F₂.fld.one F₂.good.2.2.2 F₂.fld.ln.shut b₂.1
    (F₂.cont (N78_Myu.Joined.merged F₂.good.1 b₂.1))
  obtain ⟨q, qI, q1, q2⟩ := arr_point hB (g₁.data hB) hlk F₂.good F₂.fld.one hS hc.1 hc.2
  rw [eL, eC] at R₁
  have ho : orderedLifts (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x₁ (!j))) (pr x₁ j, pr x₁ (!j)) := by rw [a1]; exact M₁.lifts
  have hlook : look (lensAtSeed (pr x j) (e.seed j)) = look (lensM e j x) :=
    N78_Myw.look_congr (N78_Mlp.chart_same ho gh.1 gm.1 gh.2.1 gm.2.1 hs.2.2.symm)
  have W : Two e j (lensM e j x) (lensAtSeed (pr x j) (e.seed j)) (heldLift (pr x j)) (relativeLift (heldLift (pr x j)) (pr x₁ (!j))) (zM e j x) (zH e j x) T K
      (seedCurve p.q (movingWord p j) (zM e j x) 0 h₂) (Cn h₂) (seedCurve p.q (movingWord p j) (zH e j x) (turn p j (e.side j)) h₂) (lineAt p j h₁) (lineAt p j h₂)
      x₁ y γ₁ γ' t₁ t₁' r₁ s₁ u₁ t₂ t₂' r₂ s₂ u₂ q :=
    { base := hB, lifts := ho, inc := gm.1, inch := gh.1, same := hlook, junk := g₁.junk j, lnm := F₂.fld.ln, lnh := F₂.held, run₁ := R₁
      aux₁m := by rw [← eL]; exact a4
      aux₁h := by rw [← eH]; exact a5
      held := c1.trans a1.symm, run₂ := R₂, aux₂m := c4, aux₂h := c5, qI := qI, off := q1, on := q2 }
  have hl := lens_back hs hB.2.2.2.1 (N78_Mxv.seed_ne hB) F₂ hzh sd gy fy
  exact ⟨(W.moved gy.first gy.second gy.lifts).base_of hl (fun i => gy.rays i (hl i)) gy.junk gap, W.lines⟩

end IGBlueprint.Lib.N78_Mzy
