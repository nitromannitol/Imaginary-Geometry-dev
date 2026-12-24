import IGBlueprint.Lib.N78_MwdSam
import IGBlueprint.Lib.N78_TrlFinCut

/-!
# Node 78.1: `TwinStep` from the three plane steps

`twinStep_of`: `PastStep`, `LensStep` and `CrossStep` give `N78_Muf.TwinStep` in its exact words. `TrueData` and the laws are used for `nice_ae` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (Hit kept lensGate wOf deep_cut hit_move TwinStep)
open IGBlueprint.Lib.N78_Mwd.Twin (off)

attribute [-instance] IGBlueprint.curveTopology

theorem kept_tail {j : Bool} {s : ℝ} {m : ℕ} {x y : DirectedPair} (hx1 : x.1 ∈ properCurves) (hx2 : x.2 ∈ properCurves) (hy1 : y.1 ∈ properCurves)
    (hy2 : y.2 ∈ properCurves) (h : kept j s m x = kept j s m y) :
    pr y j = pr x j ∧ orderedPrefix y.1 s = orderedPrefix x.1 s ∧ (pr y (!j)).part (gateTime j m y) 1 = (pr x (!j)).part (gateTime j m x) 1 := by
  have key : ∀ z : DirectedPair, z.1 ∈ properCurves → z.2 ∈ properCurves →
      (pr z (!j)).after ((pr z (!j)).through {lensGate (pr z j) m}) = (pr z (!j)).part (gateTime j m z) 1 := fun z h1 h2 => by
    have hz := pr_proper h1 h2 (!j)
    exact N1_1.after_part _ ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
      (N1_1.Lc_pos_of_ne (by rw [hz.1, hz.2.1]; exact OnePoint.coe_ne_infty _))
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun w => w.2.1) h
  have h3 := congrArg (fun w => w.2.2) h
  exact ⟨h1.symm, h2.symm, (key y hy1 hy2).symm.trans (Eq.trans h3.symm (key x hx1 hx2))⟩

/-- The data and the held crossing of a success. -/
theorem wOf_suc {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) :
    ∀ o, o = obs e δ x γ → ∀ k, k = cutLevel u D o →
      wOf e δ u D j x γ = (cut o x (u - (k : ℝ)), pr (Classical.epsilon (crossProp (cut o x (u - (k : ℝ))) x)) j) := by
  rintro o rfl k rfl
  unfold wOf trialMap
  rw [dite_eq_left h]
  rfl

/-- The deep cut of the second pair is that of the first one, with the same held crossing. -/
theorem deep_move {o : OuterObservation} {u D : ℝ} {j : Bool} {k : ℕ} {x y : DirectedPair} (hy : Nice u y) (hd : DeepCut u D o x k)
    (hstub : orderedPrefix y.1 (u - (k : ℝ)) = orderedPrefix x.1 (u - (k : ℝ)))
    (hc : ∀ (I : AnnularCut) (B : DirectedPair), cutProp o x (u - (k : ℝ)) I → crossProp I x B → ∃ B' : DirectedPair, crossProp I y B' ∧ pr B' j = pr B j)
    (he : o.good → y.1.run (y.1.firstTime (frontier o.region)) ∈ o.paths.1.trace ∧ y.1.run (y.1.firstTime (frontier o.region)) ≠ pole) :
    DeepCut u D o y k ∧ cut o y (u - (k : ℝ)) = cut o x (u - (k : ℝ)) ∧
      pr (Classical.epsilon (crossProp (cut o x (u - (k : ℝ))) y)) j = pr (Classical.epsilon (crossProp (cut o x (u - (k : ℝ))) x)) j := by
  have hI := deep_cut hd
  set J := cut o x (u - (k : ℝ)) with hJ
  have hBx : crossProp J x (Classical.epsilon (crossProp J x)) := Classical.epsilon_spec hI.2.2.2.2.2.2
  obtain ⟨B', hB', e1⟩ := hc J _ hI hBx
  obtain ⟨g0, g1, g2, g3, g4, g5, -⟩ := hI
  have hyJ : cutProp o y (u - (k : ℝ)) J := ⟨g0, g1.trans hstub.symm, g2, g3, g4, g5, B', hB'⟩
  obtain ⟨x1, x2⟩ := he (g0 ▸ g3.1)
  have hgood : CutGood o y (u - (k : ℝ)) := ⟨hy.tip k, hy.off k, ⟨J, hyJ⟩, x1, x2⟩
  have hcut : cutProp o y (u - (k : ℝ)) (cut o y (u - (k : ℝ))) := Classical.epsilon_spec (p := cutProp o y (u - (k : ℝ))) ⟨J, hyJ⟩
  obtain ⟨B'', hB''⟩ := hcut.2.2.2.2.2.2
  have eJ : cut o y (u - (k : ℝ)) = J := (N78_TrlFin.cutUnique o y _ hy.first hy.second hgood _ _ _ _ hcut hyJ hB'' hB').1
  have hBy : crossProp J y (Classical.epsilon (crossProp J y)) := Classical.epsilon_spec (p := crossProp J y) ⟨B', hB'⟩
  have eB := (N78_TrlFin.cutUnique o y _ hy.first hy.second hgood _ _ _ _ hyJ hyJ hBy hB').2
  refine ⟨⟨by rw [hstub]; exact hd.1, hgood, by rw [eJ]; exact hd.2.2⟩, eJ, ?_⟩
  rw [eB]; exact e1

/-- **`TwinStep` from the three plane steps.** -/
theorem twinStep_of (hP : PastStep) (hL : LensStep) (hC : CrossStep) : TwinStep := by
  intro p P hp hPo u hu δ _ e D j k m
  refine ⟨{x | Nice u x}, nice_ae hp hPo hu, fun x hx y hy hk γ hH => ?_⟩
  have hPa := hP e δ u D j k m x y γ hx hy hk hH
  have hLe := hL e δ u D j k m x y γ hx hy hk hH hPa
  obtain ⟨hs, hlev, -⟩ := id hH
  obtain ⟨k1, k2, k3⟩ := kept_tail hx.first hx.second hy.first hy.second hk
  have T : Twin e δ j x y γ (gateTime j m x) (gateTime j m y) :=
    ⟨hs.1, hy.first, hy.second, hy.lifts, k1, ⟨N2_9.firstTime_nonneg _ _, hPa.1⟩, ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩, k3, hPa.2, hLe⟩
  have hby := T.base_y
  have ho := T.obs
  have hc := hC e δ u j k x y γ _ _ hx hy hs.1 hby ho k1 k2 T.before ⟨T.after.1, T.fst.2.1⟩ T.tail
  have hd : DeepCut u D (obs e δ x γ) x k := by have h := hs.2; rw [hlev] at h; exact h
  have hex : (obs e δ x γ).good → _ := fun hg => by
    have h := exit_point (δ := δ) hby (by rw [ho]; exact hg)
    rw [ho] at h; exact h
  obtain ⟨d1, d2, d3⟩ := deep_move (j := j) hy hd k2 hc hex
  have hsy : Succeeds e δ u D y γ := ⟨hby, by rw [ho, hlev]; exact d1⟩
  have hw : wOf e δ u D j y γ = wOf e δ u D j x γ := by
    rw [wOf_suc hsy _ ho.symm k hlev.symm, wOf_suc hs _ rfl k hlev.symm, d2, d3]
  exact ⟨hit_move hs hsy hw k1 hH, hw, fun i => auxLaw_eq (hLe i) p⟩

end IGBlueprint.Lib.N78_Mwd
