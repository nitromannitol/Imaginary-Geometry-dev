import IGBlueprint.Lib.N78_MylGod
import IGBlueprint.Lib.N78_MzrArv
import IGBlueprint.Lib.N78_MzrRcv
import IGBlueprint.Lib.N78_MzrPln
import IGBlueprint.Lib.N78_MxyTxt

/-!
# Node 78.1, `TrialBackStep`: the receiver angles are seen on the receiver arc

`rec_sub`: the edge of the disk chart at an angle between the receiver ends is on the receiver arc of the line. **`arr_point`**: a line which arrives (`Arrives`) ends, read in the plane, on
the receiver arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look Arrives edgeOf)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

/-- An angle between the receiver ends is in the receiver set. -/
theorem rec_sub {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (j : Bool) {θ : ℝ}
    (hθ : θ ∈ Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) j).1 (Datum.receiverEnds e (line e x γ false, line e x γ true) j).2) :
    θ ∈ Datum.receiverSet e (line e x γ false, line e x γ true) j := by
  set m := (line e x γ false, line e x γ true) with hm
  obtain ⟨A, B, hAB, -, hμ, -⟩ := receiverEnds_of_arc e x γ hB j
  set μ := Datum.midAngle e m j with hμdef
  set S := Datum.receiverSet e m j with hS
  have eA : A = sInf {y | y ≤ μ ∧ Icc y μ ⊆ S} := (congrArg Prod.fst hAB).symm
  have eB : B = sSup {y | μ ≤ y ∧ Icc μ y ⊆ S} := (congrArg Prod.snd hAB).symm
  have hmS : μ ∈ S := by
    by_contra hn
    have e1 : {y | y ≤ μ ∧ Icc y μ ⊆ S} = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => hn (hy.2 ⟨hy.1, le_rfl⟩)
    have e2 : {y | μ ≤ y ∧ Icc μ y ⊆ S} = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => hn (hy.2 ⟨le_rfl, hy.1⟩)
    rw [e1, Real.sInf_empty] at eA
    rw [e2, Real.sSup_empty] at eB
    rw [eA, eB] at hμ
    exact lt_asymm hμ.1 hμ.2
  have hone : Icc μ μ ⊆ S := by rw [Icc_self]; exact singleton_subset_iff.2 hmS
  rw [show Datum.receiverEnds e m j = (A, B) from hAB] at hθ
  rcases le_total θ μ with h | h
  · obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt (s := {y | y ≤ μ ∧ Icc y μ ⊆ S}) ⟨μ, le_rfl, hone⟩ (eA ▸ hθ.1)
    exact hy.2 ⟨hlt.le, h⟩
  · obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup (s := {y | μ ≤ y ∧ Icc μ y ⊆ S}) ⟨μ, le_rfl, hone⟩ (eB ▸ hθ.2)
    exact hy.2 ⟨h, hlt.le⟩

/-- **The arrival.** The first point of the boundary line on the edge of the first trial is on the receiver arc. -/
theorem arr_point {p : PairParameters} {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hδ : δ e (line e x γ false, line e x γ true) = Datum.trueDec p e (line e x γ false, line e x γ true)) {l : Lens} (hlk : ContinuousOn (look l) (closure half))
    {s : Bool} {X : Curve} (hX : N5_3Fin.Good X) (hX1 : X.run 1 = pole) {S : N78_Mxf.Stop} (hS : S.good) (ha : S.alive (edgeOf l (obs e δ x γ)) X)
    (h : Arrives (obs e δ x γ) l s ((S.rest X).through (edgeOf l (obs e δ x γ)))) :
    ∃ q ∈ I, (∀ v ∈ Ico 0 q, look l (X.run v) ∉ (line e x γ false).trace ∪ (line e x γ true).trace) ∧ look l (X.run q) ∈ (line e x γ s).run '' e.arc s := by
  obtain ⟨a, haI, h1, h2⟩ := N78_Mza.rest_part hS hX.2.1 ha
  rw [h1] at h
  obtain ⟨t, ht, -, h4, θ, hθ, h5, -⟩ := N78_Mzr.arr_read hlk hX.2.2.2 hX1 haI h2 h
  refine ⟨t, ⟨ht.1.le, ht.2⟩, fun v hv hn => h4 v hv ⟨hX.2.2.2 ⟨v, ⟨hv.1, hv.2.le.trans ht.2⟩, rfl⟩, .inr hn⟩, ?_⟩
  rw [h5]
  rw [N78_Mzr.receivers_eq hδ s] at hθ
  have h6 := (rec_sub hB s hθ).1
  cases s <;> exact h6

end IGBlueprint.Lib.N78_Mzy
