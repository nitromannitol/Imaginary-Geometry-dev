import IGBlueprint.Lib.N27_1Q14Two
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N24_3FinStop

/-!
# Node 27.1, piece Q14: the history at a constant time and the record at one stage

As long as the ray has not left the stage `n` at the time `q`, the history at `q` and the record at the stage
are read from each other (`read_rec`, `read_hist`): the earlier stages are cut out by their exit times
(`stage_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q14

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N22_1Fin (Good Adm Leaves SamePast onGood onGood_eq measurable_onGood good_absolute
  absolute_absolute absolute_absolute_min)
open IGBlueprint.Lib.N24_3Fin (leftSet leftSet_meas left_known)
open IGBlueprint.Lib.N25_1Fin (Rg)

open Classical in
/-- The ray stopped at the exit from a window, if it leaves the window. -/
def cutAt (V : Window) (e : PlaneRay) : PlaneRay := if e ∈ leftSet V then onGood (fun e => e.exitRay V) e else e

open Classical in
theorem meas_cutAt (V : Window) : Measurable (cutAt V) :=
  Measurable.ite (leftSet_meas V) (measurable_onGood (N22_1Fin.measurable_exitRay V)) measurable_id

section

variable {p : Seed} {V : Window} {g : Ray}

theorem frozen_abs (h : Rg p V g) (i : ℕ) {q : ℝ} (hq : Ray.endTime V g i ≤ q) : (g i).absolute q = g i := by
  have h1 : (g i).absolute (Ray.endTime V g i) = g i := (h.adm i).fixed
  conv_lhs => rw [← h1]
  rw [absolute_absolute_min, min_eq_right hq, h1]

/-- An earlier stage is read from a later one. -/
theorem stage_cut (h : Rg p V g) {i n : ℕ} (hin : i ≤ n) (q : ℝ) :
    (g i).absolute q = cutAt (exhauster V i) ((g n).absolute q) := by
  have hsub := N22_1Fin.exhausts_mono h.ex hin
  have h0 := (h.ex.1 i).1.1
  have hL : Leaves (exhauster V i) (g n) := (h.adm n).leaves_sub h0 hsub
  have e1 := N22_1Fin.consistent_read h.ex h.cons h.adm hin
  have e2 : (g n).exitTime (exhauster V i) = Ray.endTime V g i := by
    rw [← (h.adm n).exitTime_restrict h0 hsub, e1]; rfl
  have hG := good_absolute (h.adm n).good q
  by_cases hq : Ray.endTime V g i ≤ q
  · have hm : (g n).absolute q ∈ leftSet (exhauster V i) := ⟨hG, (left_known hL q).1 (e2.le.trans hq)⟩
    unfold cutAt
    rw [ite_eq_left hm, onGood_eq hG, frozen_abs h i hq]
    show _ = ((g n).absolute q).absolute _
    rw [N22_1Fin.exitTime_congr (SamePast.absolute (g n) q) hL (e2.le.trans hq),
      absolute_absolute _ (e2.le.trans hq)]
    exact e1.symm
  · have hm : (g n).absolute q ∉ leftSet (exhauster V i) := fun hh =>
      hq (e2.symm.le.trans ((left_known hL q).2 hh.2))
    unfold cutAt
    rw [ite_eq_right hm]
    exact h.level_absolute hin (not_le.1 hq).le

theorem hist_proper (hV : V ≠ ⊤) (q : ℝ) (i : ℕ) : Ray.history V g q i = (g i).absolute q := by
  unfold Ray.history
  simp only [ite_eq_right hV]
  unfold PlaneRay.addIndex
  simp

theorem left_iff (h : Rg p V g) (n : ℕ) (q : ℝ) :
    (g n).absolute q ∈ leftSet (exhauster V n) ↔ Ray.endTime V g n ≤ q :=
  ⟨fun hh => (left_known (h.adm n).leaves q).2 hh.2,
    fun hh => ⟨good_absolute (h.adm n).good q, (left_known (h.adm n).leaves q).1 hh⟩⟩

end

variable {U : Window} {z : ℂ} {p : Seed} {g : Ray}

open Classical in
/-- The record at a stage read from the history. -/
def recOf (U : Window) (z : ℂ) (n : ℕ) (q : ℝ) (y : Ray) : Rcd :=
  (if y n ∈ leftSet (exhauster (around U z) n) then onGood (fun e => e.exitTime (exhauster (around U z) n)) (y n)
    else q, y n)

/-- The history read from the record at a stage. -/
def histOf (U : Window) (z : ℂ) (n : ℕ) (r : Rcd) : Ray := fun i =>
  if i ≤ n then cutAt (exhauster (around U z) i) r.2 else r.2

/-- The records of rays which have not left the stage. -/
def Stay (U : Window) (z : ℂ) (n : ℕ) : Set Rcd := {r | r.2 ∉ leftSet (exhauster (around U z) n)}

theorem meas_recOf (n : ℕ) (q : ℝ) : Measurable (recOf U z n q) := by
  have hn : Measurable fun y : Ray => y n := measurable_pi_apply n
  refine Measurable.prodMk (Measurable.ite (hn (leftSet_meas _)) ?_ measurable_const) hn
  exact (measurable_onGood (N22_1Fin.measurable_exitTime _)).comp hn

theorem meas_histOf (n : ℕ) : Measurable (histOf U z n) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold histOf
  by_cases hi : i ≤ n
  · simp only [hi, ite_true]; exact (meas_cutAt _).comp measurable_snd
  · simp only [hi, ite_false]; exact measurable_snd

theorem meas_stay (n : ℕ) : MeasurableSet (Stay U z n) := (measurable_snd (leftSet_meas _)).compl

theorem rec_snd (h : Rg p (around U z) g) (n : ℕ) (q : ℝ) :
    (rcdAt (cap U z n q) (g n)).2 = (g n).absolute q := by
  show (g n).absolute (cap U z n q (g n)) = _
  rw [N24_3Fin.abs_frozen (h.adm n) q]; rfl

theorem read_rec (hV : around U z ≠ ⊤) (h : Rg p (around U z) g) (n : ℕ) (q : ℝ) :
    rcdAt (cap U z n q) (g n) = recOf U z n q (Ray.history (around U z) g q) := by
  refine Prod.ext ?_ ?_
  · unfold recOf
    dsimp only
    rw [hist_proper hV]
    show min q (Ray.endTime (around U z) g n) = _
    by_cases hq : Ray.endTime (around U z) g n ≤ q
    · rw [ite_eq_left ((left_iff h n q).2 hq), min_eq_right hq, onGood_eq (good_absolute (h.adm n).good q)]
      exact (N22_1Fin.exitTime_congr (SamePast.absolute (g n) q) (h.adm n).leaves hq).symm
    · rw [ite_eq_right fun hh => hq ((left_iff h n q).1 hh), min_eq_left (not_le.1 hq).le]
  · rw [rec_snd h]
    exact (hist_proper hV q n).symm

theorem mem_stay (h : Rg p (around U z) g) (n : ℕ) (q : ℝ) :
    rcdAt (cap U z n q) (g n) ∈ Stay U z n ↔ q < Ray.endTime (around U z) g n := by
  show (rcdAt (cap U z n q) (g n)).2 ∉ _ ↔ _
  rw [rec_snd h, left_iff h, not_le]

theorem read_hist (hV : around U z ≠ ⊤) (h : Rg p (around U z) g) {n : ℕ} {q : ℝ}
    (hS : rcdAt (cap U z n q) (g n) ∈ Stay U z n) :
    Ray.history (around U z) g q = histOf U z n (rcdAt (cap U z n q) (g n)) := by
  funext i
  unfold histOf
  rw [hist_proper hV, rec_snd h]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi]; exact stage_cut h hi q
  · rw [ite_eq_right hi]
    exact (h.level_absolute (not_le.1 hi).le ((mem_stay h n q).1 hS).le).symm

end IGBlueprint.Lib.N27_1Q14
