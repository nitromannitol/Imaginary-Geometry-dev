import IGBlueprint.Lib.N30_2FinB1One

/-!
# Node 30.2, step B1: the record of one request

In a proper window the record with all integers of the request `oneCut i o W k` is one entry `ent`. It is
read from the record of the ray in the stage `k` at the time `stp o W` (`fill_eq`), and the latter is read
from it (`rd_ent`): the two generate the same σ-algebra (`sigma_eq`). The schedule is adapted (`adapted`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinB1

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N30_2Rec (Entry entry measurable_entry)

variable {n : ℕ} {p : Seed} {U V W : Window} {z : Fin n → ℂ} {k : ℕ} {o : Option ℝ} {i : Fin n}

/-! ## The levels of one ray -/

theorem lev {g : Ray} (h : Rg p V g) {l : ℕ} (hl : l ≤ k) :
    g l = (g k).absolute ((g k).exitTime (exhauster V l)) :=
  (consistent_read h.ex h.cons h.adm hl).symm

theorem lev_time {g : Ray} (h : Rg p V g) {l : ℕ} (hl : l ≤ k) :
    Ray.endTime V g l = (g k).exitTime (exhauster V l) := by
  have h2 := (h.adm k).exitTime_restrict (h.ex.1 l).1.1 (exhausts_mono h.ex hl)
  rw [consistent_read h.ex h.cons h.adm hl] at h2
  exact h2

/-- The index of the request is the label in the stage `k`. -/
theorem index_lab {g : Ray} (h : Rg p V g) :
    (RayCut.cut (stp o W (g k))).index V g = lab o W (exhauster V 0) (g k) := by
  show (g 0).index (min (stp o W (g k)) (Ray.endTime V g 0)) = _
  rw [lev_time h (Nat.zero_le k)]
  refine N26_1Fin.index_congr ?_
  rw [lev h (Nat.zero_le k)]
  show (g k).U (min _ _) = _
  rw [min_eq_right (min_le_right _ _)]

/-- The time at which the level `l` of a recorded ray stops. -/
def tm (V : Window) (l : ℕ) (r : Rcd) : ℝ :=
  if r.2 ∈ N24_3Fin.leftSet (exhauster V l) then onGood (fun e => e.exitTime (exhauster V l)) r.2 else r.1

theorem meas_tm (V : Window) (l : ℕ) : Measurable (tm V l) :=
  Measurable.ite (measurable_snd (N24_3Fin.leftSet_meas _))
    ((measurable_onGood (N22_1Fin.measurable_exitTime _)).comp measurable_snd) measurable_fst

/-- All levels of the recorded ray. -/
def fill (V : Window) (k : ℕ) (r : Rcd) : Ray := fun l =>
  if l < k then N27_3K2.absR (tm V l r, r.2) else N27_3K2.absR r

theorem meas_fill (V : Window) (k : ℕ) : Measurable (fill V k) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold fill
  by_cases hl : l < k
  · simp only [hl, ite_true]
    exact N27_3K2.meas_absR.comp ((meas_tm V l).prodMk measurable_snd)
  · simp only [hl, ite_false]
    exact N27_3K2.meas_absR

theorem fill_eq {g : Ray} (h : Rg p V g) {T : PlaneRay → ℝ} (hT : T (g k) ≤ Ray.endTime V g k) (l : ℕ) :
    (g l).absolute (T (g k)) = fill V k (rcdAt T (g k)) l := by
  have hg := (h.adm k).good
  have hr := good_absolute hg (T (g k))
  unfold fill
  by_cases hl : l < k
  · rw [ite_eq_left hl, N27_3K2.absR_eq (show ((tm V l (rcdAt T (g k)), (rcdAt T (g k)).2) : Rcd) ∈
      N27_3K2.GoodR from hr)]
    set e := g k with he
    set t := T e
    have hle : Leaves (exhauster V l) e := (h.adm k).leaves_sub (h.ex.1 l).1.1 (exhausts_mono h.ex hl.le)
    rw [lev h hl.le, absolute_absolute_min]
    show _ = (e.absolute t).absolute (tm V l (t, e.absolute t))
    unfold tm
    by_cases hc : e.exitTime (exhauster V l) ≤ t
    · have h1 : (e.absolute t) ∈ N24_3Fin.leftSet (exhauster V l) := ⟨hr, (N24_3Fin.left_known hle t).1 hc⟩
      rw [ite_eq_left h1, onGood_eq hr, exitTime_congr (SamePast.absolute e t) hle hc, min_eq_right hc,
        absolute_absolute _ hc]
    · have h1 : (e.absolute t) ∉ N24_3Fin.leftSet (exhauster V l) := fun h' =>
        hc ((N24_3Fin.left_known hle t).2 h'.2)
      rw [ite_eq_right h1, min_eq_left (not_le.1 hc).le, absolute_absolute _ le_rfl]
  · rw [ite_eq_right hl, N27_3K2.absR_eq (show rcdAt T (g k) ∈ N27_3K2.GoodR from hr)]
    show _ = ((g k).absolute (T (g k))).absolute (T (g k))
    rw [absolute_absolute _ le_rfl]
    exact (h.level_absolute (not_lt.1 hl) hT).symm

/-! ## The entry -/

/-- The entry of the record with all integers. -/
def ent (i : Fin n) (t : ℝ) (g : Fin n → Ray) : Entry n := (i, .cut t, true, fun l => (g i l).absolute t)

theorem report_one (hU : U ≠ ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) (i : Fin n) (t : ℝ) :
    Request.report U z g ([] ++ [⟨i, .cut t, true⟩]) .all = [ent i t g] := by
  rw [report_cut hU]
  · rfl
  · intro r hr
    rw [List.nil_append, List.mem_singleton] at hr
    rw [hr]; exact fun h => nomatch h

theorem record_one (hU : U ≠ ⊤) (z : Fin n → ℂ) (g : Fin n → Ray) :
    Schedule.record U z g (oneCut i o W k g) .all = [ent i (stp o W (g i k)) g] := by
  rw [← report_one hU z g i]
  unfold Schedule.record oneCut
  simp

theorem record_geo (z : Fin n → ℂ) (g : Fin n → Ray) :
    Schedule.record U z g (oneCut i o W k g) .geometric =
      [(i, .cut (stp o W (g i k)), false, Ray.addIndex (fun l => (g i l).absolute (stp o W (g i k)))
        (-((oneCut i o W k g 0).index U z g)))] := by
  unfold Schedule.record oneCut Request.report
  simp [Request.shows, RayCut.sample]

/-- The entry from the record of the ray in the stage `k`. -/
def full (V : Window) (k : ℕ) (i : Fin n) (r : Rcd) : Reports n := [] ++ [(i, .cut r.1, true, fill V k r)]

theorem meas_full (V : Window) (k : ℕ) (i : Fin n) : Measurable (full V k i) :=
  measurable_append (α := Entry n) measurable_const (measurable_const.prodMk
    ((measurable_cutOf.comp measurable_fst).prodMk (measurable_const.prodMk (meas_fill V k))))

theorem full_eq {g : Fin n → Ray} (h : Rg p V (g i)) {T : PlaneRay → ℝ}
    (hT : T (g i k) ≤ Ray.endTime V (g i) k) : [ent i (T (g i k)) g] = full V k i (rcdAt T (g i k)) := by
  unfold full ent
  rw [show (fun l => (g i l).absolute (T (g i k))) = fill V k (rcdAt T (g i k)) from
    funext fun l => fill_eq h hT l]
  rfl

/-- The record of the ray in the stage `k`, read in the list. -/
def rd (i : Fin n) (k : ℕ) (L : Reports n) : Rcd :=
  haveI : NeZero n := ⟨i.pos.ne'⟩
  (N30_2Meas.tcv (entry L 0).2.1, (entry L 0).2.2.2 k)

theorem meas_rd (i : Fin n) (k : ℕ) : Measurable (rd i k) := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have h1 : Measurable fun L : Reports n => entry L 0 := measurable_entry _
  exact (N30_2Meas.measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp h1))).prodMk
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h1))))

theorem rd_one (j : Fin n) (t : ℝ) (b : Bool) (g : Ray) : rd i k [(j, .cut t, b, g)] = (t, g k) := rfl

/-! ## On the sample space -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → Fin n → Ray}

/-- What is used of the sampled ray and its time. -/
structure Cut (P : Measure Ω) (p : Seed) (V : Window) (γ : Ω → Ray) (k : ℕ) (T : PlaneRay → ℝ) : Prop where
  rg : ∀ᵐ x ∂P, Rg p V (γ x)
  meas : AEMeasurable (fun x => γ x k) P
  stop : RecordStop (P.map fun x => γ x k) PlaneRay.absolute T
  le : ∀ᵐ x ∂P, T (γ x k) ≤ Ray.endTime V (γ x) k
  rcd : AEMeasurable (fun x => rcdAt T (γ x k)) P

/-- **The record and the record of the ray in one stage generate the same σ-algebra.** -/
theorem sigma_eq (hU : U ≠ ⊤) (H : Cut P p V (fun x => γ x i) k (stp o W)) :
    readSigma P (fun x => Schedule.record U z (γ x) (oneCut i o W k (γ x)) .all) =
      readSigma P fun x => rcdAt (stp o W) (γ x i k) := by
  refine le_antisymm (N26_1Fin.readSigma_mono (meas_full V k i) ?_)
    (N26_1Fin.readSigma_mono (meas_rd i k) ?_)
  · filter_upwards [H.rg, H.le] with x h1 h2
    rw [record_one hU]
    exact (full_eq h1 h2).symm
  · filter_upwards with x
    rw [record_one hU]
    rfl

/-- **The schedule of one request is adapted.** -/
theorem adapted (hU : U ≠ ⊤) (H : Cut P p (around U (z i)) (fun x => γ x i) k (stp o W)) :
    Schedule.adapted U z P γ (fun x => oneCut i o W k (γ x)) .all := by
  have ht : AEMeasurable (fun x => stp o W (γ x i k)) P := H.stop.1.comp_aemeasurable H.meas
  refine ⟨aemeasurable_pi_iff.2 fun j => ?_, fun j => ?_⟩
  · obtain ⟨t, htm, h1⟩ := ht
    refine ⟨fun x => ⟨i, .cut (t x), true⟩, ?_, h1.mono fun x hx => ?_⟩
    · refine measurable_comap_iff.2 ?_
      exact measurable_const.prodMk ((measurable_cutOf.comp htm).prodMk measurable_const)
    · have hx' : stp o W (γ x i k) = t x := hx
      show Request.mk i (.cut (stp o W (γ x i k))) true = Request.mk i (.cut (t x)) true
      rw [hx']
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have a0 : (fun x => Request.report U z (γ x) ((List.ofFn (oneCut i o W k (γ x))).take 0) .all) =
        fun _ => [] := by
      funext x; rfl
    have a3 : AEMeasurable (fun x => Request.report U z (γ x) ((List.ofFn (oneCut i o W k (γ x))).take 0 ++
        [⟨i, .cut (stp o W (γ x i k)), true⟩]) .all) P := by
      refine ((meas_full (around U (z i)) k i).comp_aemeasurable H.rcd).congr ?_
      filter_upwards [H.rg, H.le] with x h1 h2
      rw [List.take_zero, report_one hU]
      exact (full_eq h1 h2).symm
    have b1 : ∀ᵐ x ∂P, (RayCut.cut (stp o W (γ x i k))).valid (around U (z i)) (γ x i) :=
      H.le.mono fun x hx => ⟨k, hx⟩
    have b2 : Recovers P (fun x => Request.report U z (γ x) ((List.ofFn (oneCut i o W k (γ x))).take 0) .all)
        (fun x => (i, decide (RayCut.cut (stp o W (γ x i k)) = .seed))) := by
      rw [a0]
      exact ⟨aemeasurable_const, fun _ => (i, false), measurable_const, ae_of_all _ fun x => by simp⟩
    have b3 : Recovers P (fun x => Request.report U z (γ x) ((List.ofFn (oneCut i o W k (γ x))).take 0 ++
        [⟨i, .cut (stp o W (γ x i k)), true⟩]) .all) (fun _ => true) :=
      ⟨a3, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩
    have b4 : ∀ t : ℝ, Known P (observed fun x => Request.report U z (γ x)
        ((List.ofFn (oneCut i o W k (γ x))).take 0 ++ [⟨i, .cut t, true⟩]) .all)
        {x | stp o W (γ x i k) ≤ t} := fun t => by
      obtain ⟨C, hC, h1⟩ := known_iff.1 (H.stop.2 t)
      refine known_iff.2 ⟨(fun L => (rd i k L).2) ⁻¹' C, (measurable_snd.comp (meas_rd i k)) hC, ?_⟩
      filter_upwards [ae_of_ae_map H.meas h1] with x hx
      rw [List.take_zero, report_one hU]
      exact hx
    exact ⟨b1, b2, b3, b4⟩

end IGBlueprint.Lib.N30_2FinB1
