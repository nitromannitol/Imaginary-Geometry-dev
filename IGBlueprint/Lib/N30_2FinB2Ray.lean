import IGBlueprint.Lib.N30_2FinB2Cut
import IGBlueprint.Lib.N27_3K1Own
import IGBlueprint.Lib.N30_2Cpl

/-!
# Node 30.2, step B2: one cut plane ray

The sequence of a canonical plane ray with a turn, cut at the time `T` of a request: its history at `T`
is the ray with the turn which belongs to the first exit (`hist_seq`), the reference integer is `ix_seq`,
the record of the ray is read from the history (`record_seq`), the integer at `min 0 T` too (`turn_seq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N25_1Fin (Full rg_plane)

variable {e : PlaneRay} {W : Window} {k : ℕ}

/-- The exit time from a stage. -/
abbrev lv (m : ℕ) (e : PlaneRay) : ℝ := e.exitTime (exhauster ⊤ m)

theorem turn_neg_add (u : ℝ) (I : ℤ) : turn (u + ((-I : ℤ) : ℝ) * fullTurn) = turn u - I := by
  rw [turn_add]; ring

theorem stp_seq (he : Full e) (I : ℤ) (h0 : (0 : ℂ) ∈ points W) (hk : points W ⊆ points (exhauster ⊤ k))
    (o : Option ℝ) : stp o W ((e.addIndex I).sequence k) = stp o W e := by
  have hr := rg_plane (p := default) he I
  have hE := N29_1.exhauster_top.1 k
  have hc : IsCompact (closure (points W)) :=
    hE.1.2.2.1.of_isClosed_subset isClosed_closure (closure_mono hk)
  have hle : e.exitTime W ≤ e.exitTime (exhauster ⊤ k) := exitTime_le h0 (Starts.tendsto he.st)
    fun hh => (he.lv _ hE.1.1 hE.1.2.2.1).1 (hk hh)
  have h1 : ((e.addIndex I).sequence k).exitTime W = e.exitTime W :=
    show (e.absolute (e.exitTime (exhauster ⊤ k))).exitTime W = _ from
      exitTime_congr (SamePast.absolute e _) (he.lv W h0 hc) hle
  cases o with
  | none => exact h1
  | some q => exact congrArg (min q) h1

theorem stp_le_lv (he : Full e) (h0 : (0 : ℂ) ∈ points W) (hk : points W ⊆ points (exhauster ⊤ k))
    (o : Option ℝ) : stp o W e ≤ lv k e := by
  have hE := N29_1.exhauster_top.1 k
  exact (stp_le o W e).trans (exitTime_le h0 (Starts.tendsto he.st)
    fun hh => (he.lv _ hE.1.1 hE.1.2.2.1).1 (hk hh))

theorem level_cut (I : ℤ) (m : ℕ) (t : ℝ) :
    ((e.addIndex I).sequence m).absolute t = (e.addIndex I).absolute (min (lv m e) t) :=
  (absolute_absolute_min (e.addIndex I) t (lv m e)).trans (by rw [min_comm])

/-- **The reference integer of the request.** -/
theorem ix_seq (he : Full e) (I : ℤ) (t : ℝ) :
    ((e.addIndex I).sequence 0).index (min t (Ray.endTime ⊤ (e.addIndex I).sequence 0)) =
      turn (e.U (min (lv 0 e) t)) + I := by
  have hr := rg_plane (p := default) he I
  show ((e.addIndex I).sequence 0).index (min t (((e.addIndex I).sequence 0).exitTime (exhauster ⊤ 0))) = _
  rw [N30_2Meas.index_baseTime (hr.adm 0).fixed]
  exact turn_add _ _

/-- **The history of the cut ray.** -/
theorem hist_seq (he : Full e) (I : ℤ) (t : ℝ) (m : ℕ) : Ray.history ⊤ (e.addIndex I).sequence t m =
    (e.addIndex (-turn (e.U (min (lv 0 e) t)))).absolute (min (lv m e) t) := by
  unfold Ray.history
  simp only [ite_true]
  rw [ix_seq he I t, level_cut, ← addIndex_absolute, N25_1Fin.addIndex_addIndex]
  congr 2
  ring

variable {T : ℝ}

theorem hist_k (he : Full e) (I : ℤ) (hT : T ≤ lv k e) : Ray.history ⊤ (e.addIndex I).sequence T k =
    (e.addIndex (-turn (e.U (min (lv 0 e) T)))).absolute T := by
  rw [hist_seq he, min_eq_right hT]

/-- **The record of the plane ray is read from the history.** -/
theorem record_seq (he : Full e) (I : ℤ) (hT : T ≤ lv k e) (ρ : ℝ) :
    (Ray.history ⊤ (e.addIndex I).sequence T k).record ρ T = e.record ρ T := by
  rw [hist_k he I hT, N25_1Fin.record_stop]

theorem turn_seq (he : Full e) (I : ℤ) (hT : T ≤ lv k e) :
    turn ((Ray.history ⊤ (e.addIndex I).sequence T k).U (min 0 T)) =
      turn (e.U (min 0 T)) - turn (e.U (min (lv 0 e) T)) := by
  rw [hist_k he I hT]
  show turn (e.U (min T (min 0 T)) + _) = _
  rw [min_eq_right (min_le_right _ _), turn_neg_add]

/-- **The observed set.** -/
theorem seen_seq (he : Full e) (I : ℤ) (hT : T ≤ lv k e) (z : ℂ) :
    (Ray.front ⊤ z (e.addIndex I).sequence T).finiteTrace = (· + z) '' e.trace T := by
  have hr := rg_plane (p := default) he I
  have hu : ∀ m, Ray.endTime ⊤ (e.addIndex I).sequence m = lv m e := fun m => by
    have hE := N29_1.exhauster_top.1 m
    show (e.absolute (e.exitTime (exhauster ⊤ m))).exitTime (exhauster ⊤ m) = _
    exact exitTime_congr (SamePast.absolute e _) (he.lv _ hE.1.1 hE.1.2.2.1) le_rfl
  have ha : around ⊤ z = ⊤ := N25_1Fin.around_top rfl z
  rw [N30_2Cpl.front_finiteTrace (hr.adm _).continuous_η (hr.adm _).tendsto, ha]
  congr 1
  set c := N30_2Cpl.clockLevel ⊤ (e.addIndex I).sequence T
  have h1 : T ≤ lv c e := by
    rw [← hu]
    exact N25_1Fin.Rg.clock_le ⟨k, by rw [hu]; exact hT⟩
  refine (N27_3K1.rcd_trace ((e.addIndex I).sequence c) T).symm.trans ?_
  rw [level_cut, min_eq_right h1, N27_3K1.rcd_trace]
  rfl

end IGBlueprint.Lib.N30_2FinB2
