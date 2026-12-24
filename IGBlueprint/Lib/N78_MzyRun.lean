import IGBlueprint.Lib.N78_MzyPth
import IGBlueprint.Lib.N78_MyuLin
import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N42_1JoinGeometry

/-!
# Node 78.1, `TrialBackStep`: the data of a moving path

`Runs`: the times on the boundary line `X` and on the path `M` at which the seed line `L` comes to `X`. `runs_of`: these times exist for all paths with the same chords in the other lenses,
with one tail `T` and one past `K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Myu
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N78_SlnFin (phys)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

structure Runs (l : Lens) (T : Curve) (K : Set Sph) (L C X M : Curve) (t t' r s u : ℝ) : Prop where
  simple : X.Simple
  shut : X.trace ⊆ closure half
  t0 : 0 < t
  tt : t < t'
  t1 : t' ≤ 1
  join : L.part (L.firstTime X.trace) 1 = X.part t t'
  rest : C = X.part t' 1
  r0 : 0 ≤ r
  ru : r ≤ u
  us : u ≤ s
  s1 : s ≤ 1
  proper : M ∈ properCurves
  hit : M.run u = look l (X.run t)
  head : M.part r u = (X.part 0 t).map (look l)
  line : ((L.part 0 (L.firstTime X.trace)).map (look l)).join (M.part u 1) = ((L.join C).map (look l)).join T
  tail : M.part s 1 = T
  fin : M.run s = look l (X.run 1)
  out : ∀ v ∈ Icc s 1, M.run v ∉ phys l
  past : M.run '' Icc 0 r = K

theorem runs_of {A B : Curve} (hW : Whole A) (hB : Moves A B) {l : Lens} (hl : l.incident (heldLift A) ((heldLift A).translate 1)) (hs : l.scaled)
    (hlk : ContinuousOn (look l) (closure half)) :
    ∃ (T : Curve) (K : Set Sph), ∀ M X L C : Curve, Moves A M → M ∈ properCurves →
      (∀ k : Lens, k.incident (heldLift A) ((heldLift A).translate 1) → k.scaled → k.dom ≠ l.dom →
        k.traversal (relativeLift (heldLift A) M).packedLine = k.traversal (relativeLift (heldLift A) B).packedLine) →
      l.traversal (relativeLift (heldLift A) M).packedLine = X → X.Simple → X.run 1 = pole → X.trace ⊆ closure half → L.trace ⊆ closure half →
      N78_Myu.Joined X L → AgreeToBank (afterEnd X L) C L → ∃ t t' r s u, Runs l T K L C X M t t' r s u := by
  obtain ⟨T, K, h⟩ := path_frame hW hB hl hs
  refine ⟨T, K, fun M X L C hM hMp hsame hX hXs hX1 hXc hLc hJ hC => ?_⟩
  obtain ⟨r, s, hr, hrs, hs1, hch, hT, hK, hout⟩ := h M hM hsame
  rw [hX] at hch
  obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
  have hC' := joined_rest hXs hX1 h0 h1 h2 h3 hC
  have hsf : M.start ≠ M.finish := by rw [hMp.1, hMp.2.1]; exact OnePoint.coe_ne_infty _
  have hn : (M.part r s).Nontrivial := by
    obtain ⟨v, hv1, hv2, hv3⟩ := N38_1Fin.no_pause hsf (s := ⟨r, hr, hrs.le.trans hs1⟩) (t := ⟨s, hr.trans hrs.le, hs1⟩) hrs
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at hv3
    exact N78_Mwd.nontrivial_part hr hrs.le hs1 (s := v) (t := r) ⟨hv1, hv2⟩ ⟨le_rfl, hrs.le⟩ hv3
  obtain ⟨u, hu, e1, e2, e3⟩ := cut_map hlk hXc (t := t) ⟨h0.le, h1.le.trans h2⟩ hrs.le hch hn
  refine ⟨t, t', r, s, u, hXs, hXc, h0, h1, h2, h3, hC', hr, hu.1, hu.2, hs1, hMp, e1, e2, ?_, hT, ?_, hout, hK⟩
  · rw [← hT]
    exact line_at hlk hXc hLc h0 h1 h2 (first_mem L X.trace) h3 hC' hu.2 hs1 e3
  · rw [← N47_3Fin.run_part_one M r s, ← hch]
    exact N7_4.finish_map_of_continuousOn shut_compact hXc hlk

namespace Runs

variable {l : Lens} {T : Curve} {K : Set Sph} {L C X M : Curve} {t t' r s u : ℝ} (R : Runs l T K L C X M t t' r s u)
include R

theorem uI : u ∈ I := ⟨R.r0.trans R.ru, R.us.trans R.s1⟩

theorem first_lt : L.firstTime X.trace < 1 := joined_time R.simple R.t0 R.tt R.t1 R.join

theorem meet : L.run (L.firstTime X.trace) = X.run t := (ends_joined R.join).1

/-- The seed line from its first point on `X` on, and the continuation, are the rest of `X`. -/
theorem rest_on : L.run '' Icc (L.firstTime X.trace) 1 ∪ C.trace = X.run '' Icc t 1 := by
  rw [after_on R.t0 R.tt R.t1 R.join, R.rest, N47_3Fin.trace_part _ (R.t0.trans R.tt).le R.t1 le_rfl, ← image_union, Icc_union_Icc_eq_Icc R.tt.le R.t1]

theorem all_on : L.trace ∪ C.trace = L.run '' Ico 0 (L.firstTime X.trace) ∪ X.run '' Icc t 1 := by
  have h := first_mem L X.trace
  rw [← R.rest_on, ← union_assoc, ← image_union, Ico_union_Icc_eq_Icc h.1 h.2]
  rfl

theorem shut_all (hL : L.trace ⊆ closure half) : L.trace ∪ C.trace ⊆ closure half := by
  refine union_subset hL ?_
  rw [R.rest]; exact part_sub R.shut (R.t0.trans R.tt).le R.t1 le_rfl

theorem start_ne : M.start ≠ M.finish := by rw [R.proper.1, R.proper.2.1]; exact OnePoint.coe_ne_infty _

/-- The trace of the common line. -/
theorem line_trace (hlk : ContinuousOn (look l) (closure half)) (hL : L.trace ⊆ closure half) :
    (((L.join C).map (look l)).join T).trace = look l '' (L.trace ∪ C.trace) ∪ T.trace := by
  have hK := shut_compact
  have j : L.finish = C.start := by rw [R.rest, N47_3Fin.run_part_zero]; exact (ends_joined R.join).2
  have h1 : (L.join C).trace = L.trace ∪ C.trace := N42_1JoinGeometry.trace_join j
  have h2 : (L.join C).trace ⊆ closure half := h1 ▸ R.shut_all hL
  have h3 : ((L.join C).map (look l)).trace = look l '' (L.join C).trace := N4_1.trace_map_compact hK h2 hlk
  rw [← h1, ← h3]
  refine N42_1JoinGeometry.trace_join ?_
  rw [N7_4.finish_map_of_continuousOn hK h2 hlk, N1_1.join_finish _ _ j, ← R.tail, N47_3Fin.run_part_zero, R.fin, R.rest, N47_3Fin.run_part_one]

end Runs
end IGBlueprint.Lib.N78_Mzy
