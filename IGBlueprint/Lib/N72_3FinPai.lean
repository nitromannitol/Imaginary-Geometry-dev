import IGBlueprint.Lib.N72_3FinImg
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N59_1FinTrkLin
import IGBlueprint.Lib.N62_6FinQRb

/-!
# Node 72.3: the two bands at the collision

`Pair`: the old band, the band from the root, and the foot off the opposite old bank. `Pair.main`: the walls, seen in the old chart and followed by the old banks (the
right one from the foot on), are a band; its closed band is the union of the two.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem disk_closed edge_times)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)
open IGBlueprint.Lib.N38_1Fin (frontier_strip)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

/-- The two bands. -/
structure Pair (K : ℝ) (e : Prop) (r r' : Radial) (t : ℝ≥0) (E : SphereMap) (W : BankPair) (X R Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber) : Prop where
  old : Old r t E W X R
  root : Root K e r' Y Z q V
  foot : E (realPt q) ∉ (W .left).trace

/-- The image of the band from the root. -/
def push (E : SphereMap) (Z : BankPair) (q : ℝ) : BankPair := fun s => (filled Z q s).map E

/-- The joined pair; `n` is the time of the foot on the right old bank. -/
def join (E : SphereMap) (Z W : BankPair) (n : ℝ) : BankPair :=
  fun s => s.select (((Z .left).map E).join (W .left)) (((Z .right).map E).join ((W .right).part n 1))

theorem filled_left (Z : BankPair) (q : ℝ) : filled Z q .left = Z .left := rfl
theorem filled_right (Z : BankPair) (q : ℝ) : filled Z q .right = (Z .right).join (linePiece q 0) := rfl
theorem join_left (E : SphereMap) (Z W : BankPair) (n : ℝ) : join E Z W n .left = ((Z .left).map E).join (W .left) := rfl
theorem join_right (E : SphereMap) (Z W : BankPair) (n : ℝ) : join E Z W n .right = ((Z .right).map E).join ((W .right).part n 1) := rfl

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := N7_3Fin.realPt_inj h
theorem real_ne (y : ℝ) : realPt y ≠ pole := OnePoint.coe_ne_infty _
theorem real_cl (y : ℝ) : realPt y ∈ closure half := frontier_subset_closure (N47_2Fin.realPt_front y)
theorem real_off (y : ℝ) : realPt y ∉ half := N7_3Fin.realPt_not_half y

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}
  (h : Pair K e r r' t E W X R Y Z q V)
include h

theorem Ec : ContinuousOn E (closure half) := h.old.ext.2
theorem strip : StripChart E (E '' half) (E (pt 0)) (E pole) := ⟨⟨h.old.ext, rfl, rfl⟩, h.old.inj⟩
theorem poleU : pole ∉ E '' half := fun h1 => pole_not_half (h.old.sub h1)
theorem clU : closure (E '' half) = E '' closure half := (frontier_strip h.strip).2.1
theorem imgcl : E '' closure half ⊆ closure half := h.clU ▸ closure_mono h.old.sub

theorem hW : W.ordered X := h.old.enc.1
theorem q0 : q < 0 := h.root.foot.2
theorem q1 : -1 < q := h.root.foot.1

theorem lineZ : (linePiece q 0).Simple ∧ (linePiece q 0).start = realPt q ∧ (linePiece q 0).finish = realPt 0 ∧
    (linePiece q 0).trace = realPt '' Icc q 0 := N43_3Fin.line_facts h.q0

theorem jointR : (Z .right).finish = (linePiece q 0).start := h.root.endR.trans h.lineZ.2.1.symm

theorem fr_trace : (filled Z q .right).trace = (Z .right).trace ∪ realPt '' Icc q 0 := by
  rw [filled_right, N7_3Fin.trace_join h.jointR, h.lineZ.2.2.2]

theorem wall_sub (s : Side) : (Z s).trace ⊆ (filled Z q s).trace := by
  cases s
  · exact subset_rfl
  · rw [h.fr_trace]; exact subset_union_left

theorem f_cl (s : Side) : (filled Z q s).trace ⊆ closure half := fun _ hz => h.root.inside (Or.inr (rim_of hz))
theorem wall_cl (s : Side) : (Z s).trace ⊆ closure half := (h.wall_sub s).trans (h.f_cl s)

/-- **A wall meets the segment `[-1, 0]` only at its end.** -/
theorem wall_real {s : Side} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) (hz : realPt y ∈ (Z s).trace) : realPt y = (Z s).finish := by
  obtain ⟨u, hu, eu⟩ := hz
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0] at eu
    exact absurd (eu.symm.trans (h.root.walls s).1) (real_ne _)
  rcases hu.2.eq_or_lt with h1 | h1
  · rw [← eu, h1]; rfl
  rcases h.root.real s u ⟨h0, h1⟩ ⟨y, eu.symm⟩ with ⟨j, hj, x, hx, ex⟩ | ⟨-, rfl, hx⟩
  · have : x = y := real_inj (ex.trans eu)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [hx.1, hy.2]
  · rw [eu] at hx
    have hx' : (y : ℝ) ∈ Icc 0 (1 + q) := hx
    rw [h.root.endL, le_antisymm hy.2 hx'.1]

theorem closed_real {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) (hz : realPt y ∈ (filled Z q).closed) : y ∈ Icc q 0 := by
  rcases hz with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact absurd (h.root.disks C hC h2) (real_off y)
  rcases h1 with h1 | h1
  · have := real_inj ((h.wall_real (s := .left) hy h1).trans h.root.endL)
    rw [this]; exact ⟨h.q0.le, le_rfl⟩
  · rw [h.fr_trace] at h1
    rcases h1 with h1 | ⟨x, hx, ex⟩
    · have := real_inj ((h.wall_real (s := .right) hy h1).trans h.root.endR)
      rw [this]; exact ⟨le_rfl, h.q0.le⟩
    · rwa [← real_inj ex]

/-- A common point of the image and the old band is on the lap. -/
theorem common {z : Sph} (hz : z ∈ closure half) (hW : E z ∈ W.closed) : ∃ y ∈ Icc (-1 : ℝ) 0, z = realPt y := by
  have h1 : E z ∈ W.closed ∩ E '' closure half := ⟨hW, _, hz, rfl⟩
  rw [h.old.meet] at h1
  obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := h1
  exact ⟨y, hy, (h.old.inj (real_cl y) hz e1).symm⟩

theorem lap_old {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) : E (realPt y) ∈ W.closed := by
  have h1 : E (realPt y) ∈ W.closed ∩ E '' closure half := by rw [h.old.meet]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact h1.1

/-! ### The old right bank -/

omit h in
theorem lapF : (linePiece 0 (-1)).trace = realPt '' Icc (-1) 0 ∧ (linePiece 0 (-1)).start = realPt 0 ∧ (linePiece 0 (-1)).finish = realPt (-1) := by
  refine ⟨?_, (N59_1Fin.line_simple (by norm_num)).2, N62_6Fin.line_fin 0 (-1)⟩
  rw [N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]

theorem lapE : ((linePiece 0 (-1)).map E).start = E (realPt 0) ∧ ((linePiece 0 (-1)).map E).finish = E (realPt (-1)) ∧
    ((linePiece 0 (-1)).map E).trace = E '' (realPt '' Icc (-1) 0) := by
  have h1 : (linePiece 0 (-1)).trace ⊆ closure half := by rw [lapF.1]; rintro _ ⟨y, -, rfl⟩; exact real_cl y
  obtain ⟨a, b, c⟩ := N7_4Fin.map_facts' (h.Ec.mono h1)
  exact ⟨a.trans (congrArg E lapF.2.1), b.trans (congrArg E lapF.2.2), by rw [c, lapF.1]⟩

theorem lap_right : E '' (realPt '' Icc (-1) 0) ⊆ (W .right).trace := by
  rw [h.old.right, N7_3Fin.trace_join (h.lapE.2.1.trans h.old.joint.symm), h.lapE.2.2]
  exact subset_union_left

theorem W0 (s : Side) : (W s).run 0 = E (realPt 0) := ((h.hW.1 s).2.1).trans h.old.finish
theorem W1 (s : Side) : (W s).run 1 = pole := ((h.hW.1 s).2.2).trans h.old.start

/-- **The time of the foot on the right old bank.** -/
theorem exists_n : ∃ n ∈ Ioo (0 : ℝ) 1, (W .right).run n = E (realPt q) ∧ (W .right).run '' Icc 0 n = E '' (realPt '' Icc q 0) := by
  have hs := (h.hW.1 .right).1
  have hsub : realPt '' Icc q 0 ⊆ realPt '' Icc (-1) 0 := image_mono (Icc_subset_Icc h.q1.le le_rfl)
  obtain ⟨n, hn, en⟩ := h.lap_right ⟨_, ⟨q, ⟨h.q1.le, h.q0.le⟩, rfl⟩, rfl⟩
  have n0 : 0 < n := hn.1.lt_of_ne fun e1 => by
    rw [← e1, h.W0] at en
    exact h.q0.ne' (real_inj (h.old.inj (real_cl _) (real_cl _) en))
  obtain ⟨l1, l2, l3, l4⟩ := h.lineZ
  have hc : (linePiece q 0).trace ⊆ closure half := by rw [l4]; rintro _ ⟨y, -, rfl⟩; exact real_cl y
  have hr1 : (linePiece 0 q).trace = realPt '' Icc q 0 := by rw [N62_7Fin.Slit.line_trace, uIcc_of_ge h.q0.le]
  have hc' : (linePiece 0 q).run '' Icc 0 1 ⊆ closure half := by
    rw [show (linePiece 0 q).run '' Icc 0 1 = (linePiece 0 q).trace from rfl, hr1, ← l4]; exact hc
  obtain ⟨χ, T⟩ := Trk.of_sub (F := E) (N59_1Fin.line_simple h.q0.ne').1 hs mem0 mem1 zero_lt_one mem0 hn n0 (h.Ec.mono hc') (h.old.inj.mono hc')
    (by rw [show (linePiece 0 q).run '' Icc 0 1 = (linePiece 0 q).trace from rfl, hr1]; exact (image_mono hsub).trans h.lap_right)
    ((congrArg E (N59_1Fin.line_simple h.q0.ne').2).trans (h.W0 _).symm) ((congrArg E (N62_6Fin.line_fin 0 q)).trans en.symm)
  have hi := T.imageC
  rw [show (linePiece 0 q).run '' Icc 0 1 = (linePiece 0 q).trace from rfl, hr1] at hi
  refine ⟨n, ⟨n0, hn.2.lt_of_ne fun e1 => ?_⟩, en, hi⟩
  rw [e1, h.W1] at en
  have h2 : (W .right).run 1 ∈ E '' (realPt '' Icc q 0) := by rw [← hi, e1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h3 : E (realPt (-1)) ∈ (W .right).run '' Icc 0 1 := h.lap_right ⟨_, ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩
  rw [e1] at hi
  rw [hi] at h3
  obtain ⟨_, ⟨y, hy, rfl⟩, e2⟩ := h3
  have := real_inj (h.old.inj (real_cl _) (real_cl _) e2)
  linarith [hy.1, h.q1]

/-! ### The joined walks -/

theorem mapF (s : Side) : ((Z s).map E).start = E pole ∧ ((Z s).map E).finish = E (Z s).finish ∧ ((Z s).map E).trace = E '' (Z s).trace ∧ ((Z s).map E).Simple := by
  obtain ⟨a, b, c⟩ := N7_4Fin.map_facts' (h.Ec.mono (h.wall_cl s))
  obtain ⟨χ, T⟩ := Trk.of_map (h.root.walls s).2.1 (h.Ec.mono (h.wall_cl s)) (h.old.inj.mono (h.wall_cl s))
  refine ⟨a.trans (congrArg E (h.root.walls s).1), b, c, fun u hu v hv huv => ?_⟩
  obtain ⟨u', hu', rfl⟩ := T.surj hu
  obtain ⟨v', hv', rfl⟩ := T.surj hv
  rw [T.run _ hu', T.run _ hv'] at huv
  rw [(h.root.walls s).2.1 hu' hv' (h.old.inj (h.wall_cl s (run_mem _ hu')) (h.wall_cl s (run_mem _ hv')) huv)]

omit h in
theorem bank_closed {s : Side} {z : Sph} (hz : z ∈ (W s).trace) : z ∈ W.closed := Or.inr (rim_of hz)

end Pair

end IGBlueprint.Lib.N72_3Fin
