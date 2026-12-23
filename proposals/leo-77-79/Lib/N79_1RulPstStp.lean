import IGBlueprint.Lib.N79_1RulPstWay
import IGBlueprint.Lib.N79_1TwoGraphs

/-!
# `PastRun`: the stops of one line

`Tr` collects what is known for one field: the line `L` up to the level `n` enters `D`, and from there on it is a walk of the path `X`.
Then the stops at the balls which are `Live` have times before `c` (`live_time`), are dense (`exists_stop`), are counted once (`stop_inj`), and an
earlier stop is a stop of the later one (`stop_nest`, `stop_back`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr run_cont)
open IGBlueprint.Lib.N79_1RulWst (runTo)

/-! ### The balls -/

theorem isClosed_ball (i : ℕ) : IsClosed (ball i) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- The balls are a base of the topology. -/
theorem exists_ball {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) : ∃ i, pt z ∈ ball i ∧ ball i ⊆ pt '' U := by
  obtain ⟨ε, h0, h1⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h0)
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨a, ha⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hk0
  refine ⟨Nat.pair a k, ?_, image_mono fun y hy => h1 ?_⟩
  · refine ⟨z, ?_, rfl⟩
    rw [Nat.unpair_pair]; exact ha.le
  · rw [Nat.unpair_pair] at hy
    have h2 : dist y (TopologicalSpace.denseSeq ℂ a) ≤ 1 / ((k : ℝ) + 1) := hy
    have h3 := dist_triangle_right y z (TopologicalSpace.denseSeq ℂ a)
    exact Metric.mem_ball.2 (by linarith)

/-! ### Initial pieces cut at a closed set -/

theorem first_mem (L : Curve) (K : Set Sph) : L.firstTime K ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem L K

theorem first_hit {L : Curve} {K : Set Sph} (hK : IsClosed K) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : L.run u ∈ K) :
    L.run (L.firstTime K) ∈ K ∧ L.firstTime K ≤ u := by
  obtain ⟨-, h2, h3⟩ := N79_1Graphs.firstTime_mem (c := L) hK ⟨u, hu, h⟩
  exact ⟨h2, h3 u hu h⟩

/-- An initial piece which meets `K` is cut at the same place. -/
theorem through_part {L : Curve} {K : Set Sph} (hK : IsClosed K) {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc 0 r) (h : L.run u ∈ K) :
    (L.part 0 r).through K = L.through K := by
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0] at h
    have h1 : L.firstTime K = 0 := le_antisymm (first_hit hK ⟨le_rfl, zero_le_one⟩ h).2 (first_mem L K).1
    have h2 : (L.part 0 0).run 0 = L.run 0 := by have := part_start L 0 0; exact this
    have h3 : (L.part 0 0).firstTime K = 0 :=
      le_antisymm (first_hit hK ⟨le_rfl, zero_le_one⟩ (by rw [h2]; exact h)).2 (first_mem _ K).1
    unfold Curve.through
    rw [h1, h3, N50_2Fin.TailE.part_part L ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, mul_zero]
  · have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hr.2⟩
    obtain ⟨a1, a2⟩ := first_hit hK hu1 h
    have a0 := first_mem L K
    set a := L.firstTime K
    have har : a / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg a0.1 h0.le, (div_le_one h0).2 (a2.trans hu.2)⟩
    have hra : r * (a / r) = a := mul_div_cancel₀ _ h0.ne'
    have h1 : (L.part 0 r).run (a / r) = L.run a := by rw [N48_3Fin.part_run L hr har, hra]
    have h2 : (L.part 0 r).firstTime K = a / r := by
      obtain ⟨b1, b2⟩ := first_hit (L := L.part 0 r) hK har (by rw [h1]; exact a1)
      refine le_antisymm b2 ?_
      have b0 := first_mem (L.part 0 r) K
      rw [N48_3Fin.part_run L hr b0] at b1
      have b3 := (first_hit hK (⟨mul_nonneg h0.le b0.1, by nlinarith [b0.2, hr.2, b0.1]⟩ : r * _ ∈ Icc (0 : ℝ) 1) b1).2
      rw [div_le_iff₀' h0]; exact b3
    unfold Curve.through
    rw [h2, N50_2Fin.TailE.part_part L hr ⟨le_rfl, zero_le_one⟩ har, mul_zero, hra]

theorem through_finish (L : Curve) (K : Set Sph) : (L.through K).finish = L.run (L.firstTime K) := part_finish _ _ _

theorem through_trace (L : Curve) (K : Set Sph) : (L.through K).trace = L.run '' Icc 0 (L.firstTime K) :=
  part_tr _ le_rfl (first_mem L K).1 (first_mem L K).2

/-! ### One line -/

/-- What is known for one field. -/
structure Tr (I : AnnularCut) (D : Chamber) (n : ℕ) (L : Curve) (X : HalfPath) (c : ℝ≥0∞) (r₀ : ℝ) (ρ : ℝ≥0 → ℝ) : Prop where
  chart : D.marked
  valid : X.valid
  simple : L.Simple
  enter : D.enter ∈ L.trace
  away : L.finish ≠ D.enter
  atLevel : L.finish ∈ level I n
  below : ∀ t ∈ Ico (0 : ℝ) 1, L.run t ∉ level I n
  finite : ∀ t ∈ Icc (0 : ℝ) 1, L.run t ≠ pole
  walk : Walk L D.chart X c (D.first L) r₀ ρ
  whole : c ≠ ⊤ → r₀ = 1

namespace Tr

variable {I : AnnularCut} {D : Chamber} {n : ℕ} {L : Curve} {X : HalfPath} {c : ℝ≥0∞} {r₀ : ℝ} {ρ : ℝ≥0 → ℝ} (T : Tr I D n L X c r₀ ρ)
include T

theorem run_first : L.run (D.first L) = D.enter := (N17_2Step.firstTime_spec T.enter).2

theorem r0_mem : r₀ ∈ Icc (0 : ℝ) 1 := ⟨T.walk.nonneg.trans T.walk.lt.le, T.walk.le⟩

/-- The rest of an initial piece which goes beyond the entrance. -/
theorem onward_part {r : ℝ} (h1 : D.first L < r) (h2 : r ≤ 1) : onward D (L.part 0 r) = L.part (D.first L) r := by
  have h0 := T.walk.nonneg
  have hr0 : 0 < r := h0.trans_lt h1
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, h2⟩
  have hd : D.first L / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 hr0.le, (div_le_one hr0).2 h1.le⟩
  have e : r * (D.first L / r) = D.first L := mul_div_cancel₀ _ hr0.ne'
  have h3 : D.first (L.part 0 r) = D.first L / r := by
    have h4 : (L.part 0 r).run (D.first L / r) = D.enter := by rw [N48_3Fin.part_run L hr hd, e, T.run_first]
    show (L.part 0 r).firstTime {D.enter} = _
    rw [← h4]
    exact first_eq (N4_5B.simple_part T.simple le_rfl hr0 h2) hd
  unfold onward
  rw [h3, N50_2Fin.TailE.part_part L hr hd ⟨zero_le_one, le_rfl⟩, e, mul_one]

theorem rho_mem {s : ℝ≥0} (hs : (s : ℝ≥0∞) < c) : ρ s ∈ Ico (D.first L) r₀ := by
  have h0 : D.first L ≤ ρ s := by
    rcases eq_or_ne s 0 with rfl | h
    · rw [T.walk.zero]
    · rw [← T.walk.zero]; exact (T.walk.mono 0 s (pos_iff_ne_zero.2 h) hs.le).le
  exact ⟨h0, T.walk.upper s hs⟩

/-- The rest of the line up to the time `s`. -/
theorem onward_time {s : ℝ≥0} (h0 : 0 < s) (hs : (s : ℝ≥0∞) < c) : onward D (L.part 0 (ρ s)) = (runTo X s).map D.chart := by
  have h1 : D.first L < ρ s := by rw [← T.walk.zero]; exact T.walk.mono 0 s h0 hs.le
  rw [T.onward_part h1 ((T.rho_mem hs).2.le.trans T.walk.le), T.walk.part s hs.le]

/-- Up to a finite time the path is not at the exit. -/
theorem no_leave (s : ℝ≥0) : D.leave ∉ ((runTo X s).map D.chart).trace := by
  have hsub : (runTo X s).trace ⊆ range fun t => pt (X.η t) := by
    rw [runTo_coe, N5_2.trace_ofFun (runTo_cont T.valid s).continuousOn]
    rintro _ ⟨u, -, rfl⟩; exact ⟨_, rfl⟩
  have hh : (runTo X s).trace ⊆ closure half := hsub.trans (by rintro _ ⟨t, rfl⟩; exact pt_half T.valid t)
  rw [(N7_4Fin.map_facts' ((chart_cont T.chart).mono hh)).2.2]
  rintro ⟨x, hx, e⟩
  rw [← (chart_strip T.chart).1.2.2] at e
  obtain ⟨t, rfl⟩ := hsub hx
  exact OnePoint.coe_ne_infty _ (chart_inj T.chart (hh hx) N1_1.pole_mem_closure_half e)

/-- **The time of a stop which counts.** -/
theorem live_time {i : ℕ} (h : L.through (ball i) ∈ Live I D n i) : ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < c ∧ ρ s = L.firstTime (ball i) ∧
    L.through (ball i) = L.part 0 (ρ s) ∧ onward D (L.through (ball i)) = (runTo X s).map D.chart := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have hf := first_mem L (ball i)
  rw [through_trace] at h1
  rw [through_finish] at h2 h4 h5
  set r := L.firstTime (ball i) with hr
  have hfm : D.first L ∈ Icc (0 : ℝ) 1 := first_mem L _
  have hfr : D.first L < r := by
    obtain ⟨u, hu, e⟩ := h1
    have h6 : u = D.first L := T.simple ⟨hu.1, hu.2.trans hf.2⟩ hfm (e.trans T.run_first.symm)
    refine lt_of_le_of_ne (h6 ▸ hu.2) fun h7 => h2 ?_
    rw [← h7]; exact T.run_first
  have hS : L.through (ball i) = L.part 0 r := rfl
  have hr1 : r < 1 := lt_of_le_of_ne hf.2 fun h7 => h5 (by rw [h7]; exact T.atLevel)
  have hr0 : r < r₀ := by
    by_cases hc : c = ⊤
    · by_contra h7
      refine h3 ?_
      rw [hS, T.onward_part hfr hf.2, part_tr L T.walk.nonneg hfr.le hf.2]
      exact ⟨r₀, ⟨T.walk.lt.le, not_lt.1 h7⟩, by rw [T.walk.top hc]; exact (chart_strip T.chart).1.2.2⟩
    · rw [T.whole hc]; exact hr1
  obtain ⟨s, hs, e⟩ := T.walk.surj r ⟨hfr.le, hr0⟩
  have hs0 : 0 < s := pos_iff_ne_zero.2 fun h0 => by rw [h0, T.walk.zero] at e; exact hfr.ne e
  exact ⟨s, hs0, hs, e, by rw [hS, e], by rw [hS, ← e]; exact T.onward_time hs0 hs⟩

/-- **The stops which count are dense.** -/
theorem exists_stop {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) ≤ c) :
    ∃ i, L.through (ball i) ∈ Live I D n i ∧ ∃ s' : ℝ≥0, s < s' ∧ s' < t ∧ ρ s' = L.firstTime (ball i) := by
  obtain ⟨m, hm1, hm2⟩ := exists_between hst
  have hmc : (m : ℝ≥0∞) < c := (ENNReal.coe_lt_coe.2 hm2).trans_le ht
  have hsc : (s : ℝ≥0∞) < c := (ENNReal.coe_lt_coe.2 hm1).trans hmc
  have a1 := T.rho_mem hmc
  have a2 := T.rho_mem hsc
  have a3 := T.walk.mono s m hm1 hmc.le
  have h0 := T.walk.nonneg
  have hle := T.walk.le
  have hmI : ρ m ∈ Icc (0 : ℝ) 1 := ⟨h0.trans a1.1, a1.2.le.trans hle⟩
  -- a ball at the place of `m`, away from the line up to the time `s`
  set K : Set Sph := L.run '' Icc 0 (ρ s) with hK
  have hKc : IsClosed K := (isCompact_Icc.image (run_cont L)).isClosed
  have hmK : L.run (ρ m) ∉ K := by
    rintro ⟨u, hu, e⟩
    exact (hu.2.trans_lt a3).ne (T.simple ⟨hu.1, hu.2.trans (a2.2.le.trans hle)⟩ hmI e)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (T.finite _ hmI)
  have hz : pt z = L.run (ρ m) := hz
  obtain ⟨i, hi1, hi2⟩ := exists_ball (U := pt ⁻¹' Kᶜ) (hKc.isOpen_compl.preimage OnePoint.continuous_coe) (z := z) (by
    show pt z ∈ Kᶜ; rw [hz]; exact hmK)
  rw [hz] at hi1
  obtain ⟨b1, b2⟩ := first_hit (isClosed_ball i) hmI hi1
  have b0 := first_mem L (ball i)
  set r := L.firstTime (ball i) with hr
  have b3 : ρ s < r := by
    by_contra h1
    obtain ⟨y, hy, e⟩ := hi2 b1
    exact hy (by rw [e]; exact ⟨r, ⟨b0.1, not_lt.1 h1⟩, rfl⟩)
  have hfr : D.first L < r := a2.1.trans_lt b3
  have hr0 : 0 < r := h0.trans_lt hfr
  have hr1 : r < 1 := b2.trans_lt (a1.2.trans_le hle)
  -- the first ball which gives this stop
  set S := L.part 0 r with hS
  have hSf : S.finish = L.run r := part_finish _ _ _
  have hex : ∃ j, S.finish ∈ ball j ∧ S.through (ball j) = S :=
    ⟨i, by rw [hSf]; exact b1, through_part (isClosed_ball i) b0 ⟨b0.1, le_rfl⟩ b1⟩
  obtain ⟨c1, c2⟩ := Nat.find_spec hex
  have cmin : ∀ k < Nat.find hex, S.finish ∈ ball k → S.through (ball k) ≠ S := fun k hk h1 h2 => Nat.find_min hex hk ⟨h1, h2⟩
  generalize Nat.find hex = j at c1 c2 cmin
  have c3 : L.through (ball j) = S := by
    rw [← through_part (isClosed_ball j) b0 ⟨b0.1, le_rfl⟩ (by rw [← hSf]; exact c1)]; exact c2
  have c4 : L.firstTime (ball j) = r := by
    refine T.simple (first_mem L _) b0 ?_
    rw [← through_finish, c3, hSf]
  obtain ⟨s', hs', e⟩ := T.walk.surj r ⟨hfr.le, b2.trans_lt a1.2⟩
  have hs0 : 0 < s' := pos_iff_ne_zero.2 fun h0 => by rw [h0, T.walk.zero] at e; exact hfr.ne e
  have hfm : D.first L ∈ Icc (0 : ℝ) 1 := first_mem L _
  refine ⟨j, ?_, s', ?_, ?_, by rw [c4, e]⟩
  · rw [c3]
    refine ⟨?_, ?_, ?_, c1, ?_, cmin⟩
    · rw [hS, part_tr L le_rfl hr0.le b0.2]; exact ⟨_, ⟨h0, hfr.le⟩, T.run_first⟩
    · rw [hSf, ← T.run_first]; exact fun h1 => hfr.ne' (T.simple b0 hfm h1)
    · rw [hS, ← e, T.onward_time hs0 hs']; exact T.no_leave s'
    · rw [hSf]; exact T.below r ⟨b0.1, hr1⟩
  · by_contra h1
    rcases (not_lt.1 h1).eq_or_lt with h2 | h2
    · rw [h2] at e; exact b3.ne e
    · have := T.walk.mono s' s h2 hsc.le; rw [e] at this; exact this.not_gt b3
  · refine lt_of_le_of_lt ?_ hm2
    by_contra h1
    have := T.walk.mono m s' (not_le.1 h1) hs'.le
    rw [e] at this; exact this.not_ge b2

omit T in
/-- **Each stop counts once.** -/
theorem stop_inj {i j : ℕ} (hi : L.through (ball i) ∈ Live I D n i) (hj : L.through (ball j) ∈ Live I D n j)
    (e : L.firstTime (ball i) = L.firstTime (ball j)) : i = j := by
  have key : ∀ i j : ℕ, L.through (ball i) ∈ Live I D n i → L.through (ball j) ∈ Live I D n j → L.firstTime (ball i) = L.firstTime (ball j) →
      ¬ i < j := fun i j hi hj e h => by
    have e1 : L.through (ball i) = L.through (ball j) := by unfold Curve.through; rw [e]
    have h1 := hi.2.2.2.1
    refine hj.2.2.2.2.2 i h (by rw [← e1]; exact h1) ?_
    rw [through_finish] at h1
    refine (through_part (isClosed_ball i) (first_mem L _) (u := L.firstTime (ball i)) ⟨(first_mem L _).1, e.le⟩ h1).trans e1
  exact le_antisymm (not_lt.1 (key j i hj hi e.symm)) (not_lt.1 (key i j hi hj e))

omit T in
/-- An earlier stop is a stop of the later one. -/
theorem stop_nest {i j : ℕ} (hi : L.through (ball i) ∈ Live I D n i) (h : L.firstTime (ball i) ≤ L.firstTime (ball j)) :
    (L.through (ball j)).through (ball i) = L.through (ball i) := by
  have h1 := hi.2.2.2.1
  rw [through_finish] at h1
  exact through_part (isClosed_ball i) (first_mem L _) ⟨(first_mem L _).1, h⟩ h1

omit T in
/-- A stop of a stop is a stop of the line. -/
theorem stop_back {i j : ℕ} (hi : (L.through (ball j)).through (ball i) ∈ Live I D n i) :
    (L.through (ball j)).through (ball i) = L.through (ball i) := by
  have h1 := hi.2.2.2.1
  have hb := first_mem (L.through (ball j)) (ball i)
  have hj := first_mem L (ball j)
  rw [through_finish] at h1
  unfold Curve.through at h1 hb ⊢
  rw [N48_3Fin.part_run L hj hb] at h1
  exact through_part (isClosed_ball i) hj ⟨mul_nonneg hj.1 hb.1, mul_le_of_le_one_right hj.1 hb.2⟩ h1

end Tr
end IGBlueprint.Lib.N79_1RulPst
