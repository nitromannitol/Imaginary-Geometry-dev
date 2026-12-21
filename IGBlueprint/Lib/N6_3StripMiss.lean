import IGBlueprint.Lib.N6_3Interval
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 6.3: missing the strips around the changed interval

IG.tex 2401-2405: "On this event the interval comparison gives absolute continuity of the
restricted law of `B` with respect to the adjacent chord." The interval comparison
(`N6_3Altered.equiv_altered`) restricts to curves missing a closed strip `Strip a b ε` around the
real interval `[a, b]`. The coupling event of node 6.3 asks that `B` miss one of the strips of
radius `rad n`.

* `isCompact_strip`: the closed strips are compact.
* `measurableSet_missS_strip`: missing a strip is an event.
* **`exists_missS_strip`**: a curve whose trace misses the real points of `[a, b]` misses a strip
  of radius `rad n` for some `n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N6_3StripMiss
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Interval

/-- The planar strip of a real interval. -/
theorem strip_eq (a b ε : ℝ) :
    Strip a b ε = pt '' ({z : ℂ | 0 ≤ z.im} ∩
      (fun q : ℝ × ℂ => (q.1 : ℂ) + q.2) '' (Icc a b ×ˢ closedBall (0 : ℂ) ε)) := by
  ext p
  constructor
  · rintro ⟨hp, hne, t, ht, hd⟩
    refine ⟨value p, ⟨?_, ⟨(t, value p - t), ⟨ht, ?_⟩, by simp⟩⟩, N17_2Chart.pt_value hne⟩
    · have h := N1_1.mem_closure_half (z := value p) (by rwa [N17_2Chart.pt_value hne])
      exact h
    · rw [mem_closedBall, dist_zero_right]
      exact hd
  · rintro ⟨z, ⟨hz, ⟨q, ⟨hq1, hq2⟩, rfl⟩⟩, rfl⟩
    refine ⟨N14_1.mem_closure_half_of_im hz, OnePoint.coe_ne_infty _, q.1, hq1, ?_⟩
    change ‖((q.1 : ℂ) + q.2) - q.1‖ ≤ ε
    rw [add_sub_cancel_left]
    rwa [mem_closedBall, dist_zero_right] at hq2

/-- **The closed strips are compact.** -/
theorem isCompact_strip (a b ε : ℝ) : IsCompact (Strip a b ε) := by
  rw [strip_eq]
  have hK : IsCompact ((fun q : ℝ × ℂ => (q.1 : ℂ) + q.2) '' (Icc a b ×ˢ closedBall (0 : ℂ) ε)) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 ε)).image (by fun_prop)
  have hC : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  exact (hK.inter_left hC).image OnePoint.continuous_coe

/-- **Missing a strip is an event.** -/
theorem measurableSet_missS_strip (a b ε : ℝ) : MeasurableSet (MissS (Strip a b ε)) :=
  N4_1.measurableSet_disjoint_trace (isCompact_strip a b ε)

/-- The strips decrease with the radius. -/
theorem strip_mono {a b ε ε' : ℝ} (h : ε ≤ ε') : Strip a b ε ⊆ Strip a b ε' := by
  rintro p ⟨hp, hne, t, ht, hd⟩
  exact ⟨hp, hne, t, ht, hd.trans h⟩

/-- **A trace missing the real interval misses a thin strip.** -/
theorem exists_missS_strip {c : Curve} {a b : ℝ}
    (hc : Disjoint c.trace (realPt '' Icc a b)) : ∃ n : ℕ, c ∈ MissS (Strip a b (N6_3.rad n)) := by
  by_contra hall
  simp only [not_exists] at hall
  have hne : ∀ n : ℕ, (c.trace ∩ Strip a b (N6_3.rad n)).Nonempty := by
    intro n
    have h := hall n
    simp only [MissS, mem_setOf_eq, Set.not_disjoint_iff] at h
    obtain ⟨p, hp1, hp2⟩ := h
    exact ⟨p, hp1, hp2⟩
  have hint : (c.trace ∩ ⋂ n : ℕ, Strip a b (N6_3.rad n)).Nonempty := by
    apply (N4_1.isCompact_trace c).inter_iInter_nonempty (fun n => Strip a b (N6_3.rad n))
      (fun n => (isCompact_strip a b _).isClosed)
    intro u
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n ∈ u, n ≤ m := ⟨u.sup id, fun n hn => Finset.le_sup (f := id) hn⟩
    obtain ⟨p, hp1, hp2⟩ := hne m
    refine ⟨p, hp1, mem_iInter₂.2 fun n hn => strip_mono (N6_3.rad_anti (hm n hn)) hp2⟩
  obtain ⟨p, hp1, hp2⟩ := hint
  have hpS : ∀ n : ℕ, p ∈ Strip a b (N6_3.rad n) := fun n => mem_iInter.1 hp2 n
  obtain ⟨hpc, hpne, -⟩ := hpS 0
  -- The distance from `value p` to the compact interval is below every radius.
  have hd : ∀ n : ℕ, ∃ t ∈ Icc a b, ‖value p - (t : ℂ)‖ ≤ N6_3.rad n := fun n => (hpS n).2.2
  have hcl : IsClosed ((fun t : ℝ => (t : ℂ)) '' Icc a b) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hmem : value p ∈ (fun t : ℝ => (t : ℂ)) '' Icc a b := by
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht, htd⟩ := hd n
    refine ⟨t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact htd.trans_lt (by simpa [N6_3.rad] using hn)
  obtain ⟨t, ht, hte⟩ := hmem
  have hpt : p = realPt t := by
    rw [← N17_2Chart.pt_value hpne, ← hte]
    rfl
  exact Set.disjoint_left.1 hc hp1 ⟨t, ht, hpt.symm⟩

end IGBlueprint.Lib.N6_3StripMiss
