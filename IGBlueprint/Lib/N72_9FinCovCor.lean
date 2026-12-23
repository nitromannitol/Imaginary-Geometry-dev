import IGBlueprint.Lib.N72_9FinCovLap

/-!
# Node 72.9, `CoverStep`: the banks on the axis, in the frame of the collision

`axis_rim`: the points of the two banks on the imaginary axis of the logarithmic coordinate are one closed turn `[e - 2π, e]` with `0 < e < 2π`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.ConeCollision (collisionTime raw)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision} {TT : WalkTests}

theorem ax_off (y : ℝ) : ax y ∉ half := fun h => by
  have := kv_re_lt h
  unfold ax at this
  rw [kv_kp] at this
  simp at this

theorem fill_sub (A : Region) : A ⊆ coverFill A := fun _ hz h => (connectedComponentIn_subset _ _ h) hz

theorem part_sub (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) : (c.part a b).trace ⊆ c.trace := by
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) (Icc 0 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hc
  rw [show (c.part a b).trace = _ from h.trace]
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨a + (b - a) * s, ⟨?_, ?_⟩, rfl⟩
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hs.2), mul_nonneg hb.1 hs.1]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 hb.2) hs.1]

/-- **The banks on the axis.** -/
theorem axis_rim (hr : d.record p x) (ho : d.OldLap TT p x) (hg : d.glued p x) (hc : p.c = crit p.K) (hS : Swept x.1 (collisionTime p x))
    (hA0 : (p.lift x).start = pole) (hAc : ContinuousOn coneProjection (p.lift x).trace) :
    ∃ e ∈ Ioo (0 : ℝ) fullTurn, ∀ y : ℝ, ax y ∈ (p.banks x).rim ↔ y ∈ Icc (e - fullTurn) e := by
  have h := lap_of hr ho hc
  obtain ⟨e0, e1, e2⟩ := h.ends
  obtain ⟨t, ht, t1, t2⟩ := h.time
  set X := (p.lift x).through {d.lap.start} with hX
  have x0 : X.start = pole := by rw [← t2, N60_4Fin.part_start]; exact hA0
  have x1 : X.finish = d.lap.start := by rw [← t2, N60_4Fin.part_finish]; exact t1
  have xA : X.trace ⊆ (p.lift x).trace := by rw [← t2]; exact N72_2Fin.part_trace subset_rfl ht
  have hold : ∀ s, (d.old s).trace ⊆ X.trace := fun s => (h.old.1.2.2.2.2.2.2.1 s).1
  have hs0 : ∀ s, (d.old s).start = d.lap.start := fun s => ((h.old.1.1 s).2.1).trans x1
  have htr : (d.old .right).trace = d.lap.trace ∪ d.remainder.trace := by rw [h.right]; exact N7_3Fin.trace_join h.rem.symm
  have lX : d.lap.trace ⊆ X.trace := (htr ▸ subset_union_left).trans (hold .right)
  have rX : d.remainder.trace ⊆ X.trace := (htr ▸ subset_union_right).trans (hold .right)
  have lf : d.lap.finish ∈ d.lap.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have ls : d.lap.start ∈ d.lap.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨θ, hθ⟩ := front_circle h.crit.1
  rw [← h.cut] at hS
  obtain ⟨e, he, k1, k2⟩ := lift_axis hS (hAc.mono xA) h.arc x0 (lX lf) (by rw [x1]; exact h.ne) (by rw [x1]; exact h.proj_ends) hθ (by rw [← hθ]; exact h.crit.2)
  -- the boundary of the chart over the circle
  have hclass : ∀ v y : ℝ, coneProjection (d.embed (realPt v)) = cpt y → cis y = cis θ := fun v y hv =>
    hS.touch y θ (h.near hv) (h.near (v := -1) (by rw [← e1]; exact hθ))
  have hin : ∀ v ∈ Ioo (-1 : ℝ) 0, ∀ y : ℝ, coneProjection (d.embed (realPt v)) ≠ cpt y := fun v hv y hy => by
    obtain ⟨n, hn⟩ := ax_of_proj hy
    have m1 : d.embed (realPt v) ∈ d.lap.trace := by rw [e2]; exact ⟨_, ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩, rfl⟩
    rw [hn] at m1
    have m2 := k2 _ (lX m1) (by rw [← hclass v y hy]; exact cis_eq_iff.2 ⟨n, rfl⟩)
    rw [← hn, x1] at m2
    exact m2.elim (h.inner hv).1 (h.inner hv).2
  have hlap : ∀ y : ℝ, ax y ∈ d.lap.trace → ax y = d.lap.start ∨ ax y = d.lap.finish := fun y hy => by
    rw [← x1]
    obtain ⟨_, ⟨v, hv, rfl⟩, ev⟩ := e2.subset hy
    exact k2 y (lX hy) (hclass v y (by rw [ev, proj_ax]))
  -- the walls
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ffut, -⟩, ⟨wf, wr, wl, wa, -, -, -, -, -, -, -, -, -, -, wv⟩, -⟩ := hr
  have wh : ∀ s, (d.walls s).trace ⊆ closure half := fun s => (wa s).2.2.1.trans ffut
  have wm : ∀ s, ((d.walls s).map d.embed).trace = d.embed '' (d.walls s).trace := fun s => N61_3Fin.map_trace (h.cont.mono (wh s))
  have wall : ∀ s, ∀ y : ℝ, ax y ∈ ((d.walls s).map d.embed).trace → ax y = d.lap.start := fun s y hy => by
    rw [wm s] at hy
    obtain ⟨_, ⟨u, hu, rfl⟩, eu⟩ := hy
    have hp : coneProjection (d.embed ((d.walls s).run u)) = cpt y := by rw [eu, proj_ax]
    rcases N5_2Fin.closure_half_cases' (wh s ⟨u, hu, rfl⟩) with h1 | h1 | ⟨v, h1⟩
    · exact absurd (h.upper ⟨_, h1, eu⟩) (ax_off y)
    · rw [h1, h.source] at eu; exact absurd eu.symm (kp_ne _)
    · have shift : ∀ j : ℤ, v - j ∈ Ioo (-1 : ℝ) 0 → False := fun j hj => hin _ hj y (by
        have := raw_shift (v - j) j
        rw [sub_add_cancel] at this
        rw [h.proj_real, ← this, ← h.proj_real, ← h1, hp])
      rcases hu.1.eq_or_lt with h2 | h2
      · have h3 : (d.walls s).run u = pole := by rw [← h2]; exact (wa s).1
        rw [h3] at h1; exact absurd h1.symm (OnePoint.coe_ne_infty _)
      rcases hu.2.eq_or_lt with h3 | h3
      · have h4 : (d.walls s).run u = (d.walls s).finish := by rw [h3]; rfl
        cases s with
        | left => rw [← eu, h4, wl, e0]
        | right =>
          rw [h4, wr] at h1
          have h5 : d.foot = v := Complex.ofReal_injective (OnePoint.coe_injective h1)
          exact (shift 0 (by rw [Int.cast_zero, sub_zero, ← h5]; exact wf)).elim
      · rcases wv s u ⟨h2, h3⟩ ⟨v, h1.symm⟩ with ⟨j, -, -, v', hv', e'⟩ | ⟨-, -, h4⟩
        · have h5 : v' = v := Complex.ofReal_injective (OnePoint.coe_injective (e'.trans h1))
          rw [h5] at hv'
          exact (shift j ⟨by push_cast; linarith [hv'.1], by push_cast; linarith [hv'.2, wf.2]⟩).elim
        · have h5 : d.reading s u = v := by unfold ConeCollision.reading; rw [h1]; exact Complex.ofReal_re v
          rw [h5] at h4
          rcases h4.1.eq_or_lt with h6 | h6
          · rw [← eu, h1, ← h6, e0]
          · exact (shift 1 ⟨by push_cast; linarith, by push_cast; linarith [h4.2, wf.2]⟩).elim
  -- the glued banks
  obtain ⟨-, -, g1, g2, g3, g4, g5, g6, -, -, -⟩ := hg
  obtain ⟨m1, m2⟩ := N17_2Step.firstTime_spec g6.1
  obtain ⟨m3, m4⟩ := N17_2Step.firstTime_spec lf
  set B := d.lap.between (d.embed (realPt d.foot)) d.lap.finish with hB
  have b0 : B.start = d.embed (realPt d.foot) := (N60_4Fin.part_start _ _ _).trans m2
  have b1 : B.finish = d.lap.finish := (N60_4Fin.part_finish _ _ _).trans m4
  have bX : B.trace ⊆ d.lap.trace := part_sub _ m1 m3
  have j1 : B.finish = d.remainder.start := b1.trans h.rem.symm
  have trR : (p.banks x .right).trace = ((d.walls .right).map d.embed).trace ∪ (B.trace ∪ d.remainder.trace) := by
    rw [g4, N7_3Fin.trace_join (g1.trans (by rw [N62_5Fin.start_join j1, b0])), N7_3Fin.trace_join j1]
  have trL : (p.banks x .left).trace = ((d.walls .left).map d.embed).trace ∪ (d.old .left).trace := by
    rw [g5, N7_3Fin.trace_join g3]
  refine ⟨e, he, fun y => (Iff.trans ⟨?_, ?_⟩ (k1 y))⟩
  · rintro (hy | hy)
    · rw [trL] at hy
      rcases hy with hy | hy
      · rw [wall _ y hy]; exact lX ls
      · exact hold _ hy
    · rw [trR] at hy
      rcases hy with hy | hy | hy
      · rw [wall _ y hy]; exact lX ls
      · exact lX (bX hy)
      · exact rX hy
  · intro hy
    have h1 : ax y ∈ d.old.closed := by rw [h.old.2.1]; exact fill_sub _ hy
    have mL : (d.old .left).trace ⊆ (p.banks x).rim := fun z hz => Or.inl (trL ▸ Or.inr hz)
    rcases h1 with h1 | h1 | h1
    · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
      exact absurd (h.old.2.2.2 C hC h2) (ax_off y)
    · exact mL h1
    · rw [htr] at h1
      rcases h1 with h1 | h1
      · rcases hlap y h1 with h2 | h2
        · rw [h2, ← hs0 .left]; exact mL ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        · rw [h2, ← b1]; exact Or.inr (trR ▸ Or.inr (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
      · exact Or.inr (trR ▸ Or.inr (Or.inr h1))

end IGBlueprint.Lib.N72_9FinCov
