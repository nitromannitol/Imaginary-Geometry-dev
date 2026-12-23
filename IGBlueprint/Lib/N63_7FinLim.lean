import IGBlueprint.Lib.N63_7FinStp
import IGBlueprint.Lib.N60_1FinScrMeas

/-!
# Node 63.7: curves which agree up to the exit from large half-disks

`lim_eq`: two curves in the closed half-plane which visit the pole only at the end are equal if their parts up to the exit from the half-disk of radius
`R` agree for arbitrarily large `R`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Rm)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {X Y : Curve} {R : ℝ}

/-- The part up to the exit is read off from the stopped curve. -/
theorem unstop (hR : 0 < R) (hX : X.trace ⊆ closure half) (hs : X.start ∈ (Ea R).room Ob) :
    ((Ea R).stop Ob X).map (Ea R).place = X.through (closure half \ (Ea R).room Ob) := by
  have r := rm_a hR
  rw [Rm.stop_eq hX, N17_2Chart.map_map r.img_compact (L := EndChart.base 2) N63_6Fin.base_compact (r.through_sub hX hs) r.inv_cont ?_ r.cts]
  · refine (N17_2Chart.map_congr (g := id) (r.through_sub hX hs) ?_).trans (N33_1Fin.map_id_curve _)
    rintro _ ⟨x, hx, rfl⟩
    show (Ea R).place ((Ea R).inv ((Ea R).place x)) = _
    rw [r.inv_place hx]; rfl
  · rintro _ ⟨x, hx, rfl⟩
    rw [r.inv_place hx]; exact hx

/-- **The exit times tend to the end.** -/
theorem exit_lim (hX : X.trace ⊆ closure half) (h : ∀ t ∈ Icc (0:ℝ) 1, X.run t = pole → t = 1) :
    Tendsto (fun R => X.firstTime (closure half \ (Ea R).room Ob)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : IsCompact (X.run '' Icc 0 (1 - ε)) := isCompact_Icc.image_of_continuousOn (N17_2Window.continuous_run X).continuousOn
  have h2 : pole ∉ X.run '' (Icc 0 (1 - ε)) := by
    rintro ⟨t, ht, he⟩
    have := h t ⟨ht.1, by linarith [ht.2]⟩ he
    linarith [ht.2]
  obtain ⟨M, hM⟩ := N60_1Fin.ball_of_compact h1 h2
  refine ⟨max (M + 1) 1, fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  have hτ := N4_1.firstTime_mem X (closure half \ (Ea R).room Ob)
  rw [Real.dist_eq, abs_sub_lt_iff]
  refine ⟨by linarith [hτ.2], ?_⟩
  by_contra hn
  push Not at hn
  set τ := X.firstTime (closure half \ (Ea R).room Ob) with hτ'
  have h4 : X.run τ ∈ closure half \ (Ea R).room Ob :=
    (first_or (rm_a hR0).closed).elim (fun h5 => by rw [← hτ'] at h5; linarith) id
  obtain ⟨z, hz, he⟩ := hM ⟨τ, ⟨hτ.1, by linarith⟩, rfl⟩
  refine h4.2 ((room_a hR0).2 ⟨z, he.symm, ?_, ?_⟩)
  · have h5 := h4.1
    rw [← he] at h5
    exact N47_2Fin.mem_chalf.1 h5
  · have h5 := mem_closedBall_zero_iff.1 hz
    have h6 := (le_max_left (M + 1 : ℝ) 1).trans hR
    linarith

/-- **Curves with the same parts up to the exits are equal.** -/
theorem lim_eq (hX : X.trace ⊆ closure half) (hY : Y.trace ⊆ closure half) (h : ∀ t ∈ Icc (0:ℝ) 1, X.run t = pole → t = 1)
    (h' : ∀ t ∈ Icc (0:ℝ) 1, Y.run t = pole → t = 1) {z z' : ℂ} (hz : X.start = pt z) (hz' : Y.start = pt z') (hz0 : 0 ≤ z.im) (hz0' : 0 ≤ z'.im)
    (hR : ∃ᶠ R in atTop, (Ea R).stop Ob X = (Ea R).stop Ob Y) : X = Y := by
  have t1 := N47_3Fin.tendsto_parts X (tendsto_const_nhds (x := (0:ℝ))) (exit_lim hX h)
  have t2 := N47_3Fin.tendsto_parts Y (tendsto_const_nhds (x := (0:ℝ))) (exit_lim hY h')
  have hf : ∃ᶠ R in atTop, X.part 0 (X.firstTime (closure half \ (Ea R).room Ob)) = Y.part 0 (Y.firstTime (closure half \ (Ea R).room Ob)) := by
    refine (hR.and_eventually (eventually_gt_atTop (max (max ‖z‖ ‖z'‖) 0))).mono fun R hR => ?_
    have hR0 : 0 < R := (le_max_right _ _).trans_lt hR.2
    have e1 := unstop hR0 hX (by rw [hz]; exact (room_a hR0).2 ⟨z, rfl, hz0, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hR.2⟩)
    have e2 := unstop hR0 hY (by rw [hz']; exact (room_a hR0).2 ⟨z', rfl, hz0', ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hR.2⟩)
    rw [hR.1] at e1
    exact e1.symm.trans e2
  have h3 := tendsto_nhds_unique_of_frequently_eq t1 t2 hf
  rwa [N1_1.part_zero_one, N1_1.part_zero_one] at h3

end IGBlueprint.Lib.N63_7Fin
