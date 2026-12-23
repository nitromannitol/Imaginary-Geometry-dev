import IGBlueprint.Lib.N67_2FinOut
import IGBlueprint.Lib.N49_4FinDet
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 67.2: the chord and the radial path

`c` is the chord, `t` the birth time of the cell of `u`, `c.part 0 t` the radial path up to its fusion time `T`. A past of `c` before `t` is a past of the
radial path before `T` (`past_time`), and then the region of `u` touches the pole (`reach_of`). `early`: a point of a cell which is born before the cell of `u`
has a lift in the fill of the lifted path. `late`: a point of a cell which is born later has none.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_3Fin (toH toD toH_toD toD_toH toH_mem toH_mem_half toD_mem_D continuous_toH comp_toH cut_strict cut_trace)
open IGBlueprint.Lib.N51_1Fin (toH_zero)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj strict_part trace_past Cut atPoint_sub)
open IGBlueprint.Lib.N36_2Fin (Past Sv)
open IGBlueprint.Lib.N49_4Fin (Chd)
open IGBlueprint.Lib.N57_2Fin (liftC)

variable {u : ℂ} {r : Radial} {c : Curve} {t τ : ℝ} {T s : ℝ≥0} {V : Set Sph}

theorem toH_one (u : ℂ) : toH u 1 = pole := N47_2Fin.dth_one

theorem trace_disc (hw : Whole r) (s : ℝ≥0) : ∀ z ∈ r.trace s, ‖z‖ ≤ 1 := fun _ hz => N47_2Fin.trace_norm hw s hz

/-- A set of the disc whose image touches the pole touches `1`. -/
theorem one_cl (hu : u ∈ H) {N : Set ℂ} (hN : N ⊆ D) (h : pole ∈ closure (toH u '' N)) : (1 : ℂ) ∈ closure N := by
  have h1 : closure N ⊆ closedBall 0 1 := closure_minimal (hN.trans ball_subset_closedBall) isClosed_closedBall
  have hK : IsCompact (closure N) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure h1
  obtain ⟨w, hw, e⟩ := closure_minimal (image_mono subset_closure) (hK.image (continuous_toH hu)).isClosed h
  have h2 := toD_toH hu (mem_closedBall_zero_iff.1 (h1 hw))
  rw [e, ← toH_one u, toD_toH hu (by simp)] at h2
  rwa [h2]

/-- A region of the disc which touches `1` has an image which touches the pole. -/
theorem pole_cl' (hu : u ∈ H) {N : Set ℂ} (h : (1 : ℂ) ∈ closure N) : pole ∈ closure (toH u '' N) := by
  rw [← toH_one u]; exact image_closure_subset_closure_image (continuous_toH hu) ⟨1, h, rfl⟩

/-- The component of a point, in the disc and in the half-plane. -/
theorem comp_tr (hw : Whole r) (hu : u ∈ H) (s : ℝ≥0) {x : Sph} (hx : x ∈ half) (hxn : x ∉ toH u '' r.trace s) :
    toD u x ∈ D \ r.trace s ∧
      toH u '' connectedComponentIn (D \ r.trace s) (toD u x) = connectedComponentIn (half \ toH u '' r.trace s) x := by
  have h1 : toD u x ∈ D \ r.trace s := ⟨toD_mem_D hu hx, fun h => hxn ⟨_, h, toH_toD hu (subset_closure hx)⟩⟩
  refine ⟨h1, ?_⟩
  rw [comp_toH hu (trace_disc hw s) h1, toH_toD hu (subset_closure hx)]

/-- What is used of the chord and of the radial path to `u`. -/
structure Cho (u : ℂ) (r : Radial) (T : ℝ≥0) (c : Curve) (t : ℝ) : Prop where
  whole : Whole r
  gen : AllGen r.W
  start : r.W 0 = 2 * u.arg
  mem : u ∈ H
  time : 0 < T
  chd : Chd c
  tI : t ∈ Ico (0 : ℝ) 1
  cut : Cut c (c.part 0 t) u
  past : c.part 0 t = (r.arc T).map (diskToHalf u)

namespace Cho

variable (h : Cho u r T c t)
include h

theorem trace_eq : (c.part 0 t).trace = toH u '' r.trace T := by rw [h.past]; exact cut_trace h.whole h.mem T

/-- **A past of the chord before the cut** is a past of the radial path before the fusion. -/
theorem past_time (hτ : τ ∈ Ico 0 t) : ∃ s < T, Past c τ = toH u '' r.trace s := by
  have h0 : 0 < t := hτ.1.trans_lt hτ.2
  have h1 : τ / t ∈ Ico (0:ℝ) 1 := ⟨div_nonneg hτ.1 h0.le, (div_lt_one h0).2 hτ.2⟩
  have h2 := strict_part h.cut.len h1
  rw [N1_1.part_part c ⟨h.tI.1, h.tI.2.le⟩ ⟨h1.1, h1.2.le⟩, mul_div_cancel₀ _ h0.ne', h.past] at h2
  obtain ⟨s, hs, e⟩ := cut_strict h.whole h.mem h.time h2
  rw [trace_past c ⟨hτ.1, (hτ.2.trans h.tI.2).le⟩] at e
  exact ⟨s, hs, e⟩

theorem tI' : t ∈ Icc (0 : ℝ) 1 := ⟨h.tI.1, h.tI.2.le⟩

theorem born : c.born ((c.part 0 t).atPoint u) t := h.chd.born h.tI h.cut

/-- The region of the target is the cell. -/
theorem dom_cell : toH u '' r.dom T = (c.part 0 t).atPoint u := by
  show N64_8Fin.Dm u r T = connectedComponentIn (half \ (c.part 0 t).trace) (pt u)
  rw [N64_8Fin.dom_eq h.whole h.mem, h.trace_eq]

/-- Before the cut the region of the target touches the closing. -/
theorem reach_of (hτ : τ ∈ Ico 0 t) (e : Past c τ = toH u '' r.trace s) : ∃ ε ∈ Ioo (0 : ℝ) 1, Reach r s ε := by
  have h1 : τ < 1 := hτ.2.trans h.tI.2
  have h2 : pt u ∈ Sv (Past c τ) pole := by
    have := h.born.2.2.2.2.2 τ hτ h.cut.mem
    rwa [N49_4Fin.surv_eq c ⟨hτ.1, h1.le⟩] at this
  have hpo := h.chd.pole_off h1
  have h3 : pole ∈ closure (connectedComponentIn (half \ Past c τ) (pt u)) := by
    unfold Sv activeRegion at h2
    rw [ite_eq_right hpo] at h2
    exact h2.2
  rw [e, ← N64_8Fin.dom_eq h.whole h.mem] at h3
  have h4 := one_cl h.mem ((dom_sub h.whole s).trans sdiff_subset) h3
  have h5 : (1 : ℂ) ∉ r.trace s := fun h' => hpo (by rw [e]; exact ⟨1, h', toH_one u⟩)
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 (N64_8Fin.trace_closed h.whole s).isClosed.isOpen_compl 1 h5
  refine ⟨min δ (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, by positivity,
    disjoint_left.2 fun z hz => hd (ball_subset_ball (min_le_left _ _) hz), ?_⟩
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.1 h4 (min δ (1 / 2)) (by positivity)
  exact ⟨p, by rwa [mem_ball, dist_comm], hp⟩

/-- **A cell which is born before the cell of `u`** has lifts in the fill. -/
theorem early (hb : c.born V τ) (hτ : τ < t) {ζ : Sph} (hζ : ζ ∈ V) :
    ∃ x, x ≠ pt 0 ∧ coverIn u x = ζ ∧ x ∈ coverFill (liftC r).trace := by
  have hτ' : τ ∈ Ico 0 t := ⟨hb.1.1.le, hτ⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hb.1.1.le, hb.1.2.le⟩
  obtain ⟨s, hs, e⟩ := h.past_time hτ'
  obtain ⟨ε, -, hR⟩ := h.reach_of hτ' e
  have hVc : IsComp (half \ toH u '' r.trace s) V := by
    have h1 := hb.2.2.1
    rw [← e, ← trace_past c hτI]; exact h1
  obtain ⟨y, hy, rfl⟩ := hVc
  have hζ' := connectedComponentIn_subset _ _ hζ
  obtain ⟨c1, c2⟩ := comp_tr h.whole h.mem s hζ'.1 hζ'.2
  rw [← connectedComponentIn_eq hζ] at c2
  have hζH : toH u (toD u ζ) = ζ := toH_toD h.mem (subset_closure hζ'.1)
  have hnd : toD u ζ ∉ r.dom s := fun h1 => by
    have h2 : ζ ∈ toH u '' r.dom s := ⟨_, h1, hζH⟩
    have h3 : toH u '' r.dom s = connectedComponentIn (half \ toH u '' r.trace s) (pt u) := N64_8Fin.dom_eq h.whole h.mem s
    rw [h3] at h2
    have h4 : pole ∈ closure (toH u '' r.dom s) := pole_cl' h.mem (Metric.mem_closure_iff.2 fun δ hδ => by
      obtain ⟨ε', -, hR'⟩ := h.reach_of hτ' e
      have h5 : (1 : ℂ) ∈ closure (r.dom s) := by
        have hpo := h.chd.pole_off (hb.1.2)
        have h2 : pt u ∈ Sv (Past c τ) pole := by
          have := h.born.2.2.2.2.2 τ hτ' h.cut.mem
          rwa [N49_4Fin.surv_eq c hτI] at this
        unfold Sv activeRegion at h2
        rw [ite_eq_right hpo] at h2
        have h3' := h2.2
        rw [e, ← N64_8Fin.dom_eq h.whole h.mem] at h3'
        exact one_cl h.mem ((dom_sub h.whole s).trans sdiff_subset) h3'
      exact Metric.mem_closure_iff.1 h5 δ hδ)
    refine hb.2.2.2.1 ?_
    rw [connectedComponentIn_eq hζ, ← connectedComponentIn_eq h2, ← h3]; exact h4
  obtain ⟨x, x1, x2, x3⟩ := enclosed h.whole h.gen h.mem h.start hR c1 hnd fun z hz => by
    have hN : IsOpen (connectedComponentIn (D \ r.trace s) (toD u ζ)) :=
      (isOpen_ball.sdiff (N64_8Fin.trace_closed h.whole s).isClosed).connectedComponentIn
    have h1 : ‖z‖ ≤ 1 := by
      have := closure_minimal ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans ball_subset_closedBall)) isClosed_closedBall
        (frontier_subset_closure hz)
      exact mem_closedBall_zero_iff.1 this
    have h2 : toH u z ∈ frontier (connectedComponentIn (half \ toH u '' r.trace s) y) := by
      rw [(show IsOpen (connectedComponentIn (half \ toH u '' r.trace s) y) from
        (N17_2Far.isOpen_half.sdiff (N64_8Fin.past_closed h.whole h.mem s)).connectedComponentIn).frontier_eq, ← c2]
      refine ⟨image_closure_subset_closure_image (continuous_toH h.mem) ⟨z, frontier_subset_closure hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, e'⟩
      rw [toH_inj h.mem e'] at hw
      rw [hN.frontier_eq] at hz
      exact hz.2 hw
    have h3 := hb.2.2.2.2.1 h2
    rw [trace_past c hτI, e] at h3
    obtain ⟨w, hw, e'⟩ := h3
    rwa [toH_inj h.mem e'] at hw
  exact ⟨x, x1, by show diskToHalf u (coverDisk u x) = ζ; rw [x2]; exact hζH, x3⟩

/-- **A cell which is born after the cell of `u`** has no lift in the fill. -/
theorem late (hb : c.born V τ) (hτ : t < τ) {ζ : Sph} (hζ : ζ ∈ V) {x : Sph} (hx : x ∈ half) (hxζ : coverIn u x = ζ) :
    x ∉ coverFill (liftC r).trace := by
  have hsv := hb.2.2.2.2.2 t ⟨h.tI.1, hτ⟩ hζ
  have hpo := h.chd.pole_off h.tI.2
  rw [N49_4Fin.surv_eq c h.tI'] at hsv
  have e : Past c t = toH u '' r.trace T := by rw [← trace_past c h.tI']; exact h.trace_eq
  unfold Sv activeRegion at hsv
  rw [ite_eq_right hpo, e] at hsv
  obtain ⟨⟨hζh, hζn⟩, hζp⟩ := hsv
  obtain ⟨c1, c2⟩ := comp_tr h.whole h.mem T hζh hζn
  rw [← c2] at hζp
  have h1 := one_cl h.mem ((connectedComponentIn_subset _ _).trans sdiff_subset) hζp
  have h2 : (1 : ℂ) ∉ closure (r.dom T) := fun h' => by
    have := pole_cl' h.mem h'
    rw [h.dom_cell] at this
    exact h.chd.pole_cut h.tI h.cut this
  have h3 : (1 : ℂ) ∉ r.trace T := fun h' => hpo (by rw [e]; exact ⟨1, h', toH_one u⟩)
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 ((N64_8Fin.trace_closed h.whole T).isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl) 1 ⟨h3, h2⟩
  have hx0 : x ≠ pt 0 := fun h' => by
    rw [h', ← N7_3Fin.realPt_zero] at hx; exact N7_3Fin.realPt_not_half 0 hx
  refine outside h.whole h.gen h.start (ε := min δ (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
    (disjoint_left.2 fun z hz => (hd (ball_subset_ball (min_le_left _ _) hz)).1)
    (disjoint_left.2 fun z hz hz' => (hd (ball_subset_ball (min_le_left _ _) hz)).2 (subset_closure hz')) c1 ?_ hx0 ?_
  · obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.1 h1 (min δ (1 / 2)) (by positivity)
    exact ⟨p, by rwa [mem_ball, dist_comm], hp⟩
  · obtain ⟨p, hp, e'⟩ := N57_2Fin.cov_disc u hx
    rw [← e', ← hxζ]
    show pt p = pt (toD u (diskToHalf u (coverDisk u x)))
    rw [← e']; exact congrArg pt (toD_toH h.mem (mem_ball_zero_iff.1 hp).le).symm

end Cho

end IGBlueprint.Lib.N67_2Fin
