import IGBlueprint.Lib.N64_2FinCut
import IGBlueprint.Lib.N47_2FinBan
import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N15_7FinGap

/-!
# Node 64.2: the frame of a boundary target

`toParent` maps the closed disc onto the closed half-plane (`par_cont`, `par_inj`, `par_image`). `cell_strip`: the chart of the cell.
`frameStep`: the step `FrameStep`. `lay_of`: the branch to the boundary target in the cell, as a `Lay`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Turn turn_id turn_target value_ne_zero Spin spin_target spin_exchange image_dth injOn_dth pole_cdisc Seen exists_seen first_run run_mem strip_after subset_fill)
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest)

local notation "I" => unitInterval

variable {d : TargetFrame} {C : Chamber} {D₀ : RoundCell} {u : ℂ}

theorem I_mem : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem turn_f (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : Turn d.f := by
  unfold TargetFrame.f
  split_ifs with h
  · exact turn_id
  · exact turn_target (value_ne_zero he h0 h)

theorem par_cont (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : Continuous d.toParent :=
  (turn_f he h0).cont.comp (N59_2Fin.continuous_diskToHalf _ I_mem)

theorem par_inj (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : InjOn d.toParent (closure disc) :=
  (turn_f he h0).inj.comp_injOn (injOn_dth I_mem)

theorem turn_cl {g : SphereMap} (h : Turn g) : g '' closure half = closure half := by
  refine Subset.antisymm ?_ ?_
  · refine h.cont.continuousOn.image_closure.trans ?_
    rw [h.image]
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image h.cont).isClosed
    conv_lhs => rw [← h.image]
    exact image_mono subset_closure

theorem par_image (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.toParent '' closure disc = closure half := by
  show (d.f ∘ diskToHalf Complex.I) '' _ = _
  rw [image_comp, image_dth I_mem, turn_cl (turn_f he h0)]

/-- The open disc goes onto the open half-plane. -/
theorem par_open (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.toParent '' disc = half := by
  show (d.f ∘ diskToHalf Complex.I) '' _ = _
  rw [image_comp]
  have h1 := N47_2Fin.bijOn_roundIn I_mem
  have h2 : diskToHalf Complex.I '' disc = half := by
    rw [← h1.image_eq, ← image_comp]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    exact (N47_2Fin.dth_roundIn I_mem (subset_closure hx)).2
  rw [h2, (turn_f he h0).image]

/-- The chart of the disc is conformal. -/
theorem par_diff (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) {z : ℂ} (hz : pt z ∈ disc) :
    d.toParent (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord d.toParent) z := by
  have h1 : d.toParent (pt z) ∈ half := par_open he h0 ▸ mem_image_of_mem _ hz
  refine ⟨fun e => N17_2Comp.pole_not_mem_half (e ▸ h1), ?_⟩
  have hO : IsOpen (pt ⁻¹' disc) := N47_2Fin.isRegion_disc.1.preimage OnePoint.continuous_coe
  have hD : ∀ w, pt w ∈ disc → ‖w‖ < 1 := fun w hw => by
    obtain ⟨y, hy, e⟩ := hw
    rw [← OnePoint.coe_injective e]; exact mem_ball_zero_iff.1 hy
  have hne : ∀ w, pt w ∈ disc → (1 : ℂ) - w ≠ 0 := fun w hw h => by
    have := hD w hw
    rw [← sub_eq_zero.1 h] at this; simp at this
  have e1 : ∀ w, pt w ∈ disc → diskToHalf Complex.I (pt w) = pt ((Complex.I - w * star Complex.I) / (1 - w)) := fun w hw =>
    ite_eq_right fun h => hne w hw (sub_eq_zero.2 h.symm)
  have d1 : DifferentiableAt ℂ (fun w : ℂ => (Complex.I - w * star Complex.I) / (1 - w)) z := by
    have := hne z hz
    fun_prop (disch := assumption)
  have hH : ∀ w, pt w ∈ disc → 0 < ((Complex.I - w * star Complex.I) / (1 - w)).im := fun w hw => by
    have h2 : diskToHalf Complex.I (pt w) ∈ half := by
      have h3 := (N47_2Fin.bijOn_roundIn I_mem).surjOn hw
      obtain ⟨y, hy, e⟩ := h3
      rw [← e, (N47_2Fin.dth_roundIn I_mem (subset_closure hy)).2]; exact hy
    rw [e1 w hw] at h2
    exact N4_5.mem_H_of_pt h2
  by_cases h : d.e = pole
  · have h2 : localCoord d.toParent =ᶠ[𝓝 z] fun w : ℂ => (Complex.I - w * star Complex.I) / (1 - w) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      show value (d.f (diskToHalf Complex.I (pt w))) = _
      rw [e1 w hw, TargetFrame.f, ite_eq_left h]; rfl
    exact d1.congr_of_eventuallyEq h2
  · have h3 : ∀ w, pt w ∈ disc → ((d.p : ℝ) : ℂ) + (Complex.I - w * star Complex.I) / (1 - w) ≠ 0 := fun w hw e => by
      have h4 := congrArg Complex.im e
      have h5 := hH w hw
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at h4
      exact h5.ne' h4
    have h2 : localCoord d.toParent =ᶠ[𝓝 z] fun w : ℂ => ((d.p : ℝ) : ℂ) * ((Complex.I - w * star Complex.I) / (1 - w)) /
        (((d.p : ℝ) : ℂ) + (Complex.I - w * star Complex.I) / (1 - w)) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      show value (d.f (diskToHalf Complex.I (pt w))) = _
      rw [e1 w hw, TargetFrame.f, ite_eq_right h]
      show value (targetMap _ (pt _)) = _
      rw [show targetMap d.p (pt ((Complex.I - w * star Complex.I) / (1 - w))) = pt _ from
        ite_eq_right fun h6 => h3 w hw (by rw [h6]; ring)]
      rfl
    exact (((d1.const_mul _).div (d1.const_add _) (h3 z hz)).congr_of_eventuallyEq h2)

/-- What is used of the band and of the cell around the target. -/
structure Frm (d : TargetFrame) (C : Chamber) (D₀ : RoundCell) : Prop where
  he : d.e ∈ frontier half
  h0 : d.e ≠ pt 0
  band : Banded d
  mem : C ∈ d.Z.disks
  strip : StripChart D₀.f C.U C.leave C.enter

namespace Frm

variable (h : Frm d C D₀)
include h

theorem opn : IsOpen C.U := h.strip.1.1.1.2.1.1

theorem closed_sub : d.Z.closed ⊆ closure disc := h.band.1.2.2.1

theorem disk_sub : C.U ⊆ d.Z.closed := fun _ hx => Or.inl (mem_iUnion₂.2 ⟨C, h.mem, hx⟩)

theorem isClosed : IsClosed d.Z.closed := h.band.1.1.2.2.2.2.2.2.2.2.2.2.1

theorem cl_sub : closure C.U ⊆ closure disc := (closure_minimal h.disk_sub h.isClosed).trans h.closed_sub

theorem y_sub : d.Y.trace ⊆ closure disc := fun _ hx => h.closed_sub (by rw [h.band.1.2.1]; exact subset_fill _ hx)

theorem sub_disc : C.U ⊆ disc := by
  have h1 : IsOpen disc := N47_2Fin.isRegion_disc.1
  have h2 : interior (closure disc) = disc := by
    refine Subset.antisymm (fun x hx => ?_) (interior_maximal subset_closure h1)
    induction x using OnePoint.rec with
    | infty => exact absurd (interior_subset hx) pole_cdisc
    | coe z =>
      have h3 : z ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
        refine mem_interior.2 ⟨pt ⁻¹' interior (closure disc), fun w hw => ?_, isOpen_interior.preimage OnePoint.continuous_coe, hx⟩
        exact mem_closedBall_zero_iff.2 (N47_2Fin.mem_cdisc.1 (interior_subset hw))
      rw [interior_closedBall _ one_ne_zero] at h3
      exact ⟨z, h3, rfl⟩
  rw [← h2]
  exact interior_maximal (subset_closure.trans h.cl_sub) h.opn

theorem frontier_sub : frontier d.Z.closed = d.Z.rim := h.band.1.1.2.2.2.2.2.2.2.2.2.2.2.2

/-- The rim does not meet the open cell. -/
theorem rim_off {x : Sph} (hx : x ∈ d.Z.rim) : x ∉ C.U := fun hU => by
  rw [← h.frontier_sub] at hx
  exact hx.2 (interior_maximal h.disk_sub h.opn hU)

theorem tiled : C.covered d.Y := (h.band.1.1.2.2.2.2.2.1.1 C h.mem).2

/-- **The branch is at the closed cell before the entrance only at the entrance.** -/
theorem enter_only {r : ℝ} (hr : r ∈ I) (hr' : r ≤ C.first d.Y) (hx : d.Y.run r ∈ closure C.U) : d.Y.run r = C.enter := by
  have hO := h.band.1.1
  obtain ⟨-, -, -, -, hdis, ⟨htil, hpri, -⟩, -, -, hvis, hin, -, -, -⟩ := hO
  have hcov := h.tiled
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcov
  have m1 := N4_1.firstTime_mem d.Y {C.enter}
  have m2 := N4_1.firstTime_mem d.Y {C.leave}
  have hle : C.first d.Y ≤ C.last d.Y := c3.le
  have piece : (C.piece d.Y).trace = d.Y.run '' Icc (C.first d.Y) (C.last d.Y) := N15_1.trace_part _ m1.1 hle m2.2
  -- a time in the interval, unless the point is in the open cell
  have key : ∀ x ∈ frontier C.U, ∃ t ∈ C.interval d.Y, t ∈ I ∧ d.Y.run t = x := fun x hx => by
    have := c5 hx
    rw [piece] at this
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, ⟨m1.1.trans ht.1, ht.2.trans m2.2⟩, e⟩
  have fin : r ∈ C.interval d.Y → d.Y.run r = C.enter := fun h1 => by
    have : r = C.first d.Y := le_antisymm hr' h1.1
    rw [this]; exact first_run c1
  by_cases hz : d.Y.run r ∈ d.Z.contacts
  · have hf : d.Y.run r ∈ frontier C.U := by
      rw [h.opn.frontier_eq]; exact ⟨hx, h.rim_off (Or.inl hz.1)⟩
    obtain ⟨t, ht, htI, e⟩ := key _ hf
    have h1 := hvis _ hz
    unfold Curve.visits at h1
    obtain ⟨t0, h2⟩ := encard_eq_one.1 h1
    have h3 : t ∈ d.Y.times (d.Y.run r) := ⟨htI, e⟩
    have h4 : r ∈ d.Y.times (d.Y.run r) := ⟨hr, rfl⟩
    rw [h2] at h3 h4
    rw [mem_singleton_iff.1 h3, ← mem_singleton_iff.1 h4] at ht
    exact fin ht
  · obtain ⟨C₁, ⟨h1, h2, h3⟩, -⟩ := hin _ ⟨run_mem _ hr, hz⟩
    by_cases hC : C₁ = C
    · subst hC; exact fin (h3 ⟨hr, rfl⟩)
    · exfalso
      have hdj := hdis _ h1 _ h.mem hC
      have hf : d.Y.run r ∈ frontier C.U := by
        rw [h.opn.frontier_eq]
        refine ⟨hx, fun hU => ?_⟩
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h2 _ h.opn hU
        exact disjoint_left.1 hdj hy' hy
      obtain ⟨t, ht, htI, e⟩ := key _ hf
      have ht1 := h3 ⟨htI, e⟩
      obtain ⟨-, b1, b2, b3, -, -⟩ := htil _ h1
      have hct := h1
      rcases hpri _ h1 _ h.mem hC with h4 | h4
      · have h5 : t = C₁.last d.Y := le_antisymm ht1.2 (h4.trans ht.1)
        refine hz ?_
        rw [← e, h5, show d.Y.run (C₁.last d.Y) = C₁.leave from first_run b2]
        exact h1.2.1
      · have h5 : t = C₁.first d.Y := le_antisymm (ht.2.trans h4) ht1.1
        refine hz ?_
        rw [← e, h5, show d.Y.run (C₁.first d.Y) = C₁.enter from first_run b1]
        exact h1.1

/-- **The chart of the cell in the half-plane.** -/
theorem cell_strip : StripChart (d.toCell D₀) (d.toParent '' C.U) (d.toParent C.enter) (d.toParent C.leave) := by
  have h1 : StripChart (D₀.f ∘ exchange) C.U C.enter C.leave := N15_7Fin.chart_exchange h.strip
  exact strip_after h1 (fun e => pole_cdisc (h.cl_sub (subset_closure e))) (par_cont h.he h.h0).continuousOn ((par_inj h.he h.h0).mono h.cl_sub)
    fun z hz => par_diff h.he h.h0 (h.sub_disc hz)

theorem cell_zero : d.toCell D₀ (pt 0) = d.toParent C.enter := h.cell_strip.1.2.1
theorem cell_pole : d.toCell D₀ pole = d.toParent C.leave := h.cell_strip.1.2.2

theorem x_eq : ∃ σ, Seen d.Y (X d) d.toParent σ := by
  rw [← h.band.2]
  exact exists_seen (par_cont h.he h.h0).continuousOn ((par_inj h.he h.h0).mono h.y_sub)

theorem lead_finish : (entered d C).finish = d.toParent C.enter := by
  obtain ⟨σ, hσ⟩ := h.x_eq
  have h1 : d.toParent C.enter ∈ (X d).trace := by rw [hσ.trace]; exact mem_image_of_mem _ h.tiled.1
  exact (N31_6.finish_part _ _ _).trans (first_run h1)

theorem target (hu : ∃ z, pt z ∈ C.U ∧ d.toParent (pt z) = pt u) :
    d.relative D₀ u ∈ H ∧ d.toCell D₀ (pt (d.relative D₀ u)) = pt u := by
  obtain ⟨z, hz, e⟩ := hu
  have h1 := h.cell_strip
  have h2 : pt u ∈ d.toCell D₀ '' half := by
    rw [h1.1.1.1.2.2.1.image_eq]; exact ⟨_, hz, e⟩
  obtain ⟨y, hy, e2⟩ := h2
  have h3 := N14_1.inverseOn_spec (f := d.toCell D₀) (K := half) (y := pt u) ⟨y, hy, e2⟩
  have h4 : pt (d.relative D₀ u) = InverseOn (d.toCell D₀) half (pt u) := by
    show pt (value _) = _
    exact N47_2Fin.pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ h3.1)
  exact ⟨N4_5.mem_H_of_pt (h4 ▸ h3.1), by rw [h4]; exact h3.2⟩

end Frm

end IGBlueprint.Lib.N64_2Fin
