import IGBlueprint.S30Observation
import IGBlueprint.Lib.N30_4Fin
import IGBlueprint.Lib.N30_4FinRel

/-!
# The printed continuation from a tip (Theorem 1.8): the germ at the tip

The line is continued from every tip which is off the other observed lines, also after earlier contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The tip of line `i` at time `s` is not on another observed line. Earlier
contacts are allowed. -/
def tipFree (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s : ℝ) : Prop :=
  Ray.live (around d.b.U (d.z i)) (r.γ x i) s ∧ r.advancing x i s ∧
    r.position x i s ∉ r.others x i

/-- The germ form of the continuation, as `SurveyRun.outgoing`, but only asking
that the line stays off the other lines on a short time interval after `s`. -/
def outgoingFree (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (s : ℝ) : Prop :=
  let V := around d.b.U (d.z i)
  let γ := (r.γ x i).addIndex (-r.origin x)
  let e := Ray.atClock V γ s
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart d.p s R
    let a := e.capField d.p s R (d.z i) (d.θ i) (r.field x)
    o.valid ∧ o.unforced ∧ o.calibration d.p.q d.p.b d.p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap d.p s R w + d.z i ∈ points (r.complement x)) ∧
    ∃ t > s, (∀ v ∈ Icc s t, tipFree r x i v) ∧
      let b := (Ray.atClock V γ t).inward s
      o.time b = (t-s).toNNReal ∧
      o.cut b = capGraph d.p.q (o.word,R,⟨hCap (2*R),a⟩)

omit [MeasurableSpace Ω] in
/-- The continuation at a tip off the other lines, from the continuation of one ray, for a regular sample. -/
theorem outgoingFree_of_reg {r : SurveyRun d m Ω} {x : Ω} (hp : d.p.good) (H : Reg r x) {i : Fin n} {s : ℝ}
    (hs : tipFree r x i s) (h : Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s) : outgoingFree r x i s := by
  obtain ⟨hl, ha, hfree⟩ := hs
  have h' := (starts_turn hp (disk_of_rg (H.rg i) hl) (-r.origin x)).2 h
  rw [← field_shift] at h'
  set V := around d.b.U (d.z i) with hV
  set e := Ray.atClock V ((r.γ x i).addIndex (-r.origin x)) s with he
  have hout : e.η s + d.z i ∉ r.others x i := hfree
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (H.closed_others i).isOpen_compl _ hout
  have hfar : ∀ w, ‖w - e.η s‖ < ε → w + d.z i ∉ r.others x i := fun w hw => by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
    exact hw
  unfold outgoingFree
  filter_upwards [h' ε hε] with j hj
  obtain ⟨h1, h2, h3, h4, t, ht, h5, h6, h7⟩ := hj
  refine ⟨h1, h2, h3, fun w hw => ?_, t, ht,
    fun v hv => ⟨h5.imp fun _ => hv.2.trans, ?_, hfar _ (h6 v hv)⟩, h7⟩
  · obtain ⟨h8, h9, h10⟩ := h4 w hw
    rw [H.points_complement]
    refine ⟨h8, fun h11 => ?_⟩
    obtain ⟨u, h11⟩ := mem_iUnion.1 h11
    by_cases hu : (r.s x u).label = i
    · obtain ⟨y, hy, hyw⟩ := own_sub H hl ha hu h11
      exact h9 ((add_right_cancel hyw : y = _) ▸ hy)
    · exact hfar _ h10 (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, h11⟩⟩)
  · exact fun u hu => (ha u hu).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans hv.1, h9⟩

/-- Continuation from a tip of a line which has not met another line yet. -/
theorem free_tip_germ (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) (ho : d.ordinary) : r.resumes P :=
  (IGBlueprint.Lib.N30_4Fin.n30_4 P r hr hc).2 ho

/-- The germ part of the goal: continuation from every tip which is off the other lines, also
after earlier contacts. -/
theorem free_tip_full (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
      outgoingFree r x i s := by
  have hfit := fit_of_legal hr hc
  have hSM := startsMeas d.p
  have hO := ownStops_of (IGBlueprint.Lib.N30_4FinOwR.ownRight d) (ownReads d)
    (ownGraph_of (IGBlueprint.Lib.N30_4FinOwG.planeCont d.p))
  have hC := Classical.epsilon_spec (capExists d.p.q ⟨hr.1.1.1, hr.1.2.1⟩)
  filter_upwards [ae_reg hfit, IGBlueprint.Lib.N30_4FinCur.starts_far hSM hO hC ho hfit.1 hfit.2.1,
    time_starts hC (IGBlueprint.Lib.N30_4FinCur.currentStarts_of hSM hO) ho hfit.1] with x H h1 h2
  intro i s hs hcase
  refine outgoingFree_of_reg hr.1.1 H hs ?_
  rcases hcase with hcur | ⟨q, rfl⟩
  · refine h1 i s hs.1 hcur ?_
    rw [(H.closed_others i).closure_eq]
    exact hs.2.2
  · exact h2 i q hs.1

end IGBlueprint.PrintedIV
