import IGBlueprint.Lib.PrintedP18DoubleFromWhole
import IGBlueprint.Lib.PrintedP18TouchWhole
import IGBlueprint.Lib.PrintedP18Small

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: part (b) in every background

The line itself satisfies `FlowFromTouch` from its tip, wherever the tip lies
(`ae_flowFromTouch`), so `InteriorDoubleOnly` holds (`interiorDoubleOnly`).

* `touch`: at every live time the line is read in a small travel disk, whether the point lies on
  another line or not (`ae_followsSmall`).
* `heights`: near the tip the line has points in the domain which is left. A small travel disk there
  shows the same piece of the line twice.
* `start`: a tip off the other lines is the case of `free_tip_whole`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- To put the line itself in its place changes nothing in `followsPast`. -/
theorem followsPast_self {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s v : ℝ}
    (h : followsPast r x i s v) : followsPast (withRay r i (r.γ x i)) x i s v := by
  have e := withRay_self_at r x i
  simp only [followsPast, pastOff, SurveyRun.advancing, SurveyRun.position, SurveyRun.others,
    field_self, e] at h ⊢
  exact h

/-- To put the line itself in its place changes nothing in `outgoingFree`. -/
theorem outgoingFree_self {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s : ℝ}
    (h : outgoingFree r x i s) : outgoingFree (withRay r i (r.γ x i)) x i s := by
  have e := withRay_self_at r x i
  simp only [outgoingFree, tipFree_self, origin_self, field_self, complement_self, e] at h ⊢
  exact h

omit [MeasurableSpace Ω] in
/-- **Touching points included**: the line is read in a small travel disk at every time. -/
theorem followsPast_of_small {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s t v : ℝ}
    (hadv : r.advancing x i s)
    (hfree : ∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
      r.position x i v ∉ pastOff r x i s)
    (h : followsSmall r x i univ s v t) : followsPast r x i s v := by
  obtain ⟨D, w, a, b, c, c', h1, h2, h3, h4, -, h5, h6, sa, av, vb, bt, hI, h7⟩ := h
  refine ⟨D, w, a, b, c, c', h1, h2, h3, h4, h5, h6, sa, av, vb, fun u hu => ?_, h7⟩
  have su : s ≤ u := sa.le.trans hu.1
  exact ⟨(hI u hu).1, fun j hj => (hadv j hj).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans su, h9⟩,
    (hfree u ⟨su, hu.2.trans bt.le⟩).2, (hI u hu).2⟩

omit [MeasurableSpace Ω] in
/-- **The same piece twice**: a small disk in the domain which is left, near the tip. -/
theorem sharesReading_line {r : SurveyRun d m Ω} {x : Ω} {i : Fin n} {s t : ℝ} (hst : s < t)
    (hF : Fine (around d.b.U (d.z i)) (r.γ x i))
    (hlive : ∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v)
    (hdense : ∀ a b, s ≤ a → a < b → b ≤ t →
      ∃ v ∈ Ioo a b, r.position x i v ∈ points (r.complement x))
    (hsmall : ∀ (v t' : ℝ) (G : Set ℂ), s < v → v < t' →
      Ray.live (around d.b.U (d.z i)) (r.γ x i) v → G ∈ 𝓝 (r.position x i v) →
      followsSmall r x i G s v t') :
    SharesReading r x i s (r.γ x i) := by
  intro ε hε
  have hs := hlive s ⟨le_rfl, hst.le⟩
  have hcont : ContinuousAt (runRay r x i).pos s := localArc_cont (hF.isPath.arc s hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  obtain ⟨v, hv, hvr⟩ := hdense s (min t (s + min ε δ)) le_rfl
    (lt_min hst (by linarith [lt_min hε hδ])) (min_le_left _ _)
  have vt : v < t := hv.2.trans_le (min_le_left _ _)
  have v1 : v < s + min ε δ := hv.2.trans_le (min_le_right _ _)
  have v2 := min_le_left ε δ
  have v3 := min_le_right ε δ
  have hvl := hlive v ⟨hv.1.le, vt.le⟩
  have hvb : r.position x i v ∈ Metric.ball (r.position x i s) ε := by
    rw [← runRay_pos hF hvl, ← runRay_pos hF hs]
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1]
  obtain ⟨D, w, a, b, c, c', h1, h2, h3, h4, hG, h5, h6, sa, av, vb, bt, hI, hc, hcc, hc', e⟩ :=
    hsmall v (s + ε) (points (r.complement x) ∩ Metric.ball (r.position x i s) ε) hv.1
      (by linarith) hvl (((r.complement x).isOpen.inter Metric.isOpen_ball).mem_nhds ⟨hvr, hvb⟩)
  exact ⟨D, w, a, b, a, b, c, c', c, c', h1, h2, h3, h4, hG, h5, h6, sa, av.trans vb, bt, sa,
    av.trans vb, bt, hI, hI, hc, hcc, hc', hc, hcc, hc', e, e⟩

/-- **The line itself satisfies `FlowFromTouch`** from its tip, almost surely. -/
theorem ae_flowFromTouch (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P)
    (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ (i : Fin n) (s : ℝ), r.current x i s → ∀ t, s < t →
      (∀ v ∈ Icc s t, Ray.live (around d.b.U (d.z i)) (r.γ x i) v ∧
        r.position x i v ∉ pastOff r x i s) →
      FlowFromTouch r x i s t (r.γ x i) := by
  have hf := hl.1.2.2.2
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around d.b.U (d.z i)) (r.γ x i) := ae_all_iff.2 fun i =>
    ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hl.1.1 hl.1.2.1 hf.1 (hf.2.2.2.1 i)
  filter_upwards [ae_rel_of_legal P r hl, hfine, free_tip_whole P r hl ho,
    ae_flowFromDouble P r hl ho, ae_followsSmall P r hl ho] with x H hF hgo hdouble hsmall
  intro i s hcur t hst hfree
  exact
    { toFlowFromDouble := hdouble i s hcur t hst hfree
      heights := sharesReading_line hst (hF i) (fun v hv => (hfree v hv).1)
        (fun a b => dense_complement H (hF i) hcur.1 hfree)
        fun v t' G h1 h2 => hsmall i s v t' G h1 h2
      touch := fun v hsv hvt => followsPast_self (followsPast_of_small hcur.1 hfree
        (hsmall i s v t univ hsv hvt (hfree v ⟨hsv.le, hvt.le⟩).1 univ_mem))
      start := fun hoff => outgoingFree_self
        (hgo i s ⟨(hfree s ⟨le_rfl, hst.le⟩).1, hcur.1, hoff⟩ (Or.inl hcur)).1 }

/-- **Part (b) in every background.** -/
theorem interiorDoubleOnly : InteriorDoubleOnly :=
  interiorDoubleOnly_of_touch fun _ _ _ _ _ P r hl ho => ae_flowFromTouch P r hl ho

end IGBlueprint.PrintedIV.P18
