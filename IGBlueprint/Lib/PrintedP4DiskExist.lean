import IGBlueprint.Lib.PrintedP4DiskUnique

/-! IG IV Theorem 1.8, last sentence, interior starts: the line itself is a flow line of the
conditional field from its tip, and every such flow line is the same curve up to the first
contact. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- Putting the ray of line `i` back changes nothing in the sample `x`. -/
theorem withRay_self_at (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) :
    (withRay r i (r.γ x i)).γ x = r.γ x :=
  Function.update_eq_self i (r.γ x)

theorem complement_self (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) :
    (withRay r i (r.γ x i)).complement x = r.complement x := by
  show Schedule.outside d.b.U d.z ((withRay r i (r.γ x i)).γ x) (r.s x)
    = Schedule.outside d.b.U d.z (r.γ x) (r.s x)
  rw [withRay_self_at]

theorem origin_self (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) :
    (withRay r i (r.γ x i)).origin x = r.origin x := by
  show Request.origin d.b.U d.z ((withRay r i (r.γ x i)).γ x) (List.ofFn (r.s x))
    = Request.origin d.b.U d.z (r.γ x) (List.ofFn (r.s x))
  rw [withRay_self_at]

theorem field_self (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) :
    (withRay r i (r.γ x i)).field x = r.field x := by
  show shift (r.h x) (-((withRay r i (r.γ x i)).origin x : ℝ)*d.p.r)
    = shift (r.h x) (-(r.origin x : ℝ)*d.p.r)
  rw [origin_self]

theorem tipFree_self (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (v : ℝ) :
    tipFree (withRay r i (r.γ x i)) x i v = tipFree r x i v := by
  unfold tipFree SurveyRun.advancing SurveyRun.position SurveyRun.others
  rw [withRay_self_at]
  rfl

/-- **The line itself is a flow line from its tip.** -/
theorem line_flows (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P) (hc : r.compact P)
    (ho : d.ordinary) :
    ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → r.current x i s →
      ∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → FlowFromTip r x i s t (r.γ x i) := by
  filter_upwards [free_tip_print P r hl hc ho, N30_4Fin.ae_reg (N30_4Fin.fit_of_legal hl hc)]
    with x hx H
  intro i s hs hcur t hst hfree
  have e := withRay_self_at r x i
  obtain ⟨hstart, hgoes⟩ := hx i s hs (Or.inl hcur)
  refine
    { lt := hst
      regular := H.rg i
      past := fun v _ => rfl
      domain := complement_self r x i
      field := field_self r x i
      free := fun v hv => (tipFree_self r x i v).symm ▸ hfree v hv
      start := ?_
      goes := ?_ }
  · simp only [outgoingFree, complement_self, field_self, origin_self, tipFree_self, e]
    exact hstart
  · intro v hsv hvt
    have := hgoes v hsv fun w hw => hfree w ⟨hw.1, hw.2.trans hvt.le⟩
    simp only [followsNear, SurveyRun.position, SurveyRun.others, complement_self, field_self, origin_self,
      tipFree_self, e] at this ⊢
    exact this

/-- **The last sentence of Theorem 1.8, interior starts.** At the current tip of a line, off the
other lines: the line itself is a flow line of the conditional field from the tip, and every such
flow line is the same curve as the line up to the first contact of either. -/
def LastSentenceInterior : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → r.compact P → d.ordinary →
    ∀ᵐ x ∂P, ∀ i s, tipFree r x i s → r.current x i s →
      let V := around d.b.U (d.z i)
      (∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → FlowFromTip r x i s t (r.γ x i)) ∧
      ∀ (Y : Ray) (t t₁ : ℝ), FlowFromTip r x i s t Y → s < t₁ →
        (∀ v ∈ Icc s t₁, tipFree r x i v) →
        SameUpTo (fun u => (Ray.atClock V (r.γ x i) u).portion s u)
          (fun u => (Ray.atClock V Y u).portion s u) s t₁ t

theorem lastSentenceInterior : LastSentenceInterior := by
  intro n m Ω _ d P r hl hc ho
  filter_upwards [line_flows P r hl hc ho, flows_agree P r hl ho] with x h1 h2
  intro i s hs hcur
  refine ⟨h1 i s hs hcur, fun Y t t₁ hY ht₁ hfree => ?_⟩
  exact h2 i s t t₁ Y (r.γ x i) hY (h1 i s hs hcur t₁ ht₁ hfree)

end IGBlueprint.PrintedIV
