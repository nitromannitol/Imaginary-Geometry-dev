import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1TurnField
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Outward

/-! The frozen boundary-height invariant follows from two geometric
readings: a surviving old point preserves its actual height/cumulative,
and a newly traversed bank has a nonnegative launch-angle reading. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set
open scoped Classical

namespace IGBlueprint.Lib.N42_1HeightInvariant

open N42_1Angle N42_1TurnField N42_1ConnectorRead

/-- The literal word turn adds the angle difference to the boundary height. -/
theorem turn_heights {k : ℝ} (hk : 0<k) (c : SwitchState) (θ x : ℝ) :
    (c.turn k θ).heights k x = c.w.heights k x + (θ-c.last)*chi k := by
  change (c.w.more (-((θ-c.last)*chi k/lam k)) ((θ-c.last)*chi k/lam k)).heights k x = _
  rw [N14_1.heights_more]
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have hδ : lam k*((θ-c.last)*chi k/lam k) = (θ-c.last)*chi k := by rw [mul_comm,div_mul_cancel₀ _ hl]
  split_ifs <;> simp [hδ] <;> ring

/-- A turn preserves the physical set of marked vertices. -/
theorem turn_marks_eq (c : SwitchState) (k θ : ℝ) : (c.turn k θ).marks=c.w.marks :=
  turn_marks _ _ _

/-- Two successive angle increments act additively on each cumulative. -/
theorem turn_cum_eq {c d : SwitchState} {k θ φ : ℝ} (hl : d.last=θ) {s : Side}
    {r r' : ℝ} (hr : 0≤r) (hr' : 0≤r') (hc : d.w.cum s r=(c.turn k θ).cum s r') :
    (d.turn k φ).cum s r=(c.turn k φ).cum s r' := by
  unfold SwitchState.turn at hc ⊢
  simp only [hl]
  rw [turn_cum _ _ _ _ hr,turn_cum _ _ _ _ hr']
  rw [turn_cum _ _ _ _ hr'] at hc
  rw [hc]
  ring

/-- A positive or negative nonzero real point belongs to the corresponding
side. This uses the frozen labelled side, not the physical image orientation. -/
theorem exists_side_ray {x : ℝ} (hx : x≠0) : ∃ s : Side, x∈s.ray := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
  · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩

/-- The geometric alternative supplied by a finite flow or connector.
The second alternative describes a surviving labelled point whose
physical image and launch-angle cumulative have both been retained. -/
def Readings (k : ℝ) (c d : SwitchState) (θ : ℝ) : Prop :=
  ∀ s x, x ∈ s.ray → x ∉ d.w.marks →
    (d.chart (realPt x) ∈ d.past.trace ∧ 0≤d.w.cum s |x|) ∨
    ∃ y, y∈s.ray ∧ y∉c.w.marks ∧ d.chart (realPt x)=c.chart (realPt y) ∧
      d.w.cum s |x|=(c.turn k θ).cum s |y| ∧
      (d.chart (realPt x) ∈ d.past.trace → c.chart (realPt y) ∈ c.past.trace)

/-- A finite update with the actual boundary readings preserves both
clauses of the frozen height invariant, for every later instruction. -/
theorem heights_after {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c d : Outward} {i : BoundaryTurn} (hi : i ∈ u) (hu : u.valid)
    (hc : N42_1Spec.heights c k b u) (hw : c.state.w.ordered) (hdw : d.state.w.ordered)
    (hl : d.state.last=i.θ) (hp : c.state.past.trace ⊆ d.state.past.trace)
    (hR : Readings k c.state d.state i.θ) : N42_1Spec.heights d k b u := by
  obtain ⟨hOld,hProtected⟩ := hc
  have hturn := turn_ordered hw ((i.θ-c.state.last)*chi k/lam k)
  refine ⟨?_,?_⟩
  · intro x hx y hy hxy hnot
    have hx0 : x≠0 := fun h => hx (by rw [h]; exact mem_insert _ _)
    obtain ⟨s,hs⟩ := exists_side_ray hx0
    rcases hR s x hs hx with ⟨htr,_⟩|⟨z,hz,hzm,hchart,hcum,hprior⟩
    · exact False.elim (hnot (hxy ▸ htr))
    · have hz' : z ∉ (c.state.turn k i.θ).marks := by rwa [turn_marks_eq]
      have hsame : d.state.w.heights k x=(c.state.turn k i.θ).heights k z := by
        rw [heights_side hdw k hs hx,heights_side hturn k hz hz',hcum]
      have hxy' : c.state.chart (realPt z)=realPt y := hchart.symm.trans hxy
      have hOld' := hOld z hzm y hy hxy' (fun ht=>hnot (hp ht))
      rw [hsame,turn_heights hk.1,hl]
      linarith
  · intro j hj s x hs hx htrace
    have hordered : (d.state.turn k j.θ).ordered := turn_ordered hdw _
    have hx' : x ∉ d.state.w.marks := by
      rw [←turn_marks_eq d.state k j.θ]
      exact fun h => hx (mem_sites_of_mem_marks hordered hs h)
    rcases hR s x hs hx' with ⟨_,hnew⟩|⟨z,hz,hzm,hchart,hcum,hprior⟩
    · have hangle := hu.2.2 j hj i hi
      have hangle' : |j.θ-d.state.last|≤π := by simpa [hl] using hangle
      exact protected_after_turn hk hangle' d.state.w s (abs_nonneg _) hnew
    · have htr := hprior htrace
      have hzsite : z ∉ (c.state.turn k j.θ).sites s := by
        intro h
        apply hzm
        rw [←turn_marks_eq c.state k j.θ]
        obtain ⟨m,hm⟩ := h
        have hh : ∃ i : Fin ((c.state.turn k j.θ).atSide s).length,
            ((c.state.turn k j.θ).atSide s).get i = (z,m) := List.mem_iff_get.1 hm
        obtain ⟨i,hi⟩ := hh
        unfold Word.marks InteractingSLE.forceJumpSet
        cases s with
        | left => exact Or.inr (Or.inl ⟨i,congrArg Prod.fst hi⟩)
        | right => exact Or.inr (Or.inr ⟨i,congrArg Prod.fst hi⟩)
      rw [turn_cum_eq hl (abs_nonneg _) (abs_nonneg _) hcum]
      exact hProtected j hj s z hz hzsite htr


end IGBlueprint.Lib.N42_1HeightInvariant

#print axioms IGBlueprint.Lib.N42_1HeightInvariant.heights_after
