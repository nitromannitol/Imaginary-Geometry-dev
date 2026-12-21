import IGBlueprint.Lib.N42_1GenericHeights
import IGBlueprint.Lib.N42_1ConnectorProfile

/-! A finite actual connector has the boundary reading -2-v on its
new rear interval and the old height elsewhere. Redundant old labels
are handled by the finite-exception boundary extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set InteractingSLE
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1ConnectorHeights

open N42_1ConnectorRead N42_1ConnectorProfile N42_1RayProfile N42_1GenericHeights N42_1Angle

/-- If a nonzero coordinate changes sides under a translation, it lies
strictly inside the traversed open rear interval. -/
theorem rear_of_side_change {s t : Side} {r x : ℝ} (hr : 0≤r) (hx : x∈t.ray)
    (hxy : x+s.sign*r∉t.ray) (hn : x+s.sign*r≠0) :
    t=s.opp ∧ 0<r ∧ |x|<r ∧ x+s.sign*r∈uIcc 0 (s.sign*r) := by
  cases s <;> cases t <;> simp only [Side.ray,Side.sign,Side.opp,mem_setOf_eq,neg_mul,one_mul] at hx hxy hn ⊢
  · exfalso;linarith
  · have hpos : x<r := lt_of_le_of_ne (by linarith) (by intro h;apply hn;linarith)
    refine ⟨True.intro,by linarith,by rw [abs_of_pos hx];exact hpos,?_⟩
    rw [uIcc_of_ge (neg_nonpos.mpr hr)]
    exact ⟨by linarith,by linarith⟩
  · have hpos : -x<r := lt_of_le_of_ne (by linarith) (by intro h;apply hn;linarith)
    refine ⟨True.intro,by linarith,by rw [abs_of_neg (show x<0 by linarith)];exact hpos,?_⟩
    rw [uIcc_of_le hr]
    exact ⟨by linarith,by linarith⟩
  · exfalso;linarith

/-- The literal boundary readings at all new unmarked points outside the
translated finite list of old force labels. -/
theorem connector_readings {k θ : ℝ} (hk : flowing k) {c d : SwitchState}
    (hc : N42_1RayProfile.Profile c.toCursor) (hw : c.w.ordered) (hn : ¬(c.turn k θ).ready) (tie : Side)
    {r : ℝ} (hr : 0≤r)
    (hL : ENNReal.ofReal r≤Outward.lengthToVertex (c.turn k θ) (Outward.forward (c.turn k θ) tie))
    (hdw : d.w=(c.turn k θ).atNewRoot k ((Outward.forward (c.turn k θ) tie).sign*r))
    (hdchart : d.chart=c.chart∘translate ((Outward.forward (c.turn k θ) tie).sign*r:ℝ))
    (htrace : d.past.trace=c.past.trace∪(c.chart∘realPt) '' uIcc 0 ((Outward.forward (c.turn k θ) tie).sign*r)) :
    ReadingsOff k c d θ {x | x+(Outward.forward (c.turn k θ) tie).sign*r∈(c.turn k θ).marks} := by
  let w := c.turn k θ
  let s := Outward.forward w tie
  let y := s.sign*r
  have hord : w.ordered := turn_ordered hw _
  have hneword : d.w.ordered := by rw [hdw];exact N5_2.word_ordered _ _ _ _
  have hbad : w.cum s 0≤-2 := N42_1ForwardGeometry.selected_bad_side hord hn tie
  intro t x hx hxm hxB
  have hxy : x+y∉w.marks := hxB
  have hx0 : x≠0 := fun h=>hxm (by rw [h];exact mem_insert _ _)
  have hy0 : x+y≠0 := fun h=>hxy (by rw [h];exact mem_insert _ _)
  have hD : d.chart (realPt x)=c.chart (realPt (x+y)) := by
    rw [hdchart,Function.comp_apply]
    change c.chart (pt ((x:ℂ)+(y:ℂ)))=_
    rw [←Complex.ofReal_add]
    rfl
  by_cases hsame : x+y∈t.ray
  · refine Or.inr ⟨x+y,hsame,by rwa [←N42_1HeightInvariant.turn_marks_eq c k θ],hD,?_,?_⟩
    · have he := atNewRoot_heights hk.1 w x y hx0 hxy
      change (w.atNewRoot k y).heights k x=w.heights k (x+y) at he
      rw [←hdw,heights_side hneword k hx hxm,heights_side hord k hsame hxy] at he
      have hne : t.sign*lam k≠0 := mul_ne_zero (by cases t <;> simp [Side.sign])
        (InteractingSLE.Sec4.sleLambda_pos hk.1).ne'
      exact add_left_cancel (mul_left_cancel₀ hne he)
    · intro hPast
      rw [hD,htrace] at hPast
      rcases hPast with h|⟨v,hv,he⟩
      · exact h
      · by_contra hfree
        have hEq := free_fiber hc hsame hfree (show (v:ℂ)∈QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) he
        have hEq' := Complex.ofReal_injective hEq
        exact outside_of_same_side hx hsame (hEq' ▸ hv)
  · obtain ⟨ht,hr0,hlt,hInside⟩ := rear_of_side_change hr hx hsame hy0
    refine Or.inl ⟨by rw [hD,htrace];exact Or.inr ⟨x+y,hInside,rfl⟩,?_⟩
    rw [ht,hdw]
    rw [ht] at hx
    rw [hdw] at hxm
    rw [rear_cum_of_advance hk.1 hord s hr0 hx hlt hL hxm]
    linarith

end IGBlueprint.Lib.N42_1ConnectorHeights

#print axioms IGBlueprint.Lib.N42_1ConnectorHeights.rear_of_side_change
#print axioms IGBlueprint.Lib.N42_1ConnectorHeights.connector_readings
