import IGBlueprint.Lib.N27_4_GateSlots
import IGBlueprint.Lib.N27_4_JointVisible
import IGBlueprint.Lib.N27_4_RefCut
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_SlotTest
import IGBlueprint.Lib.N27_4_WallMeas

/-! The tests of both slots at a gate (Node 27.4, card 205). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

structure RefCut.Tests {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (G : Set HField) (L R : HField → Curve) {δ : ℝ} (p : CorridorNestSpec g δ) where
  X : Fld p.nx.toNest.middle.inside → Curve
  Y : Fld p.ny.toNest.middle.inside → Curve
  E : Set HField
  D : Set HField
  mx : Measurable X
  my : Measurable Y
  ax : (N4_6.idLaunch (g.steps.word k g.x g.α)).agreement p.nx.toNest k X
  ay : (N4_6.idLaunch (g.steps.word k g.y g.β)).agreement p.ny.toNest k Y
  lx : (g.steps.law.map (restrictField p.obsWin)).map (slotField p.obsWin p.nx.toNest g.x g.α k) =
    openingLaw k p.nx.toNest (N4_6.idLaunch (g.steps.word k g.x g.α))
  ly : (g.steps.law.map (restrictField p.obsWin)).map (slotField p.obsWin p.ny.toNest g.y g.β k) =
    openingLaw k p.ny.toNest (N4_6.idLaunch (g.steps.word k g.y g.β))
  psi : Measurable (gateSlots k p X Y)
  gate : GateGraph k g p (gateSlots k p X Y)
  ex : SlotTest G E p.nx.toNest δ
    (fun h => cutTransition (e.select (z.B h) (z.A h)) (e.select z.t z.s) (z.f h) g.x)
    (X ∘ slotField p.obsWin p.nx.toNest g.x g.α k ∘ refVisible k e g p z.f z.angle)
    (e.select R L)
  ey : SlotTest G D p.ny.toNest δ
    (fun h => cutTransition (e.select (z.A h) (z.B h)) (e.select z.s z.t) (z.f h) g.y)
    (Y ∘ slotField p.obsWin p.ny.toNest g.y g.β k ∘ refVisible k e g p z.f z.angle)
    (e.select L R)

theorem RefCut.tests {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {δ : ℝ} (p : CorridorNestSpec g δ) :
    Nonempty (z.Tests G L R p) := by
  obtain ⟨X, Y, mX, mY, aX, aY, lX, lY, hpsi, hgate⟩ := gate_slots hk hg.1 p
  obtain ⟨hf, -, hvis, -⟩ := joint_visible p hc.measA hc.measB hc.meas
    (fun h hh => (hc.good h hh).1) (fun h hh => (hc.good h hh).2.1) (ordered_select hg) z.s z.t
    (fun h hh => (hc.good h hh).2.2.2.1)
  have hfG : ∀ w ∈ H, Measurable fun h : G => z.f h.val w := fun w hw => by
    have h2 : (fun h : G => z.f h.val w) =
        (G.indicator fun h => z.f h w) ∘ (Subtype.val : G → HField) :=
      funext fun h => (Set.indicator_of_mem h.2 fun x => z.f x w).symm
    rw [h2]
    exact (hf w hw).comp measurable_subtype_coe
  have hvis' : Measurable fun h : G => refVisible k e g p z.f z.angle h.val := hvis
  have hW : p.obsWin ≤ hWin := p.obsWin_sub_H
  have sx : (fun w : ℂ => w + (g.x : ℂ)) '' points p.nx.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_x
  have sy : (fun w : ℂ => w + (g.y : ℂ)) '' points p.ny.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_y
  have hTA : ∀ x : ℝ, ∀ w ∈ H, Measurable fun h : G =>
      cutTransition (z.A h.val) z.s (z.f h.val) x w := fun x =>
    measurable_cutTransition (hc.measA.comp measurable_subtype_coe)
      (fun h : G => (hc.good h.1 h.2).1) hfG (fun h : G => (z.view hg hc h.2).left) x
  have hTB : ∀ x : ℝ, ∀ w ∈ H, Measurable fun h : G =>
      cutTransition (z.B h.val) z.t (z.f h.val) x w := fun x =>
    measurable_cutTransition (hc.measB.comp measurable_subtype_coe)
      (fun h : G => (hc.good h.1 h.2).2.1) hfG (fun h : G => (z.view hg hc h.2).right) x
  have hE : ∃ E, SlotTest G E p.nx.toNest δ
      (fun h => cutTransition (e.select (z.B h) (z.A h)) (e.select z.t z.s) (z.f h) g.x)
      (X ∘ slotField p.obsWin p.nx.toNest g.x g.α k ∘ refVisible k e g p z.f z.angle)
      (e.select R L) := by
    refine slot_test hc.meas p.nx.toNest_valid δ ?_
      (mX.comp ((slot_field p.nx.toNest_valid hW g.x g.α k sx).1.comp hvis')) ?_
    · intro w hw
      cases e
      · simpa only [sel_left] using hTB g.x w hw
      · simpa only [sel_right] using hTA g.x w hw
    · cases e
      · simpa only [sel_left] using hc.measR
      · simpa only [sel_right] using hc.measL
  have hD : ∃ D, SlotTest G D p.ny.toNest δ
      (fun h => cutTransition (e.select (z.A h) (z.B h)) (e.select z.s z.t) (z.f h) g.y)
      (Y ∘ slotField p.obsWin p.ny.toNest g.y g.β k ∘ refVisible k e g p z.f z.angle)
      (e.select L R) := by
    refine slot_test hc.meas p.ny.toNest_valid δ ?_
      (mY.comp ((slot_field p.ny.toNest_valid hW g.y g.β k sy).1.comp hvis')) ?_
    · intro w hw
      cases e
      · simpa only [sel_left] using hTA g.y w hw
      · simpa only [sel_right] using hTB g.y w hw
    · cases e
      · simpa only [sel_left] using hc.measL
      · simpa only [sel_right] using hc.measR
  obtain ⟨E, hE⟩ := hE
  obtain ⟨D, hD⟩ := hD
  exact ⟨⟨X, Y, E, D, mX, mY, aX, aY, lX, lY, hpsi, hgate, hE, hD⟩⟩

end IGBlueprint.Lib.N27_4
