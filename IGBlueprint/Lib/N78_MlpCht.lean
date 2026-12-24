import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N78_TrlFinLft

/-!
# Node 78.1, `LensPairStep`: a scaled lens with a given domain has one chart

`chart_same`: two scaled lenses of the gap between a line and its translate which have the same domain have the same
chart on `closure half`. `traversal_same`: they have the same traversals.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mlp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.SeedM

theorem translate_zero (a : Passage) : a.translate 0 = a := by
  show ({a with pos := deck 0 ∘ a.pos} : Passage) = a
  have : deck 0 ∘ a.pos = a.pos := deck_zero_comp _
  rw [this]

/-- The exponential map is injective on the gap of a line and its translate. -/
theorem exp_inj {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) :
    InjOn Complex.exp (a.gapRegion (a.translate 1)) := by
  have h0 := (h.2.2 0).2.2.2.2
  rw [translate_zero, zero_add] at h0
  exact h0.2.2.2.1.injOn

/-- Ends and banks of a lens are known from its domain. -/
theorem ends_same {a c : Passage} (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos)
    {l l' : Lens} (hl : l.incident a c) (hl' : l'.incident a c) (hdom : points l.dom = points l'.dom) :
    l.entry = l'.entry ∧ l.exit = l'.exit := by
  obtain ⟨s0, s1, t0, t1, hC, hen, hex, hr⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hc hac hl
  obtain ⟨s0', s1', t0', t1', hC', hen', hex', hr'⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hc hac hl'
  have hrr : l.room = l'.room := by
    show packed '' points l.dom = packed '' points l'.dom
    rw [hdom]
  have hj : InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s0 s1 t0 t1) =
      InteractingSLE.WangWu.jordanIn (loop a.pos c.pos s0' s1' t0' t1') :=
    (image_injective.2 fun _ _ e => OnePoint.coe_injective e) (hr.symm.trans (hrr.trans hr'))
  have m0 : s0 ∈ Icc s0' s1' :=
    hC'.mem_times ha ha hc (Below.refl _) hac hC'.s0I hC'.s1I hC'.slt rfl rfl hC.s0I
      (hj ▸ hC.loop_closure ha hc hC.open_mem)
  have m1 : s1 ∈ Icc s0' s1' :=
    hC'.mem_times ha ha hc (Below.refl _) hac hC'.s0I hC'.s1I hC'.slt rfl rfl hC.s1I
      (hj ▸ hC.loop_closure ha hc hC.close_mem)
  obtain ⟨e0, e1, -, -⟩ := hC.eq_of_overlap hc hC' (m0.1.trans_lt hC.slt) (hC.slt.trans_le m1.2)
  exact ⟨by rw [hen, hen', e0], by rw [hex, hex', e1]⟩

/-- **A scaled lens with a given domain has one chart.** -/
theorem chart_same {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) {l l' : Lens}
    (hl : l.incident a (a.translate 1)) (hl' : l'.incident a (a.translate 1)) (hs : l.scaled) (hs' : l'.scaled)
    (hd : l.dom = l'.dom) : EqOn l.chart l'.chart (closure half) := by
  have hc := core_of_ordered h
  have hdom : points l.dom = points l'.dom := by rw [hd]
  obtain ⟨h0, h1⟩ := ends_same (c := a.translate 1) hc.lf (proper_deck hc.lf 1) (hc.lo.trans hc.hi) hl hl' hdom
  have hR : bank l.chart .right = bank l'.chart .right :=
    hl.2.2.2.2.1.symm.trans (by rw [h0, h1]; exact hl'.2.2.2.2.1)
  have hL : bank l.chart .left = bank l'.chart .left :=
    hl.2.2.2.2.2.symm.trans (by rw [h0, h1]; exact hl'.2.2.2.2.2)
  have hph : l.physical = l'.physical := by
    show Complex.exp '' points l.dom = Complex.exp '' points l'.dom
    rw [hdom]
  obtain ⟨u, hu, nu, eu⟩ := hs
  obtain ⟨u', hu', nu', eu'⟩ := hs'
  have hsub : points l'.dom ⊆ a.gapRegion (a.translate 1) := by
    obtain ⟨z, -, hU⟩ := hl'.2.1
    rw [hU]; exact connectedComponentIn_subset _ _
  have m : l.liftMap u ∈ points l'.dom := hdom ▸ (liftMap_diff hl.1).2.2.1 hu
  have m' : l'.liftMap u' ∈ points l'.dom := (liftMap_diff hl'.1).2.2.1 hu'
  have e : Complex.exp (l.liftMap u) = Complex.exp (l'.liftMap u') := by
    have e1 : l.project u = l'.project u' := by rw [eu, eu', hph]
    exact e1
  exact SeedM.chart_eq hl.1 hl'.1 hdom h0 h1 hR hL hu hu' nu nu' (exp_inj h (hsub m) (hsub m') e)

theorem traversal_same {l l' : Lens} (h : EqOn l.chart l'.chart (closure half))
    (h0 : l.entry = l'.entry) (h1 : l.exit = l'.exit) (q : Curve) : l.traversal q = l'.traversal q := by
  have e : InverseOn l.chart (closure half) = InverseOn l'.chart (closure half) := by
    funext y
    unfold InverseOn
    congr 1
    funext z
    exact propext ⟨fun ⟨hz, he⟩ => ⟨hz, (h hz) ▸ he⟩, fun ⟨hz, he⟩ => ⟨hz, (h hz).symm ▸ he⟩⟩
  unfold Lens.traversal
  rw [e, h0, h1]

end IGBlueprint.Lib.N78_Mlp
