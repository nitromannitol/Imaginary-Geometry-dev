import IGBlueprint.Lib.N34_4PinchEnd
import IGBlueprint.Lib.N34_3_ChordClear
import IGBlueprint.Lib.N34_4WallGerm
import IGBlueprint.Lib.N34_3_StripChart
/-!
# Node 34.4, `wall_step`: a boundary point of a room away from its two ends lies on a wall
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- A finite boundary point of the room of a valid lens, other than the entry and the exit,
lies on one of the two banks of its chart. -/
theorem contact_bank {l : Lens} (hv : l.valid) {v : ℂ} (h1 : v ∈ closure (points l.dom))
    (h2 : v ∉ points l.dom) (hen : packed v ≠ l.entry) (hex : packed v ≠ l.exit) :
    packed v ∈ bank l.chart .right ∨ packed v ∈ bank l.chart .left := by
  have hcont : Continuous packed := by
    have h : packed = fun w => pt (N29_5.dia w) := funext N29_5.packed_eq
    rw [h]
    exact OnePoint.continuous_coe.comp N29_5.continuous_dia
  have hroom : packed v ∈ closure l.room :=
    image_closure_subset_closure_image hcont (mem_image_of_mem _ h1)
  obtain ⟨x, hx, hxv⟩ := hv.2.2.2.1.surjOn hroom
  have hxH : x ∉ half := fun h => by
    obtain ⟨u, hu, huv⟩ := hv.2.1 h
    rw [hxv] at huv
    exact h2 (N34_3.packed_injective huv ▸ hu)
  have hxp : x ≠ pole := fun h => hex (by rw [← hxv, h]; rfl)
  obtain ⟨r, rfl⟩ := N34_3.real_of_mem_closure_half hx hxp hxH
  have hr : r ≠ 0 := fun h => hen (by rw [← hxv, h]; rfl)
  rcases lt_or_gt_of_ne hr with hr | hr
  · refine Or.inr ⟨_, ⟨r, ?_, rfl⟩, hxv⟩
    show (0:ℝ) < Side.left.sign * r
    have : Side.left.sign = -1 := rfl
    rw [this]; linarith
  · refine Or.inl ⟨_, ⟨r, ?_, rfl⟩, hxv⟩
    show (0:ℝ) < Side.right.sign * r
    have : Side.right.sign = 1 := rfl
    rw [this]; linarith

/-- **The walls of two lenses with the same chart.** At a boundary point of the room away from
its ends, the wall of the first lens through the point is, near it, an increasing
reparametrization of the wall of the same side of the second lens. -/
theorem contact_germ {a c a' c' : Passage} (ha : N34_3.ProperLine a) (hc : N34_3.ProperLine c)
    (ha' : N34_3.ProperLine a') (hc' : N34_3.ProperLine c') {l l' : Lens} (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) (hw' : l'.walls a'.packedLine c'.packedLine)
    (hch : EqOn l.chart l'.chart (closure half)) {v : ℂ}
    (h1 : v ∈ closure (points l.dom)) (h2 : v ∉ points l.dom)
    (hen : packed v ≠ l.entry) (hex : packed v ≠ l.exit) :
    (∃ s, a.pos s = v ∧ ∃ τ : ℝ ≃o ℝ, ∃ ε > 0, ∀ r, |r - s| < ε → a'.pos (τ r) = a.pos r) ∨
    (∃ s, c.pos s = v ∧ ∃ τ : ℝ ≃o ℝ, ∃ ε > 0, ∀ r, |r - s| < ε → c'.pos (τ r) = c.pos r) := by
  have h0 : pt 0 ∈ closure half := N34_3.strip_zero_mem_closure
  have hp : pole ∈ closure half := N34_3.strip_pole_mem_closure
  have hen' : l'.entry = l.entry := (hch h0).symm
  have hex' : l'.exit = l.exit := (hch hp).symm
  have hne : l.entry ≠ l.exit := fun e =>
    OnePoint.coe_ne_infty (0:ℂ) (hv.2.2.2.1.injOn h0 hp e)
  have hsub : ∀ s : Side, s.physicalRay ⊆ closure half := by
    rintro s _ ⟨r, -, rfl⟩
    have h : (r:ℂ) ∈ closure H := by
      show (r:ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)
  have hbank : ∀ s : Side, bank l'.chart s = bank l.chart s := fun s =>
    (image_congr fun x hx => (hch (hsub s hx)).symm)
  have key : ∀ {b b' : Passage}, N34_3.ProperLine b → N34_3.ProperLine b' →
      b.packedLine.precedes l.entry l.exit → b'.packedLine.precedes l'.entry l'.exit →
      ∀ s : Side, (b.packedLine.between l.entry l.exit).openTrace = bank l.chart s →
      (b'.packedLine.between l'.entry l'.exit).openTrace = bank l'.chart s →
      packed v ∈ bank l.chart s →
      ∃ s, b.pos s = v ∧ ∃ τ : ℝ ≃o ℝ, ∃ ε > 0, ∀ r, |r - s| < ε → b'.pos (τ r) = b.pos r := by
    intro b b' hb hb' hpb hpb' s he he' hm
    rw [hen', hex'] at hpb' he'
    rw [hbank] at he'
    rw [← he] at hm
    obtain ⟨t, ht⟩ := between_openTrace_subset hb hpb hm
    obtain ⟨τ, ε, hε, h⟩ := wall_germ hb hb' hpb hpb' hne (he.trans he'.symm) (ht ▸ hm)
    exact ⟨t, ht, τ, ε, hε, h⟩
  rcases contact_bank hv h1 h2 hen hex with hm | hm
  · exact Or.inl (key ha ha' hw.1 hw'.1 .right hw.2.2.1 hw'.2.2.1 hm)
  · exact Or.inr (key hc hc' hw.2.1 hw'.2.1 .left hw.2.2.2 hw'.2.2.2 hm)

end IGBlueprint.Lib.N34_4
