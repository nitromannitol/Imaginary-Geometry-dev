import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N29_7Branches

/-! Node 34.3, card 05: translating and dilating a calibrated lens. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint IGBlueprint.Lib.N29_7

theorem logSecants_deck (I : Set ℝ) (v : ℝ → ℂ) (g : ℤ) :
    logSecants I (fun t => deck g (v t)) = logSecants I v := by
  have e : ∀ s t : ℝ, deck g (v t) - deck g (v s) = v t - v s := fun s t => by
    simp only [deck]; ring
  unfold logSecants liftedSecants
  simp only [e]

/-- The translated lens is calibrated on the translated walls. -/
theorem shiftLens_calibrated (a c a' c' : Passage) (g : ℤ) (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos))
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (haI : a'.I = a.I) (haa : a'.arg = a.arg) (hcI : c'.I = c.I) (hca : c'.arg = c.arg)
    (l : Lens) (h : l.incident a c) (hcal : l.calibrated a c) :
    (shiftLens g l).calibrated a' c' := by
  obtain ⟨he, hx⟩ := entry_exit ha hc hd h.1 h.2.2
  have hb := (walls_iff_banks ha hc he hx).1 h.2.2
  have key : ∀ (w w' : Passage) (e : Side), (∀ t, w'.pos t = deck g (w.pos t)) → w'.I = w.I →
      w'.arg = w.arg → packed '' range w.pos = bank l.chart e → l.agrees w e →
      (shiftLens g l).agrees w' e := by
    intro w w' e ew hI harg hbank hag s hs t ht hst x hxr y hyr hxs hyt
    have read : ∀ (u : ℝ), u ∈ e.ray → ∀ r : ℝ,
        (shiftLens g l).liftMap u = w'.pos r → l.liftMap u = w.pos r := by
      intro u hu r hur
      have hm : l.chart (realPt u) ∈ bank l.chart e :=
        mem_image_of_mem _ (mem_image_of_mem _ hu)
      rw [← hbank] at hm
      obtain ⟨q, ⟨r', rfl⟩, hq⟩ := hm
      have hq' : l.chart (pt (u:ℂ)) = packed (w.pos r') := hq.symm
      have h1 : l.liftMap u = w.pos r' := by
        show unpack (l.chart (pt (u:ℂ))) = _
        rw [hq', unpack_packed]
      have h2 : (shiftLens g l).liftMap u = deck g (w.pos r') := by
        show unpack (turnHomeo g (l.chart (pt (u:ℂ)))) = _
        rw [hq', turnHomeo_packed, unpack_packed]
      rw [h2, ew] at hur
      have h3 := congrArg (deck (-g)) hur
      rw [deck_neg_deck, deck_neg_deck] at h3
      rw [h1, h3]
    rw [harg]
    exact hag s (hI ▸ hs) t (hI ▸ ht) hst x hxr y hyr (read x hxr s hxs) (read y hyr t hyt)
  exact ⟨key a a' .right ea haI haa hb.1 hcal.1, key c c' .left ec hcI hca hb.2 hcal.2⟩

/-- A calibrated incident lens moves with its walls by whole turns. -/
theorem shift_calibrated (a c a' c' : Passage) (g : ℤ) (ha : ProperLine a) (hc : ProperLine c)
    (hd : Disjoint (range a.pos) (range c.pos))
    (ea : ∀ t, a'.pos t = deck g (a.pos t)) (ec : ∀ t, c'.pos t = deck g (c.pos t))
    (haI : a'.I = a.I) (haa : a'.arg = a.arg) (hcI : c'.I = c.I) (hca : c'.arg = c.arg)
    (l : Lens) (h : l.incident a c) (hcal : l.calibrated a c) :
    ∃ l' : Lens, l'.incident a' c' ∧ l'.calibrated a' c' :=
  ⟨shiftLens g l, shiftLens_incident l a c a' c' g ha hc hd ea ec h,
    shiftLens_calibrated a c a' c' g ha hc hd ea ec haI haa hcI hca l h hcal⟩

/-- A dilation of the half plane gives the listed normalization. -/
theorem scaled_calibrated (a c : Passage) (l : Lens) (h : l.incident a c)
    (hcal : l.calibrated a c) :
    ∃ l' : Lens, l'.incident a c ∧ l'.calibrated a c ∧ l'.scaled := by
  obtain ⟨κ, hκ, hs⟩ := exists_scale h.1
  refine ⟨rescaled l κ 0, incident_rescaled h hκ 0 (by simp), ?_, hs 0⟩
  have key : ∀ (w : Passage) (e : Side), l.agrees w e → (rescaled l κ 0).agrees w e := by
    intro w e hag s hs' t ht hst x hx y hy hxs hyt
    have hray : ∀ u ∈ e.ray, κ * u ∈ e.ray := fun u (hu : 0 < e.sign * u) => by
      show 0 < e.sign * (κ * u)
      rw [mul_left_comm]
      exact mul_pos hκ hu
    have hmap : ∀ u : ℝ, (rescaled l κ 0).liftMap u = l.liftMap ((κ * u : ℝ) : ℂ) := fun u => by
      show unpack (l.chart (dilate κ (pt (u:ℂ)))) = unpack (l.chart (pt ((κ * u : ℝ) : ℂ)))
      rw [Complex.ofReal_mul]
      rfl
    have h1 := hag s hs' t ht hst (κ * x) (hray x hx) (κ * y) (hray y hy)
      ((hmap x).symm.trans hxs) ((hmap y).symm.trans hyt)
    show w.arg s t = l.turn ((κ:ℂ) * x) ((κ:ℂ) * y) + 0 + e.select π 0
    rw [add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact h1
  exact ⟨key a .right hcal.1, key c .left hcal.2⟩

end IGBlueprint.Lib.N34_3
