import IGBlueprint.Lib.N71_3FinDefs

/-!
# Node 71.3: `LensStep`

A free time of the middle line before an early contact lies in a cell which closes before the contact. The boundary of the cell is on the two lines before the
contact, so the whole cell is far to the left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (Pr Mid)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il il_lt)
open IGBlueprint.Lib.N37_4Fin (arc_il il_I closed_before)
open IGBlueprint.Lib.N69_4Fin (low_part cage)
open InteractingSLE.WangWu (jordanIn)

/-- **`LensStep`.** -/
theorem lensStep : LensStep := by
  intro a c ϑ H M hcp hcon B R
  obtain ⟨Ra, hRa⟩ := (H.la.lo.eventually_lt_atBot (B - 1)).exists_forall_of_atBot
  obtain ⟨Rc, hRc⟩ := (H.lc.lo.eventually_lt_atBot (B - 1)).exists_forall_of_atBot
  obtain ⟨ba, hba⟩ := low_part H.la Ra
  obtain ⟨bc, hbc⟩ := low_part H.lc Rc
  obtain ⟨bk, hbk⟩ := low_part M.lk R
  obtain ⟨z, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hz⟩ := hcon (min bk (min ba bc))
  have q1 : s < Ra := hba s (by rw [hs]; exact hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have q2 : t < Rc := hbc t (by rw [ht]; exact hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have he : a.pos s = c.pos t := hs.trans ht.symm
  -- the middle line passes the contact
  obtain ⟨u, hu⟩ : ∃ u, ϑ u = a.pos s := mem_range_of_notMem M.lk (M.ak.down H.la s) (by rw [he]; exact M.kc.up H.lc t)
  have q3 : u < R := hbk u (by rw [hu, hs]; exact hz.trans_le (min_le_left _ _))
  obtain ⟨r, hr, n1, n2⟩ := M.fr (u - 1) u (by linarith)
  have hG : ϑ r ∈ Gap a.pos c.pos := by
    constructor
    · by_contra h; exact n1 (mem_range_of_notMem H.la h (M.ak.up M.lk r))
    · by_contra h; exact n2 (mem_range_of_notMem H.lc (M.kc.down M.lk r) h)
  obtain ⟨j, hj, hd⟩ := N40_4Fin.exists_incident H.la H.lc H.h1 H.h2 (z := ϑ r) hG
  have hrj : ϑ r ∈ points j.dom := by rw [hd]; exact mem_connectedComponentIn hG
  have hK := hcp _ hj.2.1
  refine ⟨j, hj, hK, ?_, r, hr.2.trans q3, hrj⟩
  obtain ⟨s₀, s₁, t₀, t₁, hC, e1, e2, e3⟩ := N40_4Fin.cell_of_incident H.la H.lc H.h1 hj
  have hJ : ∀ ζ ∈ points j.dom, pk ζ ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) := fun ζ h => by
    have h1 : packed ζ ∈ j.room := ⟨ζ, h, rfl⟩
    rw [e3] at h1
    obtain ⟨w, hw, ew⟩ := h1
    have e4 : w = pk ζ := OnePoint.coe_injective ew
    exact e4 ▸ hw
  obtain ⟨a1, a2⟩ := closed_before hC H.la M.lk H.lc M.ak M.kc he hu (hJ _ hrj) hr.2
  -- the real part takes its maximum at the boundary
  obtain ⟨ζ₀, h0, hmax⟩ := hK.exists_isMaxOn ⟨_, subset_closure hrj⟩ Complex.continuous_re.continuousOn
  have hbd : ζ₀.re < B - 1 := by
    have h2 : ζ₀ ∉ points j.dom := fun h => by
      obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 j.dom.isOpen ζ₀ h
      have h4 : ζ₀ + ((ε / 2 : ℝ) : ℂ) ∈ points j.dom := h3 (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
      have h5 : (ζ₀ + ((ε / 2 : ℝ) : ℂ)).re ≤ ζ₀.re := hmax (subset_closure h4)
      simp at h5; linarith
    have h3 : pk ζ₀ ∈ closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := MapsTo.closure (fun ζ h => hJ ζ h) continuous_pk h0
    rw [InteractingSLE.WangWu.closure_jordanIn (hC.jordan H.la H.lc)] at h3
    rcases h3 with h3 | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · exfalso
      have h4 : packed ζ₀ ∈ j.room := by rw [e3]; exact ⟨_, h3, rfl⟩
      obtain ⟨v, hv, ev⟩ := h4
      exact h2 (pk_injective (OnePoint.coe_injective ev) ▸ hv)
    · have hy1 := mem_Ioo_of_Diam (hC.sIcc hy) (by rw [e]; exact pk_mem _)
      rw [lineArc_mid hy1] at e
      rw [← pk_injective e]
      exact hRa _ ((N69_4Fin.lt_le hy1 (hy.2.trans a1)).trans q1.le)
    · have hy1 := mem_Ioo_of_Diam (hC.tIcc hy) (by rw [e]; exact pk_mem _)
      rw [lineArc_mid hy1] at e
      rw [← pk_injective e]
      exact hRc _ ((N69_4Fin.lt_le hy1 (hy.2.trans a2)).trans q2.le)
  intro ζ h
  have h1 : ζ.re ≤ ζ₀.re := hmax h
  linarith

end IGBlueprint.Lib.N71_3Fin
