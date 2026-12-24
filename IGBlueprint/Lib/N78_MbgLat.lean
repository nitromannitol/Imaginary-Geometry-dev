import IGBlueprint.Lib.N78_MbgSoo
import IGBlueprint.Lib.N78_MldFol
import IGBlueprint.Lib.N5_3FinShore
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N9_4FinMirB
import IGBlueprint.Lib.N16_1Fin
import IGBlueprint.Lib.N78_Mae

/-!
# Node 78.1, `CatchLineStep`: contacts after a contact which ends an excursion

`Lat c`: when `c` comes to the point `x > 0` of the real line through the half-plane, it is at later times, as near as one likes, at points of the real line beyond `x`.
`ae_lat`: almost surely for the paths of adjacent words; `ae_lat_graph`: for the boundary line of the field and its mirror image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mbg

open IGBlueprint IGBlueprint.Lib

/-- Later contacts beyond a contact which ends an excursion. -/
def Lat (c : Curve) : Prop := ∀ T ∈ Ioo (0:ℝ) 1, ∀ x : ℝ, 0 < x → c.run T = realPt x → (∃ u ∈ Ico 0 T, ∀ r ∈ Ico u T, c.run r ∈ half) →
  ∀ ε > 0, ∃ t ∈ Ioo T (T + ε), t < 1 ∧ ∃ y : ℝ, x < y ∧ c.run t = realPt y

theorem mem_shore {x : ℝ} (hx : 0 ≤ x) : realPt x ∈ N5_3Fin.shore Side.right := by
  rcases hx.eq_or_lt with rfl | h
  · exact N14_1.zero_mem_closure_ray _
  · exact subset_closure ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩

/-- Contacts with the right ray come in increasing order. -/
theorem order {c : Curve} (hc : c.Simple ∧ halfChord c) {u v x y : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : c.run u = realPt x) (ey : c.run v = realPt y) : x < y := by
  have h1 := N5_3Fin.contact_order (σ := .right) hc (show u ∈ N5_3Fin.contacts .right c from ⟨hu, by show c.run u ∈ N5_3Fin.shore Side.right; rw [ex]; exact mem_shore hx⟩)
    (show v ∈ N5_3Fin.contacts .right c from ⟨hv, by show c.run v ∈ N5_3Fin.shore Side.right; rw [ey]; exact mem_shore hy⟩) huv
  simp only [Function.comp_apply, ex, ey] at h1
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h | h
  · rw [h] at h1; exact lt_irrefl _ h1
  · exact lt_asymm h1 (N5_3Fin.height_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg hy]))

theorem lat_of {c : Curve} (hc : c.Simple ∧ halfChord c) (hS : ∀ g : ℚ, (0:ℝ) < g → Soon g c) : Lat c := by
  rintro T hT x hx e ⟨u, hu, huT⟩ ε hε
  have hcont := N17_2Window.continuous_run c
  have h1 : c.run 1 = pole := hc.2.2.1
  have hK : IsClosed (c.run '' Icc 0 u) := (isCompact_Icc.image hcont).isClosed
  have hxK : realPt x ∉ c.run '' Icc 0 u := by
    rintro ⟨s, hs, h⟩
    have := hc.1 ⟨hs.1, hs.2.trans (hu.2.trans hT.2).le⟩ (Ioo_subset_Icc_self hT) (h.trans e.symm)
    linarith [hs.2, hu.2]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage N61_1.continuous_realPt) x hxK
  obtain ⟨g, hg1, hg2⟩ := exists_rat_btwn (show max 0 (x - δ) < x from max_lt hx (by linarith))
  have hg0 : (0:ℝ) < g := (le_max_left _ _).trans_lt hg1
  have hbef : ∀ t ∈ Ico 0 T, c.run t ≠ pole ∧ ∀ y : ℝ, (g:ℝ) ≤ y → c.run t ≠ realPt y := by
    intro t ht
    have mt : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, (ht.2.trans hT.2).le⟩
    refine ⟨fun h => (ht.2.trans hT.2).ne (hc.1 mt ⟨zero_le_one, le_rfl⟩ (h.trans h1.symm)), fun y hy h => ?_⟩
    have h2 := order hc mt (Ioo_subset_Icc_self hT) ht.2 (hg0.le.trans hy) hx.le h e
    rcases le_or_gt u t with h3 | h3
    · exact N78_Mld.not_both (huT t ⟨h3, ht.2⟩) ⟨y, h⟩
    · refine hb (show y ∈ ball x δ from ?_) ⟨t, ⟨ht.1, h3.le⟩, h⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right 0 (x - δ)).trans_lt hg1]
  obtain ⟨t, ht, ht1, y, hy, h⟩ := soon_time hc.1 hT hg2.le e hbef (hS g hg0) ε hε
  exact ⟨t, ht, ht1, y, order hc (Ioo_subset_Icc_self hT) ⟨(hT.1.trans ht.1).le, ht1.le⟩ ht.1 hx.le hy.le e h, h⟩

theorem ae_lat {q a b : ℝ} (hq : flowing q) (ha : -2 < a) (hb : -2 < b) : ∀ᵐ c ∂chordal q (.adjacent a b), Lat c := by
  have hko : ordinary q := ⟨hq.1, hq.2.le⟩
  have hl := N7_1.legal_adj ha hb
  by_cases h : b < avoid q
  · have h1 : ∀ᵐ c ∂chordal q (.adjacent a b), ∀ g : ℚ, (0:ℝ) < g → Soon g c := by
      refine ae_all_iff.2 fun g => ?_
      by_cases hg : (0:ℝ) < g
      · exact (ae_soon hq ha hb h hg).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hg
    filter_upwards [h1, IGBlueprint.R11w.Redrawn.ae_chord_up hko hl] with c h2 h3 using lat_of ⟨h3.1, h3.2.1⟩ h2
  · have h1 := N5_1Full.n5_1_full q (.adjacent a b) .right (Ioi 0) b hko (N5_2.ready_of_legal hl)
      ⟨isOpen_Ioi, isConnected_Ioi, fun x hx => by simpa [Side.ray, Side.sign] using hx,
        fun x _ => N3_2.cum_adjacent_side _ _ _ (abs_nonneg x)⟩ (not_lt.1 h)
    filter_upwards [h1] with c h2 T hT x hx e
    exact absurd hx (disjoint_left.1 h2 (show realPt x ∈ c.trace from ⟨T, Ioo_subset_Icc_self hT, e⟩))

/-- **The boundary line and its mirror image.** -/
theorem ae_lat_graph {q l r : ℝ} (hq : flowing q) (hl : -2 < l) (hr : -2 < r) : ∀ᵐ h ∂(Word.adjacent l r).field q,
    Lat (graphPath q (.adjacent l r) h) ∧ Lat ((graphPath q (.adjacent l r) h).map mirror) := by
  have ho := (N7_1.legal_adj hl hr).1
  have hm := (N47_3Fin.graph_spec hq.1 ho).1
  have h1 := ae_lat hq hl hr
  have h2 := ae_lat hq hr hl
  rw [← N15_2Fill.swap_adjacent, ← N16_1Fin.chordal_mirror hq.1 ho] at h2
  have h3 := ae_of_ae_map (N61_1.measurable_cmap N3_2.continuous_mirror).aemeasurable h2
  rw [← N78_Mae.graph_law hq.1 ho] at h1 h3
  exact (ae_of_ae_map hm.aemeasurable h1).and (ae_of_ae_map hm.aemeasurable h3)

end IGBlueprint.Lib.N78_Mbg
