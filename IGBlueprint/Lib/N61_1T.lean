import IGBlueprint.Lib.N61_1B

/-!
# Node 61.1: landings before the first box visit

The stopped test (`exists_stopped_jumpNull`) is a statement about the stopped curves
`A.through L.union`. A skip landing of `A` made no later than the first visit of the boxes is a
skip landing of the stopped curve (`skips_through_of_skips`, the converse of
`exists_skips_of_through`). Hence under `chordal q w` every skip landing made before the first
box visit misses a given null set (`ae_before_boxes`).

What is left for node 61.1 is the landings after the first box visit (`AfterBoxes`), which the
printed proof treats by restarting at rational cuts. `jumpNull_of_after` and `n61_1_of_after`
assemble the node from that part.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- A time below `tmul τ u` is `tmul τ s` for some `s ≤ u`. -/
theorem exists_tmul_le {τ u v : I} (hv : v ≤ tmul τ u) : ∃ s ≤ u, tmul τ s = v := by
  have hv' : (v : ℝ) ≤ τ * u := hv
  rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
  · refine ⟨0, unitInterval.nonneg', Subtype.ext ?_⟩
    rw [← h0, zero_mul] at hv'
    show (τ : ℝ) * 0 = v
    linarith [v.2.1]
  · have hu1 : (τ : ℝ) * u ≤ τ := mul_le_of_le_one_right τ.2.1 u.2.2
    refine ⟨⟨v / τ, div_nonneg v.2.1 τ.2.1, (div_le_one hpos).2 (hv'.trans hu1)⟩, ?_,
      Subtype.ext ?_⟩
    · show (v : ℝ) / τ ≤ u
      rw [div_le_iff₀ hpos]
      linarith [mul_comm (τ : ℝ) u]
    · show (τ : ℝ) * (v / τ) = v
      exact mul_div_cancel₀ _ hpos.ne'

/-- **A skip landing before the first visit of `U` is a skip landing of the stopped curve.** -/
theorem skips_through_of_skips {c : Curve} {U : Set Sph} {s : Side} {t x : ℝ}
    (h : skips c s t x) (ht : t ≤ c.firstTime U) : ∃ t', skips (c.through U) s t' x := by
  have hm := matchCost_through c U
  have h' : ∃ t, skips c s t x := ⟨t, h⟩
  rw [exists_skips_iff] at h'
  obtain ⟨hray, h0, -, y, hy, hz⟩ := h'
  obtain ⟨⟨ht0, ht1⟩, hrun, -⟩ := h
  have htI : t ∈ I := ⟨ht0.le, ht1⟩
  rw [run_of_mem htI] at hrun
  have hle : (⟨t, htI⟩ : I) ≤ tau c U := ht
  rw [exists_skips_iff]
  refine ⟨hray, ?_, ?_, y, hy, fun z hz' => hz z ?_⟩
  · rw [apply_zero_eq hm]
    show c.rep (tmul (tau c U) 0) ≠ realPt x
    rw [tmul_zero]
    exact h0
  · rw [range_rep_eq hm]
    obtain ⟨s1, hs1⟩ := mem_range_cut c.rep hle
    exact ⟨s1, hs1.trans hrun⟩
  · rw [preVisit_eq hm] at hz'
    obtain ⟨u, hu, hu'⟩ := hz'
    refine ⟨tmul (tau c U) u, hu, fun v hv => ?_⟩
    obtain ⟨s2, hs2, rfl⟩ := exists_tmul_le hv
    exact hu' s2 hs2

/-- **Landings before the first box visit** miss a given null set, for the boxes of the stopped
test. -/
theorem ae_before_boxes {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal) :
    ∃ L : Boxes, ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ A ∂chordal q w, ∀ s t x, skips A s t x → t ≤ A.firstTime L.union → x ∉ N := by
  obtain ⟨L, hL⟩ := exists_stopped_jumpNull hq hw
  refine ⟨L, fun N hN => ?_⟩
  have h0 : ∀ᵐ A ∂((chordal q w).map fun c => c.through L.union),
      ∀ s t x, skips A s t x → x ∉ N := hL N hN
  have h := ae_of_ae_map (measurable_through (isClosed_union L)).aemeasurable h0
  filter_upwards [h] with A hA s t x hs ht hx
  obtain ⟨t', ht'⟩ := skips_through_of_skips hs ht
  exact hA s t' x ht' hx

/-- The landings after the first visit of any family of boxes, off the marks. -/
def AfterBoxes (q : ℝ) (w : Word) : Prop :=
  ∀ L : Boxes, ∀ N : Set ℝ, volume N = 0 → ∀ᵐ A ∂chordal q w,
    ∀ s t x, skips A s t x → A.firstTime L.union < t → x ∉ w.marks → x ∉ N

/-- **Node 61.1 for `chordal q w` from the landings after the boxes.** -/
theorem jumpNull_of_after {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal)
    (haft : AfterBoxes q w) : ∀ N : Set ℝ, volume N = 0 → ∀ᵐ A ∂chordal q w,
      ∀ s t x, skips A s t x → x ∉ w.marks → x ∉ N := by
  obtain ⟨L, hL⟩ := ae_before_boxes hq hw
  intro N hN
  filter_upwards [hL N hN, haft L N hN] with A h1 h2 s t x hs hm
  rcases le_or_gt t (A.firstTime L.union) with ht | ht
  · exact h1 s t x hs ht
  · exact h2 s t x hs ht hm

/-- **Node 61.1, both clauses, from the landings after the boxes.** -/
theorem n61_1_of_after {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal)
    (haft : AfterBoxes q w) :
    (∀ N : Set ℝ, volume N = 0 → ∀ᵐ A ∂chordal q w,
      ∀ s t x, skips A s t x → x ∉ w.marks → x ∉ N) ∧
    ∀ J, IsChordal q w J → ∀ N : Set ℝ, volume N = 0 → ∀ᵐ A ∂J,
      ∀ s t x, skips A s t x → x ∉ w.marks → x ∉ N :=
  ⟨jumpNull_of_after hq hw haft, fun J hJ => by
    rw [isChordal_eq hq hw.1 hJ]
    exact jumpNull_of_after hq hw haft⟩

end IGBlueprint.Lib.N61_1
