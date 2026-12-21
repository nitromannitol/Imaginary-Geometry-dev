import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N2_8Transfer

/-! Every actually launched ordinary strand is simple through its closed
lifetime, makes only new real records, and avoids all vertices whenever
its cumulative readings are above the printed pinning threshold. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StrandGeometry

open N2_8 InteractingSLE

/-- The stronger closed-lifetime vertex exclusion used for automatic
ordinary continuations. The existing first-swallow proof supplies it for
both covered and uncovered marks on a genuine run. -/
theorem ae_avoid_vertex {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {s : Side} {x : ℝ} (hx : x ∈ w.sites s) (hs : x ∈ s.ray)
    (hc : crit k < w.cum s |x|) {e : Experiment} {X : e.space → Stage}
    (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t:ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x:ℂ) := by
  by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
  · exact N4_4.ae_ne_of_runs_covered hk hw.1 hx hs hcov hc hR
  · exact N2_5.ae_ne_of_runs_uncovered_good N2_5.seedNoDefect hk.1 hw.1 hs hcov hc hR

/-- On one full-probability event the actual ordinary stage is injective
through the lifetime, every positive real visit is a new record, and
all original labelled marks are avoided. -/
theorem ae_closed_geometry {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ready)
    (hc : ∀ s r, 0 ≤ r → crit k < w.cum s r) {e : Experiment} {X : e.space → Stage}
    (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t:ℝ≥0∞) ≤ (X ω).life} ∧
      (∀ t : ℝ≥0, 0 < t → (t:ℝ≥0∞) ≤ (X ω).life → ((X ω).η t).im = 0 → ∃ s, NewRecord (X ω) s t) ∧
      ∀ t : ℝ≥0, 0 < t → (t:ℝ≥0∞) ≤ (X ω).life → (X ω).η t ∉ Complex.ofReal '' w.marks := by
  have hko : ordinary k := ⟨hk.1,hk.2.le⟩
  have hInj := ae_inj_of_runs hk.1 hk.2 hw.1 hR
  have hL (i : Fin w.left.length) : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0,
      0 < t → (t:ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xL i:ℂ) := by
    by_cases h0 : w.xL i = 0
    · filter_upwards [hR.2.2,hInj] with ω hG hI t ht htl
      rw [h0,Complex.ofReal_zero]
      intro h
      have he := hI htl (show (0:ℝ≥0∞) ≤ (X ω).life from bot_le) (h.trans hG.2.1.1.symm)
      exact ht.ne' he
    · have hx : w.xL i ∈ w.sites .left := ⟨w.ρL i,by change w.left.get i ∈ w.left; exact List.get_mem _ _⟩
      have hs : w.xL i ∈ Side.left.ray := by
        have hn := lt_of_le_of_ne (hw.1.2.1 i) h0
        simp only [Side.ray,Side.sign,mem_setOf_eq]
        linarith
      exact (ae_avoid_vertex hko hw hx hs (hc _ _ (abs_nonneg _)) hR).mono fun _ h t _ ht => h t ht
  have hRt (i : Fin w.right.length) : ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0,
      0 < t → (t:ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (w.xR i:ℂ) := by
    by_cases h0 : w.xR i = 0
    · filter_upwards [hR.2.2,hInj] with ω hG hI t ht htl
      rw [h0,Complex.ofReal_zero]
      intro h
      have he := hI htl (show (0:ℝ≥0∞) ≤ (X ω).life from bot_le) (h.trans hG.2.1.1.symm)
      exact ht.ne' he
    · have hx : w.xR i ∈ w.sites .right := ⟨w.ρR i,by change w.right.get i ∈ w.right; exact List.get_mem _ _⟩
      have hs : w.xR i ∈ Side.right.ray := by
        have hn := lt_of_le_of_ne (hw.1.2.2.2 i) (Ne.symm h0)
        simp only [Side.ray,Side.sign,mem_setOf_eq]
        linarith
      exact (ae_avoid_vertex hko hw hx hs (hc _ _ (abs_nonneg _)) hR).mono fun _ h t _ ht => h t ht
  obtain ⟨-, ⟨F,B,-,hE⟩,hae⟩ := hR
  filter_upwards [hae,hInj,ae_all_iff.2 hL,ae_all_iff.2 hRt,hE.2.2.2.2] with ω hG hI hl hr hp
  refine ⟨hI,fun t ht htl him => exists_record hG.2.1 hG.1.1 hp.1 hI ht htl him,?_⟩
  intro t ht htl
  rintro ⟨x,hx,he⟩
  unfold Word.marks forceJumpSet at hx
  rcases hx with hx|⟨i,rfl⟩|⟨j,rfl⟩
  · have h : (X ω).η t = 0 := by simpa [hx] using he.symm
    have hzero := hI htl (show (0:ℝ≥0∞) ≤ (X ω).life from bot_le) (h.trans hG.2.1.1.symm)
    exact ht.ne' hzero
  · exact hl i t ht htl he.symm
  · exact hr j t ht htl he.symm

end IGBlueprint.Lib.N42_1StrandGeometry

#print axioms IGBlueprint.Lib.N42_1StrandGeometry.ae_avoid_vertex
#print axioms IGBlueprint.Lib.N42_1StrandGeometry.ae_closed_geometry
