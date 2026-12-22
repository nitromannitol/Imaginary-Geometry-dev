import IGBlueprint.Lib.N27_3CapWitness

/-!
# A listed nest around the launch arm (node 27.3, own arm)

The countable long-cap coverage, with a flat radius small enough to keep a finite set of
real points off the outer flat.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_1 (frontier_of_valid)
open IGBlueprint.Lib.N5_2 (closed_cap_image)

/-- The flat of a valid cap lies in the closure of its inside. -/
theorem arm_flat_closure {C : Cap} (hC : C.valid) {x : ℝ} (hx : x ∈ Icc C.l C.r) :
    (x : ℂ) ∈ closure (points C.inside) := by
  have h1 : pt (x : ℂ) ∈ closure (onSphere C.inside) := by
    rw [closure_eq_self_union_frontier, frontier_of_valid hC]
    exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  rw [closed_cap_image hC] at h1
  obtain ⟨a, ha, he⟩ := h1
  have : a = (x : ℂ) := OnePoint.coe_injective he
  exact this ▸ ha

/-- Piece 3 (nest): a listed nest holding a compact set, inside the collar, away from `w₀`
and with no point of the finite set `E` on the outer flat. -/
theorem arm_nest {q : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r) {C : Set ℂ} (hC : IsCompact C)
    (hCH : ∀ z ∈ C, z ∈ H ∨ z = 0) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) {E : Set ℝ}
    (hE : E.Finite) (h0E : (0 : ℝ) ∉ E) {w₀ : ℂ} (hw : w₀ ∈ H) (hwq : w₀ ∉ q '' H) :
    ∃ N ∈ listedNests, q '' C ⊆ capRel N.inner ∧
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) ∧
      w₀ ∉ closure (points N.outer.inside) ∧ ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ E := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  -- the collar map keeps a short flat away from `E`
  have hqc : ContinuousAt (fun t : ℝ => (q t).re) 0 := by
    have h0 : ContinuousAt q ((0 : ℝ) : ℂ) := by
      refine hq.diff.continuousOn.continuousAt ((isOpen_halfPlane.union isOpen_ball).mem_nhds
        (Or.inr ?_))
      simpa using hr
    exact Complex.continuous_re.continuousAt.comp (h0.comp Complex.continuous_ofReal.continuousAt)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (q t).re ∉ E := by
    have hq0 : (fun t : ℝ => (q t).re) 0 = 0 := by simp [hq.zero]
    have h1 : Eᶜ ∈ 𝓝 ((fun t : ℝ => (q t).re) 0) := by
      rw [hq0]
      exact hE.isClosed.isOpen_compl.mem_nhds h0E
    exact hqc.tendsto.eventually h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ₁ := min ρ δ with hρ₁
  have hρ1 : 0 < ρ₁ := lt_min hρ hδ
  obtain ⟨N, hN, h1, h2⟩ := long_cap_coverage hq hρ1 ((min_le_left _ _).trans hρr) hC hCH
  have hsub : q '' (H ∪ Complex.ofReal '' Ioo (-ρ₁) ρ₁) ⊆
      q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) :=
    image_mono (union_subset_union_right _ (image_mono
      (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))))
  refine ⟨N, hN, h1, h2.trans hsub, fun hwc => ?_, fun x hx hxE => ?_⟩
  · obtain ⟨u, hu | ⟨t, ht, rfl⟩, he⟩ := h2 hwc
    · exact hwq ⟨u, hu, he⟩
    · have htr : t ∈ Ioo (-r) r :=
        Ioo_subset_Ioo (neg_le_neg ((min_le_left _ _).trans hρr)) ((min_le_left _ _).trans hρr) ht
      have him := (hq.real t htr).1
      rw [he] at him
      exact (show 0 < w₀.im from hw).ne' him
  · have hN' := (valid_of_listed hN).2.2.1
    obtain ⟨u, hu | ⟨t, ht, rfl⟩, he⟩ := h2 (arm_flat_closure hN' (Ioo_subset_Icc_self hx))
    · have h3 : 0 < (q u).im := hq.mapsH hu
      rw [he, Complex.ofReal_im] at h3
      exact lt_irrefl 0 h3
    · have htδ : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
      have h3 := hball htδ
      rw [he, Complex.ofReal_re] at h3
      exact h3 hxE

end IGBlueprint.Lib.N27_3
