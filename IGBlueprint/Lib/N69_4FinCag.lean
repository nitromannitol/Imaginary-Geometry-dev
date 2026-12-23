import IGBlueprint.Lib.N37_4FinGrpGl

/-!
# Node 69.4: a line between two lines up to a common point of the three

`cage`: three lines `f ≤ k ≤ g` pass through one point. A set which contains with a point the horizontal ray to its left, and which contains `f` and `g` up to this
point, contains `k` up to this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N69_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il il_lt)
open IGBlueprint.Lib.N37_4Fin (arc_il il_I closed_before middle_time)

variable {f g k : ℝ → ℂ} {s t u : ℝ}

theorem lt_le {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h : x ≤ il y) : lt x ≤ y := by
  rw [← il_mono.le_iff_le, il_lt hx]; exact h

/-- **The line in the middle does not leave the set of the two outer lines.** -/
theorem cage (hf : ProperLine f) (hk : ProperLine k) (hg : ProperLine g) (h1 : Below f k) (h2 : Below k g) (he : f s = g t) (hu : k u = f s)
    {K : Set ℂ} (hK : ∀ ζ ∈ K, ∀ x : ℝ, 0 ≤ x → ζ - x ∈ K) (kf : ∀ r ≤ s, f r ∈ K) (kg : ∀ r ≤ t, g r ∈ K) {r : ℝ} (hr : r ≤ u) : k r ∈ K := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [hu]; exact kf s le_rfl
  by_cases c1 : k r ∈ range f
  · obtain ⟨x, hx⟩ := c1
    rw [← hx]
    refine kf x (le_of_not_gt fun h => ?_)
    have := (contact_lt_iff hf hk h1 (il_I s) (il_I u) (il_I x) (il_I r) (by rw [arc_il, arc_il, hu]) (by rw [arc_il, arc_il, hx])).1 (il_mono h)
    exact absurd (il_mono.lt_iff_lt.1 this) hr.not_gt
  by_cases c2 : k r ∈ range g
  · obtain ⟨x, hx⟩ := c2
    rw [← hx]
    refine kg x (le_of_not_gt fun h => ?_)
    have := (contact_lt_iff hk hg h2 (il_I u) (il_I t) (il_I r) (il_I x) (by rw [arc_il, arc_il, hu, he]) (by rw [arc_il, arc_il, hx])).2 (il_mono h)
    exact absurd (il_mono.lt_iff_lt.1 this) hr.not_gt
  have hG : k r ∈ Gap f g := by
    constructor
    · by_contra h; exact c1 (mem_range_of_notMem hf h (h1.up hk r))
    · by_contra h; exact c2 (mem_range_of_notMem hg (h2.down hk r) h)
  obtain ⟨s₀, s₁, t₀, t₁, c, hJ, -⟩ := exists_cell hf hg (h1.trans h2) hG
  obtain ⟨a1, a2⟩ := closed_before c hf hk hg h1 h2 he hu hJ hr
  by_contra hn
  have hj := c.jordan hf hg
  set S : Set ℂ := (fun x : ℝ => pk (k r + x)) '' Ici 0 with hS
  have hoff : Disjoint S (loop f g s₀ s₁ t₀ t₁) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hl
    have hx : 0 ≤ x := hx
    have key : k r + x ∉ K := fun h => hn (by have := hK _ h x hx; rwa [add_sub_cancel_right] at this)
    rcases hl with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
    · have hy1 := mem_Ioo_of_Diam (c.sIcc hy) (by rw [e]; exact pk_mem _)
      rw [lineArc_mid hy1] at e
      exact key (pk_injective e ▸ kf _ (lt_le hy1 (hy.2.trans a1)))
    · have hy1 := mem_Ioo_of_Diam (c.tIcc hy) (by rw [e]; exact pk_mem _)
      rw [lineArc_mid hy1] at e
      exact key (pk_injective e ▸ kg _ (lt_le hy1 (hy.2.trans a2)))
  have hpre : IsPreconnected S := by
    refine (convex_Ici (0:ℝ)).isPreconnected.image _ (Continuous.continuousOn ?_)
    exact continuous_pk.comp (continuous_const.add Complex.continuous_ofReal)
  have hin : S ⊆ jordanIn (loop f g s₀ s₁ t₀ t₁) :=
    InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hj hpre hoff ⟨_, ⟨0, self_mem_Ici, by simp⟩, hJ⟩
  have hlim : Tendsto (fun x : ℝ => pk (k r + x)) atTop (𝓝 1) :=
    tendsto_pk_right (g := fun x : ℝ => k r + x) (tendsto_atTop_mono (f := fun x : ℝ => (k r).re + x) (fun x => by simp)
      (tendsto_atTop_add_const_left _ _ tendsto_id))
  have h1J : (1:ℂ) ∉ loop f g s₀ s₁ t₀ t₁ := by
    rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
    · have := lineArc_injOn hf (c.sIcc hy) (right_mem_Icc.2 zero_le_one) (e.trans lineArc_one.symm)
      linarith [hy.2, a1, (il_mem s).2]
    · have := lineArc_injOn hg (c.tIcc hy) (right_mem_Icc.2 zero_le_one) (e.trans lineArc_one.symm)
      linarith [hy.2, a2, (il_mem t).2]
  have h1o : (1:ℂ) ∈ jordanOut (loop f g s₀ s₁ t₀ t₁) := by
    by_contra h
    have h3 := c.inside_Diam (InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut h1J h)
    simp [Diam] at h3
  obtain ⟨x, hx1, hx2⟩ := ((hlim.eventually ((InteractingSLE.WangWu.isOpen_jordanOut hj).mem_nhds h1o)).and (eventually_ge_atTop 0)).exists
  exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) (hin ⟨x, hx2, rfl⟩) hx1

end IGBlueprint.Lib.N69_4Fin
