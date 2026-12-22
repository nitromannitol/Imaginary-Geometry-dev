import IGBlueprint.Lib.N32_2Closed

/-!
# Node 44.1: small pockets of a plane contour

`pockets`: a point `x` of the plane has a neighbourhood which is a finite union of small pieces `η '' [T u, T v]` of the contour
between two seeds. The boundary of such a piece is on the four rays from `u` and `v`. The visits of `x` are a compact set of times,
so finitely many intervals between seeds cover them, and the contour is a closed map onto the plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N31_7Fin (tr)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {T : ℂ → ℝ} {c : Contour}

theorem cobounded_of_pole {η : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto (pt ∘ η) l (𝓝 pole)) :
    Tendsto η l (Bornology.cobounded ℂ) := by
  have h1 : Tendsto η l (comap (fun z : ℂ => (z : OnePoint ℂ)) (𝓝 OnePoint.infty)) := tendsto_comap_iff.2 h
  rwa [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1

/-- The seeds of a dense part of `S` have dense times. -/
theorem Full.dense_part (h : Full e e' S c T) (W : World k e e' S) {A : Set ℂ} (hA : A ⊆ S) (hd : Dense A) {a b : ℝ}
    (hab : a < b) : ∃ u ∈ A, T u ∈ Ioo a b := by
  obtain ⟨u, hu, h1⟩ := h.thru.pick isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨v, hv, h2⟩ := h.thru.pick isOpen_Ioo (nonempty_Ioo.2 h1.2)
  obtain ⟨w, hw, h3, h4⟩ := betweenStep k e e' S W A hA hd u hu v hv ((h.thru.lt u hu v hv).2 h2.1)
  exact ⟨w, hw, h1.1.trans ((h.thru.lt u hu w (hA hw)).1 h3), ((h.thru.lt w (hA hw) v hv).1 h4).trans h2.2⟩

/-- **Small pockets of the contour.** -/
theorem pockets (h : Full e e' S c T) (W : World k e e' S) {A : Set ℂ} (hA : A ⊆ S) (hd : Dense A) {x : ℂ} {O : Set ℂ}
    (hO : IsOpen O) (hx : x ∈ O) : ∃ (Z : Finset ℂ) (P : Finset (Set ℂ)), ⋃₀ (P : Set (Set ℂ)) ∈ 𝓝 x ∧
      (∀ u ∈ Z, u ∈ A ∧ u ∈ O) ∧ ∀ B ∈ P, B ⊆ O ∧ IsClosed B ∧
        frontier B ⊆ ⋃ u ∈ Z, (tr (pth e u) u ∪ tr (pth e' u) u) := by
  classical
  have hc := h.thru.cont
  obtain ⟨⟨-, hb, ht⟩, hsurj, -⟩ := h.area
  replace hb := cobounded_of_pole hb
  replace ht := cobounded_of_pole ht
  have hcl := closed_map hc hb ht
  -- the visits of `x`
  have hP : IsCompact (c.η ⁻¹' {x}) := by
    refine (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩).isCompact_preimage isCompact_singleton
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact hb.sup ht
  have key : ∀ t ∈ c.η ⁻¹' {x}, ∃ p : ℂ × ℂ, p.1 ∈ A ∧ p.2 ∈ A ∧ t ∈ Ioo (T p.1) (T p.2) ∧
      c.η '' Icc (T p.1) (T p.2) ⊆ O := fun t ht => by
    have h1 : c.η ⁻¹' O ∈ 𝓝 t := hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (by rw [mem_singleton_iff.1 ht]; exact hx))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨u, hu, h3⟩ := Full.dense_part h W hA hd (show t - ε < t by linarith)
    obtain ⟨v, hv, h4⟩ := Full.dense_part h W hA hd (show t < t + ε by linarith)
    refine ⟨(u, v), hu, hv, ⟨h3.2, h4.1⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    refine h2 ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h4.2, hr.1, hr.2]
  choose! p hp1 hp2 hp3 hp4 using key
  obtain ⟨J, hJ, hcov⟩ := hP.elim_nhds_subcover (fun t => Ioo (T (p t).1) (T (p t).2)) fun t ht => isOpen_Ioo.mem_nhds (hp3 t ht)
  set U : Set ℝ := ⋃ t ∈ J, Ioo (T (p t).1) (T (p t).2) with hU
  have hUo : IsOpen U := isOpen_biUnion fun t _ => isOpen_Ioo
  refine ⟨J.image (fun t => (p t).1) ∪ J.image (fun t => (p t).2), J.image fun t => c.η '' Icc (T (p t).1) (T (p t).2),
    ?_, fun u hu => ?_, fun B hB => ?_⟩
  · have h1 : (c.η '' Uᶜ)ᶜ ∈ 𝓝 x := (hcl _ hUo.isClosed_compl).isOpen_compl.mem_nhds (by
      rintro ⟨t, ht, htx⟩; exact ht (hcov htx))
    filter_upwards [h1] with y hy
    obtain ⟨t, rfl⟩ := hsurj y
    have h2 : t ∈ U := by_contra fun h3 => hy ⟨t, h3, rfl⟩
    obtain ⟨s, hs, h3⟩ := mem_iUnion₂.1 h2
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs), t, Ioo_subset_Icc_self h3, rfl⟩
  · rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    · refine ⟨hp1 t (hJ t ht), hp4 t (hJ t ht) ⟨_, ⟨le_rfl, ?_⟩, h.thru.val _ (hA (hp1 t (hJ t ht)))⟩⟩
      exact ((hp3 t (hJ t ht)).1.trans (hp3 t (hJ t ht)).2).le
    · refine ⟨hp2 t (hJ t ht), hp4 t (hJ t ht) ⟨_, ⟨?_, le_rfl⟩, h.thru.val _ (hA (hp2 t (hJ t ht)))⟩⟩
      exact ((hp3 t (hJ t ht)).1.trans (hp3 t (hJ t ht)).2).le
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hB
    have a1 := hA (hp1 t (hJ t ht))
    have a2 := hA (hp2 t (hJ t ht))
    have hlt : Lt e (p t).1 (p t).2 := (h.thru.lt _ a1 _ a2).2 ((hp3 t (hJ t ht)).1.trans (hp3 t (hJ t ht)).2)
    refine ⟨hp4 t (hJ t ht), hcl _ isClosed_Icc, ((h.cell _ a1 _ a2 hlt).2.1.trans (wlk_sub W a1 a2 hlt.1)).trans ?_⟩
    have m1 : (p t).1 ∈ J.image (fun t => (p t).1) ∪ J.image (fun t => (p t).2) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem (fun t => (p t).1) ht)
    have m2 : (p t).2 ∈ J.image (fun t => (p t).1) ∪ J.image (fun t => (p t).2) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun t => (p t).2) ht)
    rintro y ((hy | hy) | (hy | hy))
    · exact mem_iUnion₂.2 ⟨_, m1, Or.inl hy⟩
    · exact mem_iUnion₂.2 ⟨_, m2, Or.inl hy⟩
    · exact mem_iUnion₂.2 ⟨_, m2, Or.inr hy⟩
    · exact mem_iUnion₂.2 ⟨_, m1, Or.inr hy⟩

end IGBlueprint.Lib.N44_1Fin
