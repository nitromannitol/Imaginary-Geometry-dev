import IGBlueprint.Lib.N37_1FinDefs
import IGBlueprint.Lib.N32_3FinSi

/-!
# Node 37.1, step `CellStep`: finitely many marks separate the points of a disc

The contour is uniformly continuous on the compact interval of its visits to the disc. Take a mark in every short interval of
time. If two points of the disc are not close, a mark is visited between a visit to the first and a visit to the second one, so
they are in the past and in the future of this mark, which are the closures of the two regions (`past_eq`, `future_eq` of 32.3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin (World Lf Rt dense_dy)
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq)

/-- The visits of the contour to a disc are in a compact interval. -/
theorem visits {c : Contour} (hc : c.proper) (o : ℂ) (ρ : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ t, c.η t ∈ ball o ρ → t ∈ Icc (-A) A := by
  have h1 : ∀ᶠ t in atTop, c.η t ∉ ball o ρ :=
    (IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt hc.2.2).eventually (Bornology.isBounded_def.1 isBounded_ball)
  have h2 : ∀ᶠ t in atTop, c.η (-t) ∉ ball o ρ :=
    (IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt (hc.2.1.comp tendsto_neg_atTop_atBot)).eventually
      (Bornology.isBounded_def.1 isBounded_ball)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max A 1, lt_max_of_lt_right one_pos, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra h
    refine (hA (-t) (by linarith [le_max_left A 1, not_le.1 h])).2 ?_
    rwa [neg_neg]
  · by_contra h
    exact (hA t (by linarith [le_max_left A 1, not_le.1 h])).1 ht

/-- **Step `CellStep`.** -/
theorem cellStep : CellStep := by
  intro k e e' S W hD c T F o ρ δ hδ
  have hS : Dense S := dense_dy.mono hD
  obtain ⟨A, hA, hvis⟩ := visits F.area.1 o ρ
  obtain ⟨ε, hε, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous F.thru.cont.continuousOn (s := Icc (-A) A)) δ hδ
  -- the times of the dyadic points are dense
  have mark : ∀ s t, s < t → ∃ v ∈ dyadicSeeds ⊤, T v ∈ Ioo s t := fun s t hst => by
    obtain ⟨_, ⟨u, hu, rfl⟩, h1⟩ := F.thru.dense.exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (show s < (s + t) / 2 by linarith))
    obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := F.thru.dense.exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (show (s + t) / 2 < t by linarith))
    obtain ⟨w, hw, h3, h4⟩ := IGBlueprint.Lib.N32_1Fin.betweenStep k e e' S W (dyadicSeeds ⊤) hD dense_dy u hu v hv
      ((F.thru.lt u hu v hv).2 (h1.2.trans h2.1))
    exact ⟨w, hw, h1.1.trans ((F.thru.lt u hu w (hD hw)).1 h3), ((F.thru.lt w (hD hw) v hv).1 h4).trans h2.2⟩
  choose! f hf hfT using mark
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * A / ε)
  have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 4 * A / ε).trans hn
  set τ := 2 * A / n with hτ
  have hτ0 : 0 < τ := by positivity
  have hτε : 2 * τ < ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [hτ, ← mul_div_assoc, div_lt_iff₀ hn0]; linarith
  let g : ℕ → ℂ := fun j => f (-A + j * τ) (-A + (j + 1) * τ)
  have hg : ∀ j : ℕ, g j ∈ dyadicSeeds ⊤ ∧ T (g j) ∈ Ioo (-A + j * τ) (-A + (j + 1) * τ) := fun j =>
    ⟨hf _ _ (by nlinarith), hfT _ _ (by nlinarith)⟩
  refine ⟨g '' Iio n, by rintro _ ⟨j, -, rfl⟩; exact (hg j).1, (finite_Iio n).image _, ?_⟩
  -- a mark between two visits
  have key : ∀ s t, s ∈ Icc (-A) A → t ∈ Icc (-A) A → s < t → δ ≤ dist (c.η s) (c.η t) →
      ∃ j < n, s ≤ T (g j) ∧ T (g j) ≤ t := fun s t hs ht hst hd => by
    have h1 : ε ≤ t - s := by
      by_contra h
      have := huc s hs t ht (by rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      linarith
    set j := ⌈(s + A) / τ⌉₊ with hj
    have h2 : (s + A) / τ ≤ j := Nat.le_ceil _
    have h3 : (j : ℝ) < (s + A) / τ + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith [hs.1]) hτ0.le)
    rw [div_le_iff₀ hτ0] at h2
    have h4 : (j : ℝ) * τ < s + A + τ := by
      have := mul_lt_mul_of_pos_right h3 hτ0
      rwa [add_mul, div_mul_cancel₀ _ hτ0.ne', one_mul] at this
    refine ⟨j, ?_, by linarith [(hg j).2.1], by nlinarith [(hg j).2.2]⟩
    have h5 : (j : ℝ) * τ < n * τ := by
      have : (n : ℝ) * τ = 2 * A := by rw [hτ]; field_simp
      rw [this]; linarith [ht.2]
    exact_mod_cast lt_of_mul_lt_mul_right h5 hτ0.le
  intro p hp q hq hpq
  obtain ⟨s, rfl⟩ := F.area.2.1 p
  obtain ⟨t, rfl⟩ := F.area.2.1 q
  rcases lt_trichotomy s t with h | h | h
  · obtain ⟨j, hj, h1, h2⟩ := key s t (hvis s hp) (hvis t hq) h hpq
    refine ⟨g j, ⟨j, hj, rfl⟩, fun d hd => Or.inl ⟨?_, ?_⟩⟩
    · rw [← past_eq W hS F (hD (hg j).1) hd]; exact ⟨s, h1, rfl⟩
    · rw [← future_eq W hS F (hD (hg j).1) hd]; exact ⟨t, h2, rfl⟩
  · rw [h, dist_self] at hpq; linarith
  · obtain ⟨j, hj, h1, h2⟩ := key t s (hvis t hq) (hvis s hp) h (by rwa [dist_comm])
    refine ⟨g j, ⟨j, hj, rfl⟩, fun d hd => Or.inr ⟨?_, ?_⟩⟩
    · rw [← future_eq W hS F (hD (hg j).1) hd]; exact ⟨s, h2, rfl⟩
    · rw [← past_eq W hS F (hD (hg j).1) hd]; exact ⟨t, h1, rfl⟩

end IGBlueprint.Lib.N37_1Fin
