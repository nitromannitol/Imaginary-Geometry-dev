import IGBlueprint.Lib.N29_3R

/-!
# Node 29.3: outward monotonicity of edges and marks

(IG.tex, Lemma "Real marks on a growing hull", lines 12247-12262.)

For hulls `E₁ ⊆ E₂` with mapping-out functions `g₁, g₂`, free beyond `B₁ ≤ B₂` on the side `σ`:

* `tendsto_edge`: `r ↦ Re (bv g (σ r))` has the one-sided limit `σ * sInf …` at `B⁺`, and
  `r ↦ σ Re (bv g (σ r))` is monotone on `(B, ∞)`;
* `edge_mono`: the edges move outward;
* `mark_mono`: so do the marks (squeezing at swallowing);
* `free_of_extent`, `extent_nonneg`, `extent_mono`: the track facts behind the side condition;
* `localCoord_inverseOn_eq_of_isMapOut`, `limUnder_exterior_eq`: the package's `g t` and its
  surviving image are the mapping-out function and its boundary value.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_3M

open IGBlueprint InteractingSLE IGBlueprint.Lib.N29_3R

local notation "QH" => QuantumZipper.H

theorem sign_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

theorem sign_mul_sign_mul {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (r : ℝ) : σ * (σ * r) = r := by
  rw [← mul_assoc, sign_mul_self hσ, one_mul]

/-- The function whose monotone limit is the (signed) edge. -/
def F (g : ℂ → ℂ) (σ : ℝ) (r : ℝ) : ℝ := σ * (bv g (σ * r)).re

variable {E : Set ℂ} {g : ℂ → ℂ}

/-- **The edge as a monotone one-sided limit.** -/
theorem tendsto_edge (hE : IsHPHull E) (hg : IsMapOut E g) {σ B : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ y : ℝ, B < σ * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E) :
    MonotoneOn (F g σ) (Ioi B) ∧ BddBelow (F g σ '' Ioi B) ∧
      Tendsto (fun r => (bv g (σ * r)).re) (𝓝[>] B) (𝓝 (σ * sInf (F g σ '' Ioi B))) := by
  have hfr : ∀ r ∈ Ioi B, ∃ ρ > 0, Disjoint (ball ((σ * r : ℝ) : ℂ) ρ) E := fun r hr =>
    hfree _ (by rw [sign_mul_sign_mul hσ]; exact hr)
  have hmono : MonotoneOn (F g σ) (Ioi B) := by
    rcases hσ with rfl | rfl
    · have := (strictMonoOn_bv hE hg (convex_Ioi B) (fun x hx => by
        simpa using hfr x hx)).monotoneOn
      intro r hr r' hr' hrr'
      simpa [F] using this hr hr' hrr'
    · have := (strictMonoOn_bv hE hg (convex_Iio (-B)) (fun x hx => by
        have h := hfr (-x) (show B < -x by have := mem_Iio.1 hx; linarith)
        simpa using h)).monotoneOn
      intro r hr r' hr' hrr'
      have h1 : -r' ∈ Iio (-B) := by have := mem_Ioi.1 hr'; simp; linarith
      have h2 : -r ∈ Iio (-B) := by have := mem_Ioi.1 hr; simp; linarith
      have := this h1 h2 (neg_le_neg hrr')
      simp only [F, neg_mul, one_mul]
      simp only at this
      linarith
  have hbdd : BddBelow (F g σ '' Ioi B) := by
    obtain ⟨M, hM⟩ := abs_bv_sub_le hE hg
    refine ⟨B - M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h1 := hM _ (hfr r hr)
    have h2 : |F g σ r - r| ≤ M := by
      have : F g σ r - r = σ * ((bv g (σ * r)).re - (σ * r : ℝ)) := by
        simp only [F]; rw [mul_sub, sign_mul_sign_mul hσ]
      rw [this, abs_mul]
      have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [hσa, one_mul]
      exact h1
    have := (abs_le.1 h2).1
    have := mem_Ioi.1 hr
    linarith
  refine ⟨hmono, hbdd, ?_⟩
  have h := (hmono.tendsto_nhdsGT hbdd).const_mul σ
  refine h.congr fun r => ?_
  simp only [F]
  rw [sign_mul_sign_mul hσ]

theorem limUnder_edge (hE : IsHPHull E) (hg : IsMapOut E g) {σ B : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ y : ℝ, B < σ * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E) :
    limUnder (𝓝[>] B) (fun r => (bv g (σ * r)).re) = σ * sInf (F g σ '' Ioi B) :=
  (tendsto_edge hE hg hσ hfree).2.2.limUnder_eq

section Mono

variable {E₁ E₂ : Set ℂ} {g₁ g₂ : ℂ → ℂ} (hE₁ : IsHPHull E₁) (hE₂ : IsHPHull E₂) (h12 : E₁ ⊆ E₂)
  (hg₁ : IsMapOut E₁ g₁) (hg₂ : IsMapOut E₂ g₂) {σ B₁ B₂ : ℝ} (hσ : σ = 1 ∨ σ = -1)
  (hB : B₁ ≤ B₂)
  (hfree₁ : ∀ y : ℝ, B₁ < σ * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E₁)
  (hfree₂ : ∀ y : ℝ, B₂ < σ * y → ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) E₂)

include hE₁ hE₂ h12 hg₁ hg₂ hσ hfree₂

/-- Outward motion at a point beyond the larger support end. -/
theorem F_le {r : ℝ} (hr : B₂ < r) : F g₁ σ r ≤ F g₂ σ r := by
  obtain ⟨h, hh⟩ := (hg₁.isHPHull_image hE₁ hE₂ h12).exists_isMapOut
  have := outward hE₁ hE₂ h12 hg₁ hg₂ hh (x₀ := σ * r) hσ (fun x hx => hfree₂ x (by
    rw [sign_mul_sign_mul hσ] at hx; linarith))
  simp only [F]
  nlinarith

include hB hfree₁

/-- **The edges move outward.** -/
theorem edge_mono :
    σ * limUnder (𝓝[>] B₁) (fun r => (bv g₁ (σ * r)).re) ≤
      σ * limUnder (𝓝[>] B₂) (fun r => (bv g₂ (σ * r)).re) := by
  obtain ⟨-, hbdd₁, -⟩ := tendsto_edge hE₁ hg₁ hσ hfree₁
  rw [limUnder_edge hE₁ hg₁ hσ hfree₁, limUnder_edge hE₂ hg₂ hσ hfree₂,
    sign_mul_sign_mul hσ, sign_mul_sign_mul hσ]
  refine le_csInf ((nonempty_Ioi).image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact (csInf_le hbdd₁ ⟨r, lt_of_le_of_lt hB hr, rfl⟩).trans
    (F_le hE₁ hE₂ h12 hg₁ hg₂ hσ hfree₂ hr)

/-- **The marks move outward.** -/
theorem mark_mono (x : ℝ) {m₁ m₂ : ℝ}
    (hm₁ : (σ * x ≤ B₁ → m₁ = limUnder (𝓝[>] B₁) (fun r => (bv g₁ (σ * r)).re)) ∧
      (B₁ < σ * x → m₁ = (bv g₁ x).re))
    (hm₂ : (σ * x ≤ B₂ → m₂ = limUnder (𝓝[>] B₂) (fun r => (bv g₂ (σ * r)).re)) ∧
      (B₂ < σ * x → m₂ = (bv g₂ x).re)) :
    σ * m₁ ≤ σ * m₂ := by
  have hedge := edge_mono hE₁ hE₂ h12 hg₁ hg₂ hσ hB hfree₁ hfree₂
  by_cases h1 : σ * x ≤ B₁
  · rw [hm₁.1 h1, hm₂.1 (h1.trans hB)]; exact hedge
  rw [hm₁.2 (not_le.1 h1)]
  by_cases h2 : σ * x ≤ B₂
  · rw [hm₂.1 h2]
    obtain ⟨hmono₁, -, -⟩ := tendsto_edge hE₁ hg₁ hσ hfree₁
    rw [limUnder_edge hE₂ hg₂ hσ hfree₂, sign_mul_sign_mul hσ]
    refine le_csInf ((nonempty_Ioi).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hx1 : σ * x ∈ Ioi B₁ := not_le.1 h1
    have hr1 : r ∈ Ioi B₁ := lt_of_le_of_lt hB hr
    have := hmono₁ hx1 hr1 (h2.trans (le_of_lt hr))
    have hF : F g₁ σ (σ * x) = σ * (bv g₁ x).re := by
      simp only [F]; rw [sign_mul_sign_mul hσ]
    rw [← hF]
    exact this.trans (F_le hE₁ hE₂ h12 hg₁ hg₂ hσ hfree₂ hr)
  · rw [hm₂.2 (not_le.1 h2)]
    obtain ⟨h, hh⟩ := (hg₁.isHPHull_image hE₁ hE₂ h12).exists_isMapOut
    have := outward hE₁ hE₂ h12 hg₁ hg₂ hh (x₀ := x) hσ (fun y hy => hfree₂ y (by
      have := not_le.1 h2; linarith))
    nlinarith

end Mono

/-! ### The track side of the side condition -/

section Track

variable {η : ℝ≥0 → ℂ} {σ : ℝ}

/-- The signed swallowed real points of the track. -/
def S (η : ℝ≥0 → ℂ) (σ : ℝ) (t : ℝ≥0) : Set ℝ := {r : ℝ | 0 ≤ r ∧ ((σ * r : ℝ) : ℂ) ∈ η '' Icc 0 t}

theorem bddAbove_S (hc : Continuous η) (hσ : σ = 1 ∨ σ = -1) (t : ℝ≥0) : BddAbove (S η σ t) := by
  obtain ⟨M, hM⟩ := (N29_3.isCompact_image hc t).isBounded.exists_norm_le
  refine ⟨M, fun r hr => ?_⟩
  have h := hM _ hr.2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul] at h
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hσa, one_mul] at h
  exact (le_abs_self r).trans h

theorem zero_mem_S (h0 : η 0 = 0) (t : ℝ≥0) : (0 : ℝ) ∈ S η σ t :=
  ⟨le_rfl, 0, ⟨le_rfl, by positivity⟩, by rw [h0]; simp⟩

theorem extent_nonneg (hc : Continuous η) (h0 : η 0 = 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ≥0) :
    0 ≤ sSup (S η σ t) :=
  le_csSup (bddAbove_S hc hσ t) (zero_mem_S h0 t)

theorem extent_mono (hc : Continuous η) (h0 : η 0 = 0) (hσ : σ = 1 ∨ σ = -1) {t u : ℝ≥0}
    (htu : t ≤ u) : sSup (S η σ t) ≤ sSup (S η σ u) :=
  csSup_le_csSup (bddAbove_S hc hσ u) ⟨0, zero_mem_S h0 t⟩ fun _ hr =>
    ⟨hr.1, image_mono (Icc_subset_Icc le_rfl htu) hr.2⟩

/-- **Real points beyond the extent are free** for the filling of the track. -/
theorem free_of_extent (hc : Continuous η) (h0 : η 0 = 0) (hσ : σ = 1 ∨ σ = -1) (t : ℝ≥0) :
    ∀ y : ℝ, sSup (S η σ t) < σ * y →
      ∃ ρ > 0, Disjoint (ball (y : ℂ) ρ) (fillH (η '' Icc 0 t)) := by
  intro y hy
  set r := (sSup (S η σ t) + σ * y) / 2 with hr
  have hnot : ∀ y' : ℝ, r ≤ σ * y' → (y' : ℂ) ∉ η '' Icc 0 t := by
    intro y' hy' hmem
    have h0r : 0 ≤ σ * y' := by
      have := extent_nonneg hc h0 hσ t; linarith
    have hS : σ * y' ∈ S η σ t := ⟨h0r, by rw [sign_mul_sign_mul hσ]; exact hmem⟩
    have := le_csSup (bddAbove_S hc hσ t) hS
    linarith
  obtain ⟨δ, hδ, hdisj⟩ := disjoint_ball_fillH (N29_3.isCompact_image hc t) hσ hnot
  exact ⟨δ, hδ, hdisj y (by linarith)⟩

end Track

/-! ### The package's map is the mapping-out function -/

/-- On the exterior of a hull, the chart inverse of a hydro map is the mapping-out function. -/
theorem localCoord_inverseOn_eq_of_isMapOut {K : Set ℂ} (hK : IsHPHull K) {c : ℝ≥0}
    {f : SphereMap} (hf : Hydro.IsHydro (QH \ K) c f) {gK : ℂ → ℂ} (hgK : IsMapOut K gK) {z : ℂ}
    (hz : z ∈ QH \ K) : localCoord (InverseOn f half) z = gK z := by
  obtain ⟨x, ⟨w, hw, rfl⟩, hfw⟩ := hf.1.1.2.2.1.surjOn (show pt z ∈ pt '' (QH \ K) from ⟨z, hz, rfl⟩)
  have hex : ∃ x, x ∈ half ∧ f x = pt z := ⟨pt w, ⟨w, hw, rfl⟩, hfw⟩
  have hs := Classical.epsilon_spec hex
  have h : InverseOn f half (pt z) = pt w :=
    hf.1.1.2.2.1.injOn hs.1 ⟨w, hw, rfl⟩ (hs.2.trans hfw.symm)
  have hinv := (Hydro.isHydro_unique hK rfl hf).2 gK hgK w hw
  rw [Hydro.localCoord_pt hfw] at hinv
  show value (InverseOn f half (pt z)) = gK z
  rw [h, hinv]
  rfl

/-- At a free real point, the limit along the exterior is the boundary value. -/
theorem limUnder_exterior_eq {K : Set ℂ} (hK : IsHPHull K) {gK G : ℂ → ℂ} (hgK : IsMapOut K gK)
    (hG : EqOn G gK (QH \ K)) {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) K) :
    limUnder (𝓝[QH \ K] (x : ℂ)) G = bv gK x := by
  have hmem : QH \ K ∈ 𝓝[QH] (x : ℂ) := by
    refine Filter.mem_of_superset (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ hρ)) self_mem_nhdsWithin) fun z hz => ⟨hz.2, fun h => ?_⟩
    exact Set.disjoint_left.1 hd hz.1 h
  have heq : 𝓝[QH \ K] (x : ℂ) = 𝓝[QH] (x : ℂ) :=
    le_antisymm (nhdsWithin_mono _ sdiff_subset) (nhdsWithin_le_of_mem hmem)
  have := neBot x
  rw [heq]
  refine ((tendsto_bv hK hgK hρ hd).congr' ?_).limUnder_eq
  filter_upwards [hmem] with z hz
  exact (hG hz).symm

end IGBlueprint.Lib.N29_3M
