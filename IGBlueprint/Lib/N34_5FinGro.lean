import IGBlueprint.Lib.N34_5FinGroA

/-!
# Node 34.5, step `GrowStep`: local growth

`Clk.flat`: the times with one level are a compact interval `[t₁, t₂]`. `growStep`: before `t₁` and after `t₂` the path has a small diameter
in the plane, hence in the disk (`DiamStep`). On `[t₁, t₂]` it stays close to the mark (`Lifted.flat_close`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

variable {γ : ℝ → ℂ} {b : ℝ} {A : ℝ → ℝ} {U : ℝ → Window}

/-- **The times with the level `a`.** -/
theorem Clk.flat (C : Clk γ b A U) (a : ℝ) : ∃ t₁ t₂, t₁ ≤ t₂ ∧ t₂ < b ∧ A t₁ = a ∧ A t₂ = a ∧ (∀ t < t₁, A t < a) ∧
    ∀ t < b, t₂ < t → a < A t := by
  obtain ⟨x, hx, hxa⟩ : a - 1 ∈ A '' Iio b := by rw [C.onto]; trivial
  obtain ⟨y, hy, hya⟩ : a + 1 ∈ A '' Iio b := by rw [C.onto]; trivial
  obtain ⟨m, hm, hma⟩ : a ∈ A '' Iio b := by rw [C.onto]; trivial
  have hin : ∀ t < b, A t = a → t ∈ Icc x y := fun t ht h => by
    constructor
    · by_contra h1
      linarith [C.mono ht hx (not_le.1 h1).le]
    · by_contra h1
      linarith [C.mono hy ht (not_le.1 h1).le]
  have hc : IsCompact (Icc x y ∩ A ⁻¹' {a}) :=
    isCompact_Icc.of_isClosed_subset ((C.cont.mono fun t ht => ht.2.trans_lt hy).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  have hne : (Icc x y ∩ A ⁻¹' {a}).Nonempty := ⟨m, hin m hm hma, hma⟩
  obtain ⟨t₁, ⟨h1, h1a⟩, h2⟩ := hc.exists_isLeast hne
  obtain ⟨t₂, ⟨h3, h3a⟩, h4⟩ := hc.exists_isGreatest hne
  have b1 : t₁ < b := h1.2.trans_lt hy
  have b2 : t₂ < b := h3.2.trans_lt hy
  refine ⟨t₁, t₂, h2 ⟨h3, h3a⟩, b2, h1a, h3a, fun t ht => ?_, fun t htb ht => ?_⟩
  · refine lt_of_le_of_ne ((C.mono (ht.trans b1) b1 ht.le).trans_eq h1a) fun h => ?_
    exact absurd (h2 ⟨hin t (ht.trans b1) h, h⟩) (not_le.2 ht)
  · refine lt_of_le_of_ne (h3a.symm.le.trans (C.mono b2 htb ht.le)) fun h => ?_
    exact absurd (h4 ⟨hin t htb h.symm, h.symm⟩) (not_le.2 ht)

/-- Continuity of the path at a time, on closed intervals. -/
theorem Inc.near (hI : Inc γ b) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ η > 0, ∀ r, |r - t| ≤ η → ‖γ r - γ t‖ < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hI.cont t ρ hρ
  refine ⟨δ / 2, half_pos hδ, fun r hr => ?_⟩
  rw [← dist_eq_norm]
  exact h r (by rw [Real.dist_eq]; linarith)

/-- **Local growth.** -/
theorem growStep : GrowStep := by
  intro hD ι γ b A U F T G W σ β hI C hF hT hW hG hv L a ε hε
  obtain ⟨t₁, t₂, h12, h2b, e1, e2, hlo, hhi⟩ := C.flat a
  have h1b : t₁ < b := h12.trans_lt h2b
  have n1 : 0 < ‖γ t₁‖ := norm_pos_iff.2 fun h => h1b.ne ((hI.zero _).1 h)
  have n2 : 0 < ‖γ t₂‖ := norm_pos_iff.2 fun h => h2b.ne ((hI.zero _).1 h)
  have hε' : 0 < ε / 12 := by positivity
  obtain ⟨ρ, hρ, hdi⟩ := hD (Real.exp (-a + 1)) (min ‖γ t₁‖ ‖γ t₂‖) (ε / 12) (lt_min n1 n2) hε'
  obtain ⟨η₁, hη₁, g1⟩ := hI.near t₁ hρ
  obtain ⟨η₂, hη₂, g2⟩ := hI.near t₂ hρ
  obtain ⟨u, hu2, hub⟩ : ∃ u, t₂ < u ∧ u < b ∧ u ≤ t₂ + η₂ :=
    ⟨min ((t₂ + b) / 2) (t₂ + η₂), lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  have c1 := hlo (t₁ - η₁) (by linarith)
  have c2 := hhi u hub.1 hu2
  refine ⟨min 1 (min (a - A (t₁ - η₁)) (A u - a)), lt_min one_pos (lt_min (by linarith) (by linarith)), fun i j hij hi hj z hz hzj => ?_⟩
  obtain ⟨hi1, hi2⟩ := lt_min_iff.1 hi
  replace hi2 := (lt_min_iff.1 hi2).1
  replace hj := (lt_min_iff.1 (lt_min_iff.1 hj).2).2
  rw [abs_lt] at hi1 hi2 hj
  have hσb := (L i).lt
  have hσT := (L i).level hI C (hT i)
  -- the times
  have k1 : t₁ - η₁ ≤ σ i := by
    by_contra h
    linarith [C.mono hσb (show t₁ - η₁ < b by linarith) (not_le.1 h).le]
  have k2 : T j ≤ u := by
    by_contra h
    linarith [C.mono hub.1 (hT j) (not_le.1 h).le]
  -- a piece with a small image
  have hdf : ‖deriv (localCoord (F (A (T i)))) 0‖ ≤ Real.exp (-a + 1) := by
    rw [(hF (A (T i))).2.2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [hi1.1])
  have key : ∀ p, min ‖γ t₁‖ ‖γ t₂‖ ≤ ‖p‖ → ∀ x y, σ i ≤ x → y < b → (∀ r ∈ Icc x y, ‖γ r - p‖ < ρ) →
      ∀ r ∈ Icc x y, ‖β i r - β i x‖ ≤ ε / 12 := fun p hp x y hx hy h r hr => by
    have hs : Icc x y ⊆ Icc (σ i) b := Icc_subset_Icc hx hy.le
    refine hdi _ (G i) (β i '' Icc x y) p (chart_diff (hF _)) (chart_inj (hF _)) (congrArg value (hF (A (T i))).2.1) hdf hp (hG i)
      (hv i) ?_ (isPreconnected_Icc.image _ ((L i).cont.mono hs)) ?_ _ (mem_image_of_mem _ hr) _
      (mem_image_of_mem _ (left_mem_Icc.2 (hr.1.trans hr.2)))
    · rintro _ ⟨q, hq, rfl⟩; exact ((L i).maps q (hs hq)).1
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨γ q, ((L i).maps q (hs hq)).2, h q hq⟩
  have p2 : ∀ x, t₂ ≤ x → ∀ r ∈ Icc x u, ‖γ r - γ t₂‖ < ρ := fun x hx r hr => g2 r (by
    rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2, hub.2])
  have hst := (L i).start
  -- the path up to `u` is close to the mark
  have main : ∀ r ∈ Icc (σ i) u, ‖β i r - W i‖ < 6 * (ε / 12) := by
    rcases lt_or_ge (σ i) t₁ with h | h
    · have q1 : ∀ r ∈ Icc (σ i) t₁, ‖β i r - W i‖ < 2 * (ε / 12) := fun r hr => by
        have := key (γ t₁) (min_le_left _ _) (σ i) t₁ le_rfl h1b (fun q hq => g1 q (by
          rw [abs_of_nonpos (by linarith [hq.2])]; linarith [hq.1])) r hr
        rw [hst] at this
        linarith
      have q2 := (L i).flat_close C (hT i) (hF _) (hW i) (hG i) (hv i) h.le h2b (e1.trans e2.symm) q1
      intro r hr
      rcases le_total r t₁ with h3 | h3
      · linarith [q1 r ⟨hr.1, h3⟩]
      rcases le_total r t₂ with h4 | h4
      · linarith [q2 r ⟨h3, h4⟩]
      have q3 := key (γ t₂) (min_le_right _ _) t₂ u (h.le.trans h12) hub.1 (p2 t₂ le_rfl) r ⟨h4, hr.2⟩
      linarith [q2 t₂ ⟨h12, le_rfl⟩, norm_sub_le_norm_sub_add_norm_sub (β i r) (β i t₂) (W i)]
    · have h3 : t₂ ≤ σ i := by
        by_contra h4
        have h5 : A (σ i) = A t₂ := le_antisymm (C.mono hσb h2b (not_le.1 h4).le) (by rw [e2, ← e1]; exact C.mono h1b hσb h)
        exact h4 ((L i).flat_end hI C (hT i) (hF _) (hv i) (not_le.1 h4).le h2b h5).ge
      intro r hr
      have := key (γ t₂) (min_le_right _ _) (σ i) u le_rfl hub.1 (p2 _ h3) r hr
      rw [hst] at this
      linarith
  rw [C.dom _ (hT j)] at hzj
  have := (L i).removed C (hT i) (hF _) (hW i) (hG i) (hv i) (hT j) (fun r hr => main r ⟨hr.1, hr.2.trans k2⟩) hz hzj
  linarith

end IGBlueprint.Lib.N34_5Fin
