import IGBlueprint.Lib.N11_1RepConvDefs

/-! # Node 11.1, `Conv`: the bound of the mean by the partial sums of the weights -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N11_1FinRail (Dat)

variable {w : Word} {k B M : ℝ}

theorem abs_le_of_data {u : ℂ → ℝ} {E : Finset ℝ} {g : ℝ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u H)
    {C : ℝ} (hC : ∀ z ∈ H, |u z| ≤ C) (hl : ∀ x : ℝ, x ∉ E → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (g x)))
    (hg : ∀ x : ℝ, |g x| ≤ M) : ∀ z ∈ H, |u z| ≤ M := by
  have hs : ∀ z, u z ∈ Icc (-|u z|) (|u z|) := fun z => ⟨neg_abs_le _, le_abs_self _⟩
  have h1 : ∀ z ∈ H, u z - M ≤ 0 := by
    refine le_zero_of_harmonicOnNhd_H E (f := fun z => u z - M)
      (fun z hz => (hu z hz).sub (InnerProductSpace.harmonicAt_const M)) ⟨C - M, ?_⟩ fun t ht ε hε => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have := hC z hz; have := (hs z).2
      show u z - M ≤ C - M
      linarith
    · filter_upwards [(hl t ht).eventually (gt_mem_nhds (show g t < g t + ε by linarith))] with z hz
      have := (abs_le.1 (hg t)).2
      linarith
  have h2 : ∀ z ∈ H, -u z - M ≤ 0 := by
    refine le_zero_of_harmonicOnNhd_H E (f := fun z => -u z - M)
      (fun z hz => (hu z hz).neg.sub (InnerProductSpace.harmonicAt_const M)) ⟨C - M, ?_⟩ fun t ht ε hε => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have := hC z hz; have := (hs z).1
      show -u z - M ≤ C - M
      linarith
    · filter_upwards [(hl t ht).eventually (lt_mem_nhds (show g t - ε < g t by linarith))] with z hz
      have := (abs_le.1 (hg t)).1
      linarith
  intro z hz
  have := h1 z hz; have := h2 z hz
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A partial sum over an initial segment of the marks is a cumulative. -/
theorem sum_seg {n : ℕ} {x ρ : Fin n → ℝ} (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j, x j ≤ x i → j ∈ S)
    (hx : ∀ i, 0 ≤ x i) (hB : ∀ r, 0 ≤ r → |∑ i, if |x i| ≤ r then ρ i else 0| ≤ B) :
    |∑ i ∈ S, ρ i| ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty, abs_zero]
    exact (abs_nonneg _).trans (hB 0 le_rfl)
  · obtain ⟨i, hi, hm⟩ := S.exists_max_image x hne
    have h := hB (x i) (hx i)
    rwa [← Finset.sum_filter, show Finset.univ.filter (fun j => |x j| ≤ x i) = S from ?_] at h
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_of_nonneg (hx j)]
    exact ⟨fun h => hS i hi j h, fun h => hm j h⟩

/-- The heights of a word whose marks were moved by monotone maps. -/
theorem heights_le (hk : 0 < k) (ho : w.ordered) (hB : ∀ s r, 0 ≤ r → |w.cum s r| ≤ B) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (c d : ℝ) (x : ℝ) :
    |forceBoundaryData k w.ρL w.ρR (fun i => g (w.xL i) - d) (fun i => f (w.xR i) - c) x| ≤ lam k * (1 + B) := by
  have hl : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have key : ∀ y : ℝ, |y| ≤ B → |Real.pi / Real.sqrt k * (1 + y)| ≤ lam k * (1 + B) := fun y hy => by
    rw [abs_mul, abs_of_pos hl]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  unfold forceBoundaryData
  split_ifs with h
  · rw [neg_mul, abs_neg]
    refine key _ (sum_seg (x := fun i => -w.xL i) _ (fun i hi j hij => ?_) (fun i => neg_nonneg.2 (ho.2.1 i))
      fun r hr => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hg (neg_le_neg_iff.1 hij)
      linarith
    · simp only [abs_neg]
      exact hB .left r hr
  · refine key _ (sum_seg (x := w.xR) _ (fun i hi j hij => ?_) ho.2.2.2 fun r hr => hB .right r hr)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hf hij
    linarith

theorem word_dat (hk : 0 < k) (ho : w.ordered) (hB : ∀ s r, 0 ≤ r → |w.cum s r| ≤ B) :
    Dat (w.mean k) (lam k * (1 + B)) (N4_1.marks_finite w).toFinset (w.heights k) := by
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := N4_1.mean_spec' k w
  have h4 : ∀ x : ℝ, x ∉ (N4_1.marks_finite w).toFinset → Tendsto (w.mean k) (𝓝[H] (x : ℂ)) (𝓝 (w.heights k x)) :=
    fun x hx => h3 x fun h => hx ((N4_1.marks_finite w).mem_toFinset.2 h)
  refine ⟨h1, abs_le_of_data h1 hC h4 fun x => ?_, h4⟩
  have := heights_le hk ho hB monotone_id monotone_id 0 0 x
  simp only [sub_zero, id_eq] at this
  exact this

theorem exists_cum_le (w : Word) : ∃ B : ℝ, ∀ s r, 0 ≤ r → |w.cum s r| ≤ B := by
  have h : ∀ s, ∃ B : ℝ, ∀ r, |w.cum s r| ≤ B := fun s =>
    ⟨∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).2|, fun r => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _⟩
  choose B hB using h
  refine ⟨max (B .left) (B .right), fun s r _ => ?_⟩
  cases s
  · exact (hB _ r).trans (le_max_left _ _)
  · exact (hB _ r).trans (le_max_right _ _)

end IGBlueprint.Lib.N11_1Rep
