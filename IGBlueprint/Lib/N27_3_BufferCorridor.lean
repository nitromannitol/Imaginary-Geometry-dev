import IGBlueprint.Windows

/-!
A corridor around a given window of the half plane whose flats stay near two points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem buffered_corridor {A : Window} (hA : Greenian A) {F : ℂ → ℂ} {α : ℂ → ℝ}
    (hF : DifferentiableOn ℂ F H) (hi : InjOn F H) (hm : MapsTo F H (points A))
    (hl : Lift H F α) {x₀ ρ : Fin 2 → ℝ} (hρ : ∀ i, 0 < ρ i) (hne : x₀ 0 ≠ x₀ 1)
    (hb : ∀ i, ∀ t : ℝ, |t - x₀ i| < ρ i → ∀ C ⊆ points A, IsCompact C →
      ∀ᶠ w in 𝓝[H] (t : ℂ), F w ∉ C)
    {W : Window} (hW : W ≤ hWin) (hc : IsConnected (points W))
    (hk : IsCompact (closure (points W)))
    (hn : ∀ t : ℝ, (t : ℂ) ∈ closure (points W) → ∃ i, |t - x₀ i| < ρ i) :
    ∃ C : Corridor, C.f = F ∧ C.a = α ∧ C.fits A ∧ W ≤ C.obs ∧
      ∀ t ∈ C.contacts, ∃ i, |t - x₀ i| < ρ i := by
  have hH : H = {z : ℂ | 0 < z.im} := rfl
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : Convex ℝ H := convex_halfSpace_im_gt 0
  obtain ⟨w₀, hw₀⟩ := hc.nonempty
  have hw₀H : w₀ ∈ H := hW hw₀
  set ε : ℝ := min (ρ 0) (ρ 1) / 2 with hε
  have hε0 : 0 < ε := by have := lt_min (hρ 0) (hρ 1); positivity
  have hερ : ∀ i, ε < ρ i := by
    intro i
    have h0 : min (ρ 0) (ρ 1) ≤ ρ i := by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    have h1 := lt_min (hρ 0) (hρ 1)
    rw [hε]
    linarith
  set p : Fin 2 → ℂ := fun i => (x₀ i : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I with hp
  have hpim : ∀ i, (p i).im = ε / 2 := by intro i; simp [hp]
  have hpH : ∀ i, p i ∈ H := by
    intro i
    show 0 < (p i).im
    rw [hpim]; positivity
  have hseg : ∀ i, segment ℝ (p i) w₀ ⊆ H := fun i => hHc.segment_subset (hpH i) hw₀H
  have hsegc : ∀ i, IsCompact (segment ℝ (p i) w₀) := by
    intro i
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hδ : ∀ i, ∃ δ > 0, cthickening δ (segment ℝ (p i) w₀) ⊆ H := fun i =>
    (hsegc i).exists_cthickening_subset_open hHo (hseg i)
  choose δ hδ0 hδH using hδ
  set T : Fin 2 → Set ℂ := fun i => thickening (δ i) (segment ℝ (p i) w₀) with hT
  set B : Fin 2 → Set ℂ := fun i => ball (x₀ i : ℂ) ε ∩ H with hB
  set S : Set ℂ := points W ∪ (B 0 ∪ T 0) ∪ (B 1 ∪ T 1) with hS
  have hTo : ∀ i, IsOpen (T i) := fun i => isOpen_thickening
  have hBo : ∀ i, IsOpen (B i) := fun i => isOpen_ball.inter hHo
  have hSo : IsOpen S := (W.isOpen.union ((hBo 0).union (hTo 0))).union ((hBo 1).union (hTo 1))
  have hpB : ∀ i, p i ∈ B i := by
    intro i
    refine ⟨?_, hpH i⟩
    rw [mem_ball, dist_eq_norm]
    have : p i - (x₀ i : ℂ) = ((ε / 2 : ℝ) : ℂ) * Complex.I := by simp [hp]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hpT : ∀ i, p i ∈ T i := fun i =>
    self_subset_thickening (hδ0 i) _ (left_mem_segment ℝ _ _)
  have hwT : ∀ i, w₀ ∈ T i := fun i =>
    self_subset_thickening (hδ0 i) _ (right_mem_segment ℝ _ _)
  have hBT : ∀ i, IsConnected (B i ∪ T i) := by
    intro i
    have h1 : IsConnected (B i) :=
      ⟨⟨p i, hpB i⟩, ((convex_ball _ _).inter hHc).isPreconnected⟩
    have h2 : IsConnected (T i) :=
      ⟨⟨p i, hpT i⟩, ((convex_segment _ _).thickening _).isPreconnected⟩
    exact IsConnected.union ⟨p i, hpB i, hpT i⟩ h1 h2
  have hSc : IsConnected S := by
    have h1 : IsConnected (points W ∪ (B 0 ∪ T 0)) :=
      IsConnected.union ⟨w₀, hw₀, Or.inr (hwT 0)⟩ hc (hBT 0)
    exact IsConnected.union ⟨w₀, Or.inl hw₀, Or.inr (hwT 1)⟩ h1 (hBT 1)
  have hTH : ∀ i, closure (T i) ⊆ H := fun i =>
    (closure_thickening_subset_cthickening _ _).trans (hδH i)
  have hSH : S ⊆ H := by
    refine union_subset (union_subset hW (union_subset inter_subset_right ?_))
      (union_subset inter_subset_right ?_)
    · exact subset_closure.trans (hTH 0)
    · exact subset_closure.trans (hTH 1)
  have hTk : ∀ i, IsCompact (closure (T i)) := fun i =>
    ((hsegc i).cthickening).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hBk : ∀ i, IsCompact (closure (B i)) := fun i =>
    (isCompact_closedBall (x₀ i : ℂ) ε).of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall)
  have hSk : IsCompact (closure S) := by
    rw [hS, closure_union, closure_union, closure_union, closure_union]
    exact (hk.union ((hBk 0).union (hTk 0))).union ((hBk 1).union (hTk 1))
  have hreal : ∀ t : ℝ, (t : ℂ) ∉ H := fun t h => by
    have : (0 : ℝ) < (t : ℂ).im := h
    simp at this
  have hnear : ∀ t : ℝ, (t : ℂ) ∈ closure S → ∃ i, |t - x₀ i| < ρ i := by
    intro t ht
    have hball : ∀ i, (t : ℂ) ∈ closure (B i ∪ T i) → |t - x₀ i| < ρ i := by
      intro i hi'
      rw [closure_union] at hi'
      rcases hi' with h | h
      · have h' : (t : ℂ) ∈ closedBall (x₀ i : ℂ) ε :=
          closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall h
        rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] at h'
        exact h'.trans_lt (hερ i)
      · exact absurd (hTH i h) (hreal t)
    rw [hS, closure_union, closure_union] at ht
    rcases ht with (h | h) | h
    · exact hn t h
    · exact ⟨0, hball 0 h⟩
    · exact ⟨1, hball 1 h⟩
  have hint : ∀ i, x₀ i ∈ interior {x : ℝ | (x : ℂ) ∈ closure S} := by
    intro i
    refine mem_interior.2 ⟨ball (x₀ i) ε, ?_, isOpen_ball, mem_ball_self hε0⟩
    intro t ht
    have htb : (t : ℂ) ∈ closure (B i) := by
      have h1 : (t : ℂ) ∈ closure H := by
        rw [hH, Complex.closure_setOfPred_lt_im]
        simp
      have h2 : (t : ℂ) ∈ ball (x₀ i : ℂ) ε := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
        rwa [mem_ball, dist_eq_norm] at ht
      exact isOpen_ball.inter_closure ⟨h2, h1⟩
    refine closure_mono ?_ htb
    intro z hz
    fin_cases i
    · exact Or.inl (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inl hz)
  refine ⟨⟨hWin, ⟨S, hSo⟩, x₀ 0, x₀ 1, F, α⟩, rfl, rfl, ?_, ?_, hnear⟩
  · have hHr : IsRegion H := ⟨hHo, ⟨p 0, hpH 0⟩, hHc.isPreconnected⟩
    refine ⟨hA, hHr, Subset.rfl, ⟨hSo, hSc⟩, hSk, inter_subset_right, hSH, hne,
      hint 0, hint 1, hF, hi, hm, hl, ?_⟩
    intro x hx
    obtain ⟨i, hxi⟩ := hnear x hx
    refine ⟨ρ i - |x - x₀ i|, by linarith, inter_subset_right, ?_⟩
    intro t ht C hC hCk
    refine hb i t ?_ C hC hCk
    have h1 : |t - x| < ρ i - |x - x₀ i| := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |t - x₀ i| ≤ |t - x| + |x - x₀ i| := abs_sub_le _ _ _
      _ < ρ i := by linarith
  · exact fun z hz => Or.inl (Or.inl hz)

end IGBlueprint.Lib.N27_3
