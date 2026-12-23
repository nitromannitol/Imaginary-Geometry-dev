import IGBlueprint.Lib.ExtMillerWuRd

/-!
# Miller–Wu, intersection dimension: one piece of a finite cover carries the windows
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

theorem frequently_exists_finset {ι : Type*} {t : Finset ι} {P : ℕ → ι → Prop}
    (h : ∃ᶠ n in atTop, ∃ x ∈ t, P n x) : ∃ x ∈ t, ∃ᶠ n in atTop, P n x := by
  by_contra hc
  push Not at hc
  refine h ?_
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hc x hx] with n hn ⟨x, hx, hp⟩
  exact hn x hx hp

/-- **One piece of the cover carries a fixed part of the windows.** -/
theorem select {φ : ℝ → ℂ} {h : ℂ → ℂ} {α η a c₀ L₀ b R : ℝ} (hφ : ContinuousOn φ (Icc 4 5)) (hb : 0 < b) (hc₀ : 0 < c₀)
    (hclose : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc (4 : ℝ) 5, ∀ x' ∈ Icc (4 : ℝ) 5, ∀ y : ℝ, 0 < y → y < δ → |x - x'| < δ →
      dist (h (zp x y)) (φ x') < ε) (hWin : ∃ᶠ n : ℕ in atTop, Win h α η a 4 5 c₀ L₀ b R (1 / ((n : ℝ) + 1)))
    {ι : Type*} (Q : ι → ℝ → ℝ → Prop) (hQ : ∀ x ∈ Icc (4 : ℝ) 5, b / 2 ≤ (φ x).im → ∃ i, ∃ δ > 0, Q i x δ) :
    ∃ (i : ι) (x δ c₀' : ℝ), 0 < δ ∧ Q i x δ ∧ 0 < c₀' ∧ ∃ᶠ n : ℕ in atTop, ∃ (y : ℝ) (S S' : Finset ℕ) (l r w : ℕ → ℝ),
      0 < y ∧ y ≤ 1 / ((n : ℝ) + 1) ∧
      Fam α η 4 5 c₀ L₀ (1 / ((n : ℝ) + 1)) S l r w (fun i j => ek a (h (zp (l i) y)) (h (zp (l j) y))) ∧ S' ⊆ S ∧
      c₀' ≤ ∑ i ∈ S', w i ∧ (∀ i ∈ S', ∀ j ∈ S', r i - l i = r j - l j) ∧
      ∀ i ∈ S', r i - l i ≤ 1 / ((n : ℝ) + 1) ∧ Icc (l i) (r i) ⊆ Icc (x - δ) (x + δ) ∧ ∀ t ∈ Icc (l i) (r i), b / 2 ≤ (φ t).im := by
  classical
  set X : Set ℝ := {x ∈ Icc (4 : ℝ) 5 | b / 2 ≤ (φ x).im} with hX
  have hXc : IsCompact X := by
    have h1 : ContinuousOn (fun x => (φ x).im) (Icc 4 5) := Complex.continuous_im.comp_continuousOn hφ
    exact isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) fun x hx => hx.1
  choose! ι' δ' hδ' hQ' using fun x (hx : x ∈ X) => hQ x hx.1 hx.2
  obtain ⟨t, htX, htc⟩ := hXc.elim_nhds_subcover (fun x => ball x (δ' x / 2)) fun x hx => ball_mem_nhds _ (half_pos (hδ' x hx))
  obtain ⟨lam, hlam, hlam'⟩ : ∃ lam > 0, ∀ x ∈ t, lam ≤ δ' x / 2 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    · refine ⟨t.inf' hne fun x => δ' x / 2, ?_, fun x hx => Finset.inf'_le _ hx⟩
      rw [gt_iff_lt, Finset.lt_inf'_iff]
      exact fun x hx => half_pos (hδ' x (htX x hx))
  obtain ⟨δb, hδb, hcl⟩ := hclose (b / 2) (half_pos hb)
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < min lam δb :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const (lt_min hlam hδb)
  have key : ∃ᶠ n : ℕ in atTop, ∃ x ∈ t, ∃ (y : ℝ) (S S' : Finset ℕ) (l r w : ℕ → ℝ), 0 < y ∧ y ≤ 1 / ((n : ℝ) + 1) ∧
      Fam α η 4 5 c₀ L₀ (1 / ((n : ℝ) + 1)) S l r w (fun i j => ek a (h (zp (l i) y)) (h (zp (l j) y))) ∧ S' ⊆ S ∧
      c₀ / (t.card + 1) ≤ ∑ i ∈ S', w i ∧ (∀ i ∈ S', ∀ j ∈ S', r i - l i = r j - l j) ∧
      ∀ i ∈ S', r i - l i ≤ 1 / ((n : ℝ) + 1) ∧ Icc (l i) (r i) ⊆ Icc (x - δ' x) (x + δ' x) ∧
        ∀ t ∈ Icc (l i) (r i), b / 2 ≤ (φ t).im := by
    refine (hWin.and_eventually hn1).mono fun n ⟨⟨y, S, l, r, w, hy, hyn, hF, hS⟩, hn⟩ => ?_
    have hn2 := hn.trans_le (min_le_left _ _)
    have hn3 := hn.trans_le (min_le_right _ _)
    have him : ∀ i ∈ S, ∀ x' ∈ Icc (l i) (r i), x' ∈ X := fun i hi x' hx' => by
      have h1 := (hS i hi).1
      have h2 := hF.lo i hi
      have h3 := hF.hi i hi
      have h4 : x' ∈ Icc (4 : ℝ) 5 := ⟨h2.trans hx'.1, hx'.2.trans h3⟩
      refine ⟨h4, ?_⟩
      have h5 := hcl (l i) ⟨h2, by linarith [hx'.1, hx'.2]⟩ x' h4 y hy (by linarith) (by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx'.1])]; linarith [hx'.2])
      rw [dist_eq_norm] at h5
      have h6 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h5)).2
      rw [Complex.sub_im] at h6
      linarith [h1.2.1]
    have hpick : ∀ i ∈ S, ∃ x ∈ t, l i ∈ ball x (δ' x / 2) := fun i hi => by
      have := htc (him i hi (l i) ⟨le_rfl, (hF.lr i hi).le⟩)
      simpa using this
    choose! j hjt hj using hpick
    have hsum : ∑ x ∈ t, ∑ i ∈ S with j i = x, w i = ∑ i ∈ S, w i := Finset.sum_fiberwise_of_maps_to hjt _
    obtain ⟨x, hx, hxw⟩ : ∃ x ∈ t, c₀ / (t.card + 1) ≤ ∑ i ∈ S with j i = x, w i := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ x ∈ t, ∑ i ∈ S with j i = x, w i ≤ t.card • (c₀ / (t.card + 1)) :=
        Finset.sum_le_card_nsmul _ _ _ fun x hx => (hcon x hx).le
      rw [hsum, nsmul_eq_mul] at h1
      have h2 := hF.mass.trans h1
      have h3 : (t.card : ℝ) * (c₀ / (t.card + 1)) < c₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    refine ⟨x, hx, y, S, S.filter fun i => j i = x, l, r, w, hy, hyn, hF, Finset.filter_subset _ _, hxw,
      fun i hi i' hi' => (hS i (Finset.mem_filter.1 hi).1).2 i' (Finset.mem_filter.1 hi').1, fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    have h1 := (hS i hi1).1.1
    have h2 := hj i hi1
    rw [hi2, mem_ball, Real.dist_eq, abs_lt] at h2
    have h3 := hlam' x hx
    exact ⟨h1, fun s hs => ⟨by linarith [hs.1, hδ' x (htX x hx)], by linarith [hs.2]⟩, fun s hs => (him i hi1 s hs).2⟩
  obtain ⟨x, hx, hx'⟩ := frequently_exists_finset key
  exact ⟨ι' x (htX x hx), x, δ' x, c₀ / (t.card + 1), hδ' x (htX x hx), hQ' x (htX x hx), by positivity, hx'⟩

end IGBlueprint.Lib.ExtMillerWu
