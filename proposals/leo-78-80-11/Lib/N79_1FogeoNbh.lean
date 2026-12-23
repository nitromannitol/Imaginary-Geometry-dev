import IGBlueprint.Lib.N79_1FogeoLft
import IGBlueprint.Lib.N29_6FinTip
import IGBlueprint.Lib.N29_6Separation

/-!
# `GeoStep` of 79.1, part 5: the cover map near a point of the boundary

`local_onto`: near a boundary point all of whose neighbours go to a set `A`, a small connected set off `A` which meets the image of the cover map lies in it.
`sheet_near`: near each boundary point except the last closing point, the cover map runs on one sheet of the stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_6Fin (off face exists_bank long_of_mem)

variable {e : PlaneRay}

theorem half_closed : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im

theorem local_onto (hg : e.generated) {A : Set ℂ} (hA : ∀ w ∈ A, w ∉ Dm e) {θ δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ x ∈ Ioo (θ - δ) (θ + δ), Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ A) :
    ∃ ρ > 0, ∃ ε > 0, ∀ C : Set ℂ, IsPreconnected C → C ⊆ ball (Psi e 1 (θ : ℂ)) ρ → (∀ w ∈ C, w ∉ A) →
      (∃ y ∈ H, dist y (θ : ℂ) < ε ∧ Psi e 1 y ∈ C) → C ⊆ Dm e := by
  set z₀ := Psi e 1 (θ : ℂ) with hz₀
  have pick : ∀ {x y : ℝ}, x < y → Ioo x y ⊆ Ioo (θ - δ) (θ + δ) → ∃ u ∈ Ioo x y, Psi e 1 (u : ℂ) ≠ z₀ := fun {x y} hxy hs => by
    by_contra hc
    push Not at hc
    exact not_const hg hxy z₀ fun u hu => ⟨(hb u (hs hu)).1, hc u hu⟩
  obtain ⟨θ₁, h1, n1⟩ := pick (show θ - δ < θ by linarith) (Ioo_subset_Ioo le_rfl (by linarith))
  obtain ⟨θ₂, h2, n2⟩ := pick (show θ < θ + δ by linarith) (Ioo_subset_Ioo (by linarith) le_rfl)
  set B : Set ℂ := Icc θ₁ θ₂ ×ℂ Icc 0 1 with hB
  have hBc : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
  have hreal : ∀ y ∈ B, y.im = 0 → ∃ x ∈ Icc θ₁ θ₂, y = (x : ℂ) ∧ Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ A := fun y hy h0 => by
    have hx : y.re ∈ Icc θ₁ θ₂ := hy.1
    have := hb y.re ⟨h1.1.trans_le hx.1, hx.2.trans_lt h2.2⟩
    exact ⟨y.re, hx, Complex.ext (by simp) (by simpa using h0), this⟩
  have hc : ContinuousOn (Psi e 1) B := fun y hy => by
    have hv : Vis e 1 y := by
      rcases (show (0 : ℝ) ≤ y.im from hy.2.1).lt_or_eq with h | h
      · exact vis_of_pos hg 1 h
      · obtain ⟨x, -, rfl, h3, -⟩ := hreal y hy h.symm; exact h3
    exact (Psi_cont hg hv).mono fun w hw => hw.2.1
  set E : Set ℂ := B ∩ {y | y.re = θ₁ ∨ y.re = θ₂ ∨ y.im = 1} with hE
  have hEc : IsCompact (Psi e 1 '' E) := by
    refine (hBc.inter_right ?_).image_of_continuousOn (hc.mono inter_subset_left)
    exact (isClosed_eq Complex.continuous_re continuous_const).union
      ((isClosed_eq Complex.continuous_re continuous_const).union (isClosed_eq Complex.continuous_im continuous_const))
  have hzA : z₀ ∈ A := (hb θ ⟨by linarith, by linarith⟩).2
  have hzE : z₀ ∉ Psi e 1 '' E := by
    rintro ⟨y, ⟨hy, hy'⟩, he⟩
    rcases (show (0 : ℝ) ≤ y.im from hy.2.1).lt_or_eq with h | h
    · exact hA _ hzA (he ▸ mem_Dm hg h)
    · obtain ⟨x, -, rfl, -⟩ := hreal y hy h.symm
      rcases hy' with h3 | h3 | h3
      · rw [Complex.ofReal_re] at h3; exact n1 (h3 ▸ he)
      · rw [Complex.ofReal_re] at h3; exact n2 (h3 ▸ he)
      · rw [Complex.ofReal_im] at h3; exact zero_ne_one h3
  obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 hEc.isClosed.isOpen_compl z₀ hzE
  set U : Set ℂ := Ioo θ₁ θ₂ ×ℂ Ioo 0 1 with hU
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hUH : U ⊆ H := fun y hy => hy.2.1
  have hUi : IsOpen (Psi e 1 '' U) := QuantumZipper.CA.isOpen_image_of_injOn' hUo ((Psi_diff hg 1).mono hUH) ((Psi_inj hg 1).mono hUH)
  have hBi : IsOpen (Psi e 1 '' B)ᶜ := (hBc.image_of_continuousOn hc).isClosed.isOpen_compl
  have hUB : U ⊆ B := fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  refine ⟨ρ, hρ, min 1 (min (θ - θ₁) (θ₂ - θ)), lt_min one_pos (lt_min (by linarith [h1.2]) (by linarith [h2.1])), fun C hC hCρ hCA hm => ?_⟩
  obtain ⟨y, hyH, hyd, hyC⟩ := hm
  have hsub : C ⊆ Psi e 1 '' U ∪ (Psi e 1 '' B)ᶜ := by
    intro w hw
    by_cases hwB : w ∈ Psi e 1 '' B
    · obtain ⟨u, hu, rfl⟩ := hwB
      left
      have hu1 : u ∉ E := fun h => h3 (hCρ hw) ⟨u, h, rfl⟩
      have hu0 : u.im ≠ 0 := fun h => by
        obtain ⟨x, -, rfl, -, h4⟩ := hreal u hu h
        exact hCA _ hw h4
      have a1 : u.re ∈ Icc θ₁ θ₂ := hu.1
      have a2 : u.im ∈ Icc (0 : ℝ) 1 := hu.2
      refine ⟨u, ⟨⟨lt_of_le_of_ne a1.1 fun h => hu1 ⟨hu, Or.inl h.symm⟩, lt_of_le_of_ne a1.2 fun h => hu1 ⟨hu, Or.inr (Or.inl h)⟩⟩,
        lt_of_le_of_ne a2.1 (Ne.symm hu0), lt_of_le_of_ne a2.2 fun h => hu1 ⟨hu, Or.inr (Or.inr h)⟩⟩, rfl⟩
    · exact Or.inr hwB
  have hdis : Disjoint (Psi e 1 '' U) (Psi e 1 '' B)ᶜ := disjoint_compl_right_iff_subset.2 (image_mono hUB)
  have hre : |y.re - θ| < min 1 (min (θ - θ₁) (θ₂ - θ)) := by
    refine lt_of_le_of_lt ?_ hyd
    have := Complex.abs_re_le_norm (y - θ); rwa [Complex.sub_re, Complex.ofReal_re, ← dist_eq_norm] at this
  have him : |y.im| < min 1 (min (θ - θ₁) (θ₂ - θ)) := by
    refine lt_of_le_of_lt ?_ hyd
    have := Complex.abs_im_le_norm (y - θ); rwa [Complex.sub_im, Complex.ofReal_im, sub_zero, ← dist_eq_norm] at this
  have h4 := abs_lt.1 (hre.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h5 := abs_lt.1 (hre.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have h6 := abs_lt.1 (him.trans_le (min_le_left _ _))
  have hyU : y ∈ U := ⟨⟨by linarith [h4.1], by linarith [h5.2]⟩, hyH, h6.2⟩
  have h7 := hC.subset_left_of_subset_union hUi hBi hdis hsub ⟨_, hyC, y, hyU, rfl⟩
  intro w hw
  obtain ⟨u, hu, rfl⟩ := h7 hw
  exact mem_Dm hg (hUH hu)

/-! ### The banks -/

theorem cpt_shift (x : ℝ) (k : ℤ) : cpt (x - 2 * π * k) = cpt x := by
  show pt (cis _) = pt (cis _)
  have := N28_1Fin.cis_add_turn x (-k)
  rw [← this]; congr 2; push_cast; ring

theorem vis_iff {x : ℝ} : Vis e 1 (x : ℂ) ↔ e.inv 1 (cpt x) ≠ pt 0 := by
  unfold Vis
  rw [exp_real, Complex.ofReal_im]
  exact ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

/-- The interior points of the banks are visible. -/
theorem vis_bank (he : Fine e) (hX : e.X 1 ∈ Ioo 0 (2 * π)) {x : ℝ} (hx : x + e.U 1 ∈ Ioo 0 (2 * π)) (hne : x + e.U 1 ≠ 2 * π - e.X 1) :
    Vis e 1 (x : ℂ) := by
  rw [vis_iff]
  have key : ∀ (s : Side) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 → off e 1 s u = x + e.U 1 → e.inv 1 (cpt x) ≠ pt 0 := fun s u hu h => by
    obtain ⟨T, hB⟩ := exists_bank he.good (long_of_mem hX s)
    have h1 := hB.val u hu
    unfold face at h1
    rw [h, add_sub_cancel_right] at h1
    rw [h1]
    exact fun h2 => he.ne _ (OnePoint.coe_injective h2)
  have h0 := hX.1
  have h2 := hX.2
  rcases lt_or_gt_of_ne hne with h | h
  · refine key .right (1 - (x + e.U 1) / (2 * π - e.X 1)) ⟨?_, ?_⟩ ?_
    · rw [sub_pos, div_lt_one (by linarith)]; exact h
    · linarith [div_pos hx.1 (show 0 < 2 * π - e.X 1 by linarith)]
    · have h3 : 2 * π - e.X 1 ≠ 0 := by linarith
      show 2 * π - e.X 1 + (1 - (x + e.U 1) / (2 * π - e.X 1)) * (e.X 1 - 2 * π) = _
      field_simp; ring
  · refine key .left ((x + e.U 1 - (2 * π - e.X 1)) / e.X 1) ⟨div_pos (by linarith) h0, ?_⟩ ?_
    · rw [div_lt_one h0]; linarith [hx.2]
    · show 2 * π - e.X 1 + (x + e.U 1 - (2 * π - e.X 1)) / e.X 1 * (e.X 1 - 0) = _
      rw [sub_zero, div_mul_cancel₀ _ h0.ne']; ring

/-- The points of the sheet `j` of the stub. -/
def Sheet (e : PlaneRay) (j : ℤ) : Set ℂ := {w | ∃ c ≤ 1, deck j (e.tipLog c) = w}

theorem deck_deck' (i j : ℤ) (z : ℂ) : deck i (deck j z) = deck (i + j) z := N29_7Fin.deck_deck i j z

theorem cis_v (e : PlaneRay) : cis (e.v 1) = cis (-e.U 1 + (2 * π - e.X 1)) := by
  have h := N29_6Fin.cis_add
  unfold PlaneRay.v PlaneRay.w
  rw [show -fracTurn (e.U 1) - e.X 1 = -fracTurn (e.U 1) + -e.X 1 by ring, h, N29_1.cis_neg_fracTurn, ← h,
    ← N28_1Fin.cis_add_turn (-e.U 1 + -e.X 1) 1]
  congr 1; push_cast; ring

/-- **Near a point which is not the last closing point, the cover map runs on one sheet.** -/
theorem sheet_near (he : Fine e) (hX : e.X 1 ∈ Ioo 0 (2 * π)) {θ : ℝ} (hθ : cis θ ≠ cis (e.v 1)) :
    ∃ j : ℤ, ∃ δ > 0, ∀ x ∈ Ioo (θ - δ) (θ + δ), Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ Sheet e j := by
  have hpi := Real.two_pi_pos
  -- the value at a shifted point
  have low : ∀ (x : ℝ) (k : ℤ), x - 2 * π * k + e.U 1 ∈ Ioo 0 (2 * π - e.X 1) → Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ Sheet e (-k) := by
    intro x k hx
    have hv := vis_bank he hX (x := x - 2 * π * k) ⟨hx.1, by linarith [hx.2, hX.1]⟩ hx.2.ne
    obtain ⟨c, h1, -, h3⟩ := bank_lower he hv hx
    refine ⟨by rw [vis_iff] at hv ⊢; rwa [cpt_shift] at hv, c, h1.1, ?_⟩
    rw [psi_shift] at h3
    rw [← h3, deck_deck', neg_add_cancel, deck0]
  have upp : ∀ (x : ℝ) (k : ℤ), x - 2 * π * k + e.U 1 ∈ Ioo (2 * π - e.X 1) (2 * π) → Vis e 1 (x : ℂ) ∧ Psi e 1 (x : ℂ) ∈ Sheet e (-k - 1) := by
    intro x k hx
    have hv := vis_bank he hX (x := x - 2 * π * k) ⟨by linarith [hx.1, hX.2], hx.2⟩ hx.1.ne'
    obtain ⟨c, h1, -, h3⟩ := bank_upper he hv hx
    refine ⟨by rw [vis_iff] at hv ⊢; rwa [cpt_shift] at hv, c, h1.1, ?_⟩
    rw [psi_shift] at h3
    have h4 : deck k (Psi e 1 (x : ℂ)) = deck (-1) (e.tipLog c) := by
      rw [h3]; simp only [deck, fullTurn]; push_cast; ring
    have h5 := congrArg (deck (-k)) h4
    rw [deck_deck', deck_deck', neg_add_cancel, deck0] at h5
    rw [h5]; rfl
  set k : ℤ := ⌊(θ + e.U 1) / (2 * π)⌋ with hk
  have k1 : 2 * π * k ≤ θ + e.U 1 := by
    have := Int.floor_le ((θ + e.U 1) / (2 * π)); rw [le_div_iff₀ hpi] at this; linarith
  have k2 : θ + e.U 1 < 2 * π * k + 2 * π := by
    have := Int.lt_floor_add_one ((θ + e.U 1) / (2 * π)); rw [div_lt_iff₀ hpi] at this; linarith
  set u := θ - 2 * π * k + e.U 1 with hu
  have hune : u ≠ 2 * π - e.X 1 := fun h => hθ (by
    rw [cis_v, ← N28_1Fin.cis_add_turn (-e.U 1 + (2 * π - e.X 1)) k, ← h, hu]; congr 1; ring)
  have h0 := hX.1
  have h2 := hX.2
  rcases (show 0 ≤ u by linarith).lt_or_eq with hu0 | hu0
  · rcases lt_or_gt_of_ne hune with h | h
    · refine ⟨-k, min u (2 * π - e.X 1 - u), lt_min hu0 (by linarith), fun x hx => low x k ⟨?_, ?_⟩⟩
      · linarith [hx.1, min_le_left u (2 * π - e.X 1 - u)]
      · linarith [hx.2, min_le_right u (2 * π - e.X 1 - u)]
    · refine ⟨-k - 1, min (u - (2 * π - e.X 1)) (2 * π - u), lt_min (by linarith) (by linarith), fun x hx => upp x k ⟨?_, ?_⟩⟩
      · linarith [hx.1, min_le_left (u - (2 * π - e.X 1)) (2 * π - u)]
      · linarith [hx.2, min_le_right (u - (2 * π - e.X 1)) (2 * π - u)]
  · -- the tip
    refine ⟨-k, min (2 * π - e.X 1) (e.X 1), lt_min (by linarith) h0, fun x hx => ?_⟩
    have a1 := min_le_left (2 * π - e.X 1) (e.X 1)
    have a2 := min_le_right (2 * π - e.X 1) (e.X 1)
    rcases lt_trichotomy x θ with h | h | h
    · have := upp x (k - 1) (by push_cast; exact ⟨by linarith [hx.1], by linarith⟩)
      rwa [show -(k - 1) - 1 = -k by ring] at this
    · have hx' : ((x - 2 * π * k : ℝ) : ℂ) = ((-e.U 1 : ℝ) : ℂ) := by congr 1; linarith
      have hv := vis_tip he.gen he.ne 1
      have hp := Psi_tip e 1
      rw [← hx'] at hv hp
      refine ⟨by rw [vis_iff] at hv ⊢; rwa [cpt_shift] at hv, 1, le_rfl, ?_⟩
      rw [psi_shift] at hp
      rw [← hp, deck_deck', neg_add_cancel, deck0]
    · exact low x k ⟨by linarith, by linarith [hx.2]⟩

end IGBlueprint.Lib.N79_1Fogeo
