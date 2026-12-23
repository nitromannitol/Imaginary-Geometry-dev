import IGBlueprint.Lib.N43_5FinGro
import IGBlueprint.Lib.N43_5FinTra
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 43.5: a harmonic function with small growth and no boundary values is zero

`vanish`: a harmonic function on the half-plane with at most logarithmic growth at every real point and at infinity, which tends to
zero off finitely many real points, is zero. `grows_chart`: the growth `Grows` gives the logarithmic growth along every bank chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin

/-- The inversion of the half-plane. -/
def ivt (w : ℂ) : ℂ := -w⁻¹

theorem ivt_mem {w : ℂ} (hw : w ∈ H) : ivt w ∈ H := by
  have h : 0 < w.im := hw
  have h0 : w ≠ 0 := by rintro rfl; simp at h
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h0)

theorem ivt_ivt (w : ℂ) : ivt (ivt w) = w := by unfold ivt; rw [inv_neg, inv_inv, neg_neg]

theorem ne_zero_of_H {w : ℂ} (hw : w ∈ H) : w ≠ 0 := by
  rintro rfl
  exact lt_irrefl (0 : ℝ) (show 0 < (0 : ℂ).im from hw)

theorem differentiableOn_ivt : DifferentiableOn ℂ ivt H := fun _ hw =>
  (differentiableAt_inv (ne_zero_of_H hw)).neg.differentiableWithinAt

theorem harmonic_comp {D : ℂ → ℝ} (hD : Harmonic H D) {f : ℂ → ℂ} {A : Set ℂ} (hA : IsOpen A) (hf : DifferentiableOn ℂ f A)
    (hm : MapsTo f A H) : Harmonic A (D ∘ f) := fun w hw =>
  N4_1.harmonicAt_comp (hD _ (hm hw)) (hf.analyticAt (hA.mem_nhds hw))

theorem chartBound_mono {f : ℂ → ℝ} {r s : ℝ} (h : chartBound f r) (hs : s ≤ r) : chartBound f s := fun u hu =>
  h u ⟨hu.1, hu.2.trans_le hs⟩

theorem isOpen_halfDisk (r : ℝ) : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem shift_mem {w : ℂ} (hw : w ∈ H) (x : ℝ) : w + x ∈ H := by
  have h : 0 < w.im := hw
  show 0 < (w + x).im
  simpa using h

theorem tendsto_shift (x y : ℝ) : Tendsto (fun w : ℂ => w + x) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := by
  have h := N30_4Fin.tendsto_add_real y x
  rw [add_comm x y] at h
  exact h.congr fun w => add_comm _ _

/-- A finite exceptional set is removed. -/
theorem remove {D : ℂ → ℝ} (hD : Harmonic H D) {E : Set ℝ} (hE : E.Finite) (h0 : ∀ x ∉ E, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0)) {x : ℝ}
    (hc : ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r) : Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, hb⟩ := hc
  obtain ⟨ε, hε, hεE⟩ := Metric.isOpen_iff.1 (hE.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl x (fun h => h.2 rfl)
  have hs : 0 < min r ε := lt_min hr hε
  have h1 := N26_2.removable_access (min r ε) hs (fun w => D (w + x))
    (harmonic_comp hD (isOpen_halfDisk _) (differentiableOn_id.add_const _) fun w hw => shift_mem hw.1 x)
    (chartBound_mono hb (min_le_left _ _)) 0 ⟨by linarith, hs⟩ (fun y hy hy0 => by
      refine (h0 (y + x) fun hE' => ?_).comp (tendsto_shift x y)
      refine hεE (?_ : y + x ∈ ball x ε) ⟨hE', fun h => hy0 (by simpa using h)⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right]
      exact (abs_lt.2 hy).trans_le (min_le_right _ _))
  have h2 := N30_4Fin.tendsto_add_real x (-x)
  rw [neg_add_cancel, Complex.ofReal_zero] at h2
  have h3 := h1.1
  rw [Complex.ofReal_zero] at h3
  refine (h3.comp h2).congr fun w => ?_
  show D (((-x : ℝ) : ℂ) + w + x) = D w
  congr 1; push_cast; ring

/-- With zero boundary values on the real line, the function is bounded near the real line. -/
theorem bounded_two {D : ℂ → ℝ} (hD : Harmonic H D) (h0 : ∀ x : ℝ, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ C : ℝ, ∀ w ∈ H, ‖w‖ ≤ 1 → |D w| ≤ C := by
  obtain ⟨u, h1, h2, -⟩ := N30_4Fin.odd_of_tendsto (R := 3) (hD.mono fun w hw => hw.1) (fun y _ => h0 y) (u := 2) ⟨by norm_num, by norm_num⟩
  have hc : ContinuousOn u (closedBall 0 1) := fun w hw =>
    (h1 w (closedBall_subset_ball (by norm_num) hw)).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine ⟨C, fun w hw hw1 => ?_⟩
  have h3 := hC w (mem_closedBall_zero_iff.2 hw1)
  rwa [h2 (mem_halfDisk.2 ⟨hw, by linarith⟩), Real.norm_eq_abs] at h3

/-- **No harmonic function without boundary values and with logarithmic growth.** -/
theorem vanish {D : ℂ → ℝ} (hD : Harmonic H D) {E : Set ℝ} (hE : E.Finite) (h0 : ∀ x ∉ E, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0))
    (hc : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r) (hi : ∃ r : ℝ, 0 < r ∧ chartBound (D ∘ ivt) r) :
    ∀ w ∈ H, D w = 0 := by
  have h1 : ∀ x : ℝ, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := fun x => remove hD hE h0 (hc x)
  have hD' : Harmonic H (D ∘ ivt) := harmonic_comp hD QuantumZipper.isOpen_H differentiableOn_ivt fun w hw => ivt_mem hw
  have h2 : ∀ x ∉ ({0} : Set ℝ), Tendsto (D ∘ ivt) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    refine (h1 (-x⁻¹)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h := (continuousAt_inv₀ hx0).neg.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      rw [show ((-x⁻¹ : ℝ) : ℂ) = -(x : ℂ)⁻¹ by push_cast; rfl]
      exact h
    · filter_upwards [self_mem_nhdsWithin] with w hw using ivt_mem hw
  have h3 : ∀ x : ℝ, Tendsto (D ∘ ivt) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x => by
    by_cases hx : x ∈ ({0} : Set ℝ)
    · obtain rfl : x = 0 := hx
      refine remove hD' (finite_singleton 0) h2 ?_
      obtain ⟨r, hr, h⟩ := hi
      refine ⟨r, hr, ?_⟩
      rw [show (fun w : ℂ => (D ∘ ivt) (w + ((0 : ℝ) : ℂ))) = D ∘ ivt from funext fun w => by rw [Complex.ofReal_zero, add_zero]]
      exact h
    · exact h2 x hx
  obtain ⟨C, hC⟩ := bounded_two hD h1
  obtain ⟨C', hC'⟩ := bounded_two hD' h3
  have hb : Bornology.IsBounded (D '' H) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max C C', ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [Real.norm_eq_abs]
    rcases le_total ‖w‖ 1 with h | h
    · exact (hC w hw h).trans (le_max_left _ _)
    · have h4 := hC' (ivt w) (ivt_mem hw) (by
        unfold ivt; rw [norm_neg, norm_inv]; exact inv_le_one_of_one_le₀ h)
      rw [comp_apply, ivt_ivt] at h4
      exact h4.trans (le_max_right _ _)
  have h5 := InteractingSLE.eqOn_of_tendsto_sub_H (u := D) (w := fun _ => 0) ∅ hD
    (fun w _ => InnerProductSpace.harmonicAt_const _) hb
    ((Bornology.isBounded_singleton (x := (0 : ℝ))).subset (by rintro _ ⟨w, -, rfl⟩; rfl)) fun t _ => by
      simp only [sub_zero]
      exact h1 t
  exact fun w hw => h5 hw

/-! ### The growth along a chart -/

theorem inv_cay {w : ℂ} (hw : w ∈ H) : invCayley (N26_2.cay w) = w := by
  have h5 : w + Complex.I ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
    have h2 : 0 < w.im := hw
    linarith
  have h2 : 1 - N26_2.cay w = 2 * Complex.I / (w + Complex.I) := by
    unfold N26_2.cay; field_simp; ring
  have h3 : 1 + N26_2.cay w = 2 * w / (w + Complex.I) := by
    unfold N26_2.cay; field_simp; ring
  unfold invCayley
  rw [h2, h3]
  field_simp

/-- **The growth of the mean along a bank chart.** -/
theorem grows_chart {S : Set ℂ} {M : HField} (h : Grows S M) {g : ℂ → ℂ} {r : ℝ} (hg : bankChart (H \ S) r g) :
    chartBound (hvalue M ∘ g) r := by
  have e : D \ (invCayley ⁻¹' (S ∩ H)) = D \ (invCayley ⁻¹' S) := by
    ext w
    refine and_congr_right fun hw => not_congr ⟨fun h => h.1, fun h => ⟨h, im_pos_invCayley (mem_ball_zero_iff.1 hw)⟩⟩
  have h1 := N29_8Fin.bankChart_cay hg
  have h2 : bankChart (D \ (invCayley ⁻¹' S)) r (N26_2.cay ∘ g) := by rw [← e]; exact h1
  intro u hu
  obtain ⟨C, hC, h3⟩ := (N26_2.diskClause h).2 _ _ h2 u hu
  refine ⟨C, hC, fun z hz => ?_⟩
  have h4 := h3 z hz
  have hH : g z ∈ H := (hg.2.2.2.1 ⟨hz.1, ball_subset_ball hu.2.le hz.2⟩).1
  simp only [comp_apply] at h4 ⊢
  rwa [inv_cay hH] at h4

end IGBlueprint.Lib.N43_5Fin
