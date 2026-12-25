import IGBlueprint.Lib.RingStrandsLocDef

/-!
# Localisation: seats near the tip

`tipSeats` is the piece `TipSeats`: at one of the two sides of the tip point take `m` points with equal spacing in a short interval
of the bank, at a small height. The map to the plane is open there, so near every such point there is a seat.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N27_1Fin (Bk Lb Rb bk_sub exists_times line_tendsto)
open IGBlueprint.Lib.N24_3Fin (Hull capOf F hull_trace capOf_trace mapOf_trace)
open IGBlueprint.Lib.N29_7Fin (Psi Vis)
open IGBlueprint.Lib.N27_1Q14 (chE)

/-- One bank contains a short interval at the tip point. -/
theorem exists_bank_near (e : PlaneRay) {ρ : ℝ} (hρ : ρ ≤ π) :
    ∃ (d : Side) (a : ℝ), Ioo a (a + ρ) ⊆ Bk d e 0 ∧ ∀ x ∈ Ioo a (a + ρ), |x + e.U 0| < ρ := by
  rcases le_total π (e.X 0) with h | h
  · refine ⟨.left, -e.U 0 - ρ, fun x hx => ?_, fun x hx => abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩⟩
    show x + e.U 0 ∈ Ioo (-e.X 0) 0
    constructor <;> linarith [hx.1, hx.2]
  · refine ⟨.right, -e.U 0, fun x hx => ?_, fun x hx => abs_lt.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩⟩
    show x + e.U 0 ∈ Ioo 0 (2 * π - e.X 0)
    constructor <;> linarith [hx.1, hx.2]

/-- Near the tip point the images are near the tip, and the times of the bank points are near zero. -/
theorem exists_near {e : PlaneRay} (he : N29_7Fin.Fine e) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, (∀ y : ℂ, 0 ≤ y.im → ‖y + e.U 0‖ < ρ → Complex.exp (Psi e 0 y) ∈ ball (e.η 0) ε) ∧
      ∀ (d : Side) (x : ℝ), x ∈ Bk d e 0 → |x + e.U 0| < ρ → ∃ r ∈ Icc (-ε) 0, Psi e 0 (x : ℂ) = e.tipLog r := by
  have hc := N29_7Fin.Psi_cont he.gen (N29_7Fin.vis_tip he.gen he.ne 0)
  have h1 : ContinuousWithinAt (fun y => Complex.exp (Psi e 0 y)) {z | 0 ≤ z.im} ((-e.U 0 : ℝ) : ℂ) := hc.cexp
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.continuousWithinAt_iff.1 h1 ε hε
  obtain ⟨T, hT, -, -⟩ := exists_times he 0
  have h2 : Tendsto (fun x : ℝ => e.tipLog (T x)) (𝓝[Rb e 0 ∪ Lb e 0] (-e.U 0)) (𝓝 (e.tipLog 0)) := by
    have h3 : Tendsto (fun x : ℝ => Psi e 0 (x : ℂ)) (𝓝[Rb e 0 ∪ Lb e 0] (-e.U 0)) (𝓝 (e.tipLog 0)) := by
      rw [← N29_7Fin.Psi_tip e 0]
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => by simp⟩)
      exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hT x hx).2.1
  have h4 := line_tendsto he.line h2
  have h5 := h4 (Ioi_mem_nhds (show -ε < 0 by linarith))
  obtain ⟨ρ₂, hρ₂, h5⟩ := Metric.mem_nhdsWithin_iff.1 h5
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun y hy hyρ => ?_, fun d x hx hxρ => ?_⟩
  · have h6 := h1 (x := y) hy (by
      rw [dist_eq_norm]; push_cast; rw [sub_neg_eq_add]; exact hyρ.trans_le (min_le_left _ _))
    rw [N29_7Fin.Psi_tip, he.exp] at h6
    exact mem_ball.2 h6
  · have h7 := h5 ⟨mem_ball.2 (by
      rw [Real.dist_eq, sub_neg_eq_add]; exact hxρ.trans_le (min_le_right _ _)), bk_sub hx⟩
    exact ⟨T x, ⟨(show -ε < T x from h7).le, (hT x (bk_sub hx)).2.2⟩, (hT x (bk_sub hx)).2.1⟩

/-- **Piece 1c.** -/
theorem tipSeats : TipSeats := by
  intro e he m Λ ε hΛ hε Y hY
  have hdc := dc_pos
  have hH := hull_trace (he.gen 0) le_rfl
  have hc : capOf (e.trace 0) = 0 := capOf_trace (he.gen 0) le_rfl
  obtain ⟨ρ₀, hρ₀, hplace, htime⟩ := exists_near he hε
  have hpi := Real.pi_gt_three
  -- the interval, the spacing and the height
  set ρ : ℝ := min 1 (ρ₀ / 2) with hρ
  have hρpos : 0 < ρ := lt_min one_pos (by linarith)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ2 : ρ ≤ ρ₀ / 2 := min_le_right _ _
  obtain ⟨d, a, ha, haU⟩ := exists_bank_near e (show ρ ≤ π by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set s : ℝ := ρ / (m + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsm : s * (m + 1) = ρ := by rw [hs]; field_simp
  have hsρ : s ≤ ρ := by nlinarith
  set δ : ℝ := s / (12 * Λ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hΛδ : Λ * δ = s / 12 := by rw [hδ]; field_simp
  have hδs : δ ≤ s / 12 := by rw [← hΛδ]; exact le_mul_of_one_le_left hδ0.le hΛ
  let t : Fin m → ℝ := fun j => a + s * ((j : ℕ) + 1)
  let p : Fin m → ℂ := fun j => ⟨t j, δ⟩
  have key : ∀ j, ∃ (n : ℕ) (y : ℂ), y ∈ ball (p j) (δ / 2) ∧ Complex.exp (Psi e 0 y) = Y n := fun j => by
    have h3 := ball_dist_sub hH hc (y := p j) hδ0 (show δ ≤ 1 / 2 by linarith)
    obtain ⟨n, hn⟩ := hY.exists_mem_open isOpen_ball
      ⟨chE (e.trace 0) (p j), mem_ball_self (show 0 < dc * (δ / 2) ^ (dN + 1) by positivity)⟩
    obtain ⟨y, hy, hye⟩ := h3 hn
    refine ⟨n, y, hy, ?_⟩
    have h5 := (Complex.abs_im_le_norm (y - p j)).trans_lt (mem_ball_iff_norm.1 hy)
    rw [Complex.sub_im] at h5
    have h6 : 0 < y.im := by
      have h7 : (p j).im = δ := rfl
      rw [h7] at h5
      linarith [(abs_lt.1 h5).1]
    rw [← N27_1Q14.chE_psi he.gen 0 h6, hye]
  choose n y hy hyY using key
  have him : ∀ j, |(y j).im - δ| < δ / 2 := fun j => by
    have := (Complex.abs_im_le_norm (y j - p j)).trans_lt (mem_ball_iff_norm.1 (hy j))
    rwa [Complex.sub_im] at this
  have hre : ∀ j, |(y j).re - t j| < δ / 2 := fun j => by
    have := (Complex.abs_re_le_norm (y j - p j)).trans_lt (mem_ball_iff_norm.1 (hy j))
    rwa [Complex.sub_re] at this
  have hlo : ∀ j, 0 < (y j).im := fun j => by linarith [(abs_lt.1 (him j)).1]
  have hhi' : ∀ j, (y j).im ≤ 3 / 2 * δ := fun j => by linarith [(abs_lt.1 (him j)).2]
  have hhi : ∀ j, Λ * (y j).im ≤ s / 8 := fun j =>
    calc Λ * (y j).im ≤ Λ * (3 / 2 * δ) := by gcongr; exact hhi' j
      _ = 3 / 2 * (Λ * δ) := by ring
      _ = s / 8 := by rw [hΛδ]; ring
  have hj : ∀ j : Fin m, ((j : ℕ) : ℝ) + 1 ≤ m := fun j => by exact_mod_cast j.2
  have hj0 : ∀ j : Fin m, (0 : ℝ) ≤ ((j : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  have hin : ∀ (j : Fin m) (x : ℝ), |x| ≤ s / 4 → (y j).re + x ∈ Ioo a (a + ρ) := fun j x hx => by
    have h1 := abs_le.1 hx
    have h2 := abs_lt.1 (hre j)
    have h3 : s ≤ s * (((j : ℕ) : ℝ) + 1) := le_mul_of_one_le_right hs0.le (by linarith [hj0 j])
    have h4 : s * (((j : ℕ) : ℝ) + 1) ≤ s * m := mul_le_mul_of_nonneg_left (hj j) hs0.le
    simp only [t] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h2im : ∀ j, 2 * (y j).im ≤ s / 4 := fun j => by linarith [hhi' j]
  refine ⟨d, n, y, ⟨⟨hlo, fun j => (hhi j).trans (by linarith), fun i j hij k => ?_⟩,
    fun j x hx => ha (hin j x (hx.trans ((hhi j).trans (by linarith)))), hyY, fun j v hv0 hv => ?_, fun j x hx => ?_⟩⟩
  · have h1 : s ≤ |t i - t j - 2 * π * k| := by
      have e1 : t i - t j = s * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by simp only [t]; ring
      have e2 : |t i - t j| = s * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by rw [e1, abs_mul, abs_of_pos hs0]
      refine apart_mod hs0 ?_ ?_ k
      · rw [e2]
        refine le_mul_of_one_le_right hs0.le ?_
        have h2 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
          intro h; exact hij (Fin.ext (by omega))
        exact_mod_cast Int.one_le_abs h2
      · rw [e2]
        have h3 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ m - 1 :=
          abs_le.2 ⟨by linarith [hj j, hj0 i], by linarith [hj i, hj0 j]⟩
        have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
        linarith
    have h2 : |t i - t j - 2 * π * k| ≤ |(y i).re - (y j).re - 2 * π * k| + δ := by
      have e1 : t i - t j - 2 * π * k = ((y i).re - (y j).re - 2 * π * k) + (((y j).re - t j) - ((y i).re - t i)) := by
        ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have := abs_sub ((y j).re - t j) ((y i).re - t i)
      linarith [hre i, hre j]
    rw [mul_add]
    linarith [hhi i, hhi j]
  · have h0 := haU _ (hin j 0 (by rw [abs_zero]; positivity))
    rw [add_zero] at h0
    refine hplace _ (by rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hv0) ?_
    have e1 : ((y j).re : ℂ) + v + (e.U 0 : ℂ) = (((y j).re + e.U 0 : ℝ) : ℂ) + v := by push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [h2im j]
  · have h0 := hin j x (hx.trans (h2im j))
    exact htime d _ (ha h0) ((haU _ h0).trans_le (by linarith))

end IGBlueprint.Lib.RingStrands
