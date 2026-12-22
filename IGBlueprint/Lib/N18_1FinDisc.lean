import IGBlueprint.Lib.N18_1FinMax

/-!
# Node 18.1: a function vanishing on a real interval is small near it

`half_disc`: a harmonic function on a half-disc with values at most one and boundary values zero on
the diameter is at most twice the harmonic measure of the complement of the diameter.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N18_1Fin

theorem hmIoo_eq {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : z ∈ H) :
    hmIoo a b z = max ((arg (z - b) - arg (z - a)) / π) 0 := by
  unfold hmIoo
  rw [harmonicMeasureH_Ioo hz hab, ENNReal.toReal_ofReal']

/-- On the half-circle the harmonic measure of the diameter is at most one half. -/
theorem hm_circle {x ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) (h : ρ ≤ dist z x) :
    hmIoo (x - ρ) (x + ρ) z ≤ 1 / 2 := by
  have hp := Real.pi_pos
  have hz' : 0 < z.im := hz
  rw [hmIoo_eq (by linarith) hz]
  refine max_le ?_ (by norm_num)
  rw [div_le_iff₀ hp]
  set v : ℂ := z - ((x - ρ : ℝ) : ℂ) with hv
  set u : ℂ := z - ((x + ρ : ℝ) : ℂ) with hu
  have hvi : v.im = z.im := by simp [hv]
  have hui : u.im = z.im := by simp [hu]
  have hvr : v.re = z.re - x + ρ := by simp [hv]; ring
  have hur : u.re = z.re - x - ρ := by simp [hu]; ring
  have hd : ρ ^ 2 ≤ (z.re - x) ^ 2 + z.im ^ 2 := by
    have h1 : dist z x ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
      rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_apply]; simp; ring
    rw [← h1]; exact pow_le_pow_left₀ hρ.le h 2
  -- the quotient has nonnegative real part
  have h2 : 0 ≤ (u / v).re := by
    rw [Complex.div_re, ← add_div]
    refine div_nonneg ?_ (normSq_nonneg v)
    rw [hvi, hui, hvr, hur]; nlinarith
  have h3 : |arg (u / v)| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 h2
  have hv0 : v ≠ 0 := fun h => by rw [h] at hvi; simp at hvi; linarith
  have hu0 : u ≠ 0 := fun h => by rw [h] at hui; simp at hui; linarith
  have h4 : arg (u / v) = arg u - arg v := by
    have a1 := Complex.arg_nonneg_iff.2 (by rw [hvi]; exact hz'.le : 0 ≤ v.im)
    have a2 := Complex.arg_nonneg_iff.2 (by rw [hui]; exact hz'.le : 0 ≤ u.im)
    have a3 := Complex.arg_le_pi u
    have a4 : arg v < π := lt_of_le_of_ne (Complex.arg_le_pi v) fun h => by
      have := (Complex.arg_eq_pi_iff.1 h).2; linarith
    have a5 : arg v⁻¹ = -arg v := by rw [Complex.arg_inv, ite_eq_right a4.ne]
    rw [div_eq_mul_inv, (Complex.arg_mul_eq_add_arg_iff hu0 (inv_ne_zero hv0)).2, a5, sub_eq_add_neg]
    rw [a5]; exact ⟨by linarith, by linarith⟩
  have h5 := le_abs_self (arg (u / v))
  rw [h4] at h5 h3
  linarith

theorem half_disc {x ρ : ℝ} (hρ : 0 < ρ) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball (x : ℂ) ρ ∩ H))
    (hu1 : ∀ ζ ∈ ball (x : ℂ) ρ ∩ H, u ζ ≤ 1)
    (h0 : ∀ y ∈ Ioo (x - ρ) (x + ρ), ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝[H] (y : ℂ), u ζ ≤ ε)
    {ζ : ℂ} (hζ : ζ ∈ ball (x : ℂ) ρ ∩ H) :
    u ζ ≤ 2 * (1 - hmIoo (x - ρ) (x + ρ) ζ) := by
  refine max_single (G := ball (x : ℂ) ρ ∩ H) (N := {x - ρ, x + ρ})
    (β := fun ζ => 2 * (1 - hmIoo (x - ρ) (x + ρ) ζ))
    (isOpen_ball.inter QuantumZipper.isOpen_H) inter_subset_right (isBounded_ball.subset inter_subset_left)
    ?_ (fun ζ hζ => ?_) (by simp [Set.Finite.measure_zero]) hu hu1 (fun p hp hpG => ?_) hζ
  · intro ζ hζ
    have := ((InnerProductSpace.harmonicAt_const (1 : ℝ)).sub
      (harmonicOnNhd_hmIoo (x - ρ) (x + ρ) ζ hζ.2)).const_smul (c := (2 : ℝ))
    exact this
  · have := hmIoo_le_one (x - ρ) (x + ρ) hζ.2
    show 0 ≤ 2 * (1 - hmIoo (x - ρ) (x + ρ) ζ)
    linarith
  · have hpb : p ∈ closedBall (x : ℂ) ρ :=
      closure_ball_subset_closedBall (closure_mono inter_subset_left hp)
    have hpi : 0 ≤ p.im := by
      have := closure_mono (inter_subset_right (s := ball (x : ℂ) ρ)) hp
      exact closure_minimal (t := {w : ℂ | 0 ≤ w.im}) (fun w (hw : 0 < w.im) => hw.le)
        (isClosed_le continuous_const continuous_im) this
    rcases hpi.eq_or_lt with h | h
    · right
      have hpr : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      refine ⟨p.re, hpr, ?_⟩
      have hab : |p.re - x| ≤ ρ := by
        have h1 : dist p x ≤ ρ := hpb
        rw [hpr, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h1; exact h1
      rcases hab.eq_or_lt with h1 | h1
      · left
        rcases abs_eq hρ.le |>.1 h1 with h2 | h2
        · right; show p.re = _; linarith
        · left; linarith
      · right
        intro ε hε
        rw [hpr]
        have h2 := abs_lt.1 h1
        exact (h0 p.re ⟨by linarith [h2.1], by linarith [h2.2]⟩ ε hε).filter_mono
          (nhdsWithin_mono _ inter_subset_right)
    · left
      intro ε hε
      have hpH : p ∈ H := h
      have h1 : ρ ≤ dist p x := not_lt.1 fun h' => hpG ⟨h', hpH⟩
      have h2 := hm_circle hρ hpH h1
      have hc := (harmonicOnNhd_hmIoo (x - ρ) (x + ρ) p hpH).1.continuousAt
      have h3 := (hc.eventually (gt_mem_nhds (show hmIoo (x - ρ) (x + ρ) p < 1 / 2 + ε / 2 by linarith)))
      filter_upwards [h3.filter_mono nhdsWithin_le_nhds] with ζ h4
      linarith

/-- The bound of `half_disc` is small near the centre. -/
theorem half_disc_small {x ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ ∀ ζ ∈ closedBall (x : ℂ) r ∩ H,
      2 * (1 - hmIoo (x - ρ) (x + ρ) ζ) ≤ ε := by
  have h := hmSet_near (O := Ioo (x - ρ) (x + ρ)) isOpen_Ioo (x := x) ⟨by linarith, by linarith⟩
    (half_pos hε)
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨min r (ρ / 2), lt_min hr (by linarith), (min_le_right _ _).trans_lt (by linarith),
    fun ζ hζ => ?_⟩
  have h1 : 1 - ε / 2 ≤ hmIoo (x - ρ) (x + ρ) ζ :=
    hsub ⟨hr' (closedBall_subset_closedBall (min_le_left _ _) hζ.1), hζ.2⟩
  linarith

end IGBlueprint.Lib.N18_1Fin
