import IGBlueprint.Lib.ExtMillerWuGood
import IGBlueprint.Lib.ExtBeffaraPair
import QuantumZipper.Proofs.Loewner.WeldingConsistency

/-!
# Miller–Wu, interior dimension: pathwise estimates for two points of the reverse flow
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE IGBlueprint.Lib.ExtBeffara

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {z w : ℂ} {T s D c K Λ δ : ℝ}

/-- **Schwarz–Pick for the reverse flow.** -/
theorem im_ge_exp_ld (hW : Continuous W) (hW0 : W 0 = 0) (hz : z ∈ H) (hs : 0 ≤ s) :
    z.im * Real.exp (ld W z s) ≤ (revMap W s z).im := by
  have hd := fun r (hr : r ∈ Icc (0 : ℝ) s) => (hasDeriv_ld hW hz hs hr).fun_sub
    ((hasDeriv_im hW hz hs hr).log (im_pos' hW hz hr.1).ne')
  have h0 := antitone_of_deriv hd (fun r hr => by
    have hr' : r ∈ Icc 0 s := Ioo_subset_Icc_self hr
    have hy := im_pos' hW hz hr'.1
    have hn : 0 < ‖revMap W r z‖ := hy.trans_le (Complex.im_le_norm _)
    have e := normSq_re_im (revMap W r z)
    rw [sq, re_two_div_mul]
    set Y := (revMap W r z).im
    set X := (revMap W r z).re
    set N := ‖revMap W r z‖
    have e1 : 2 * Y / N ^ 2 / Y = 2 * N ^ 2 / (N ^ 2 * N ^ 2) := by field_simp
    rw [e1, ← sub_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg Y]) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  simp only [revMap_zero' hW hW0 hz] at h0
  have e0 : ld W z 0 = 0 := by simp [ld]
  have hz' : 0 < z.im := hz
  have hy := im_pos' hW hz hs
  rw [← Real.log_le_log_iff (mul_pos hz' (Real.exp_pos _)) hy,
    Real.log_mul hz'.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- The derivative of the second point in terms of the distance. -/
theorem Sep.exp_ld_le (h : Sep W z D c T) (hs : s ∈ Icc (0 : ℝ) T) : Real.exp (ld W (z + D) s) ≤
    ddl W z (z + D) s / D * (1 + 2 * (revMap W s z).im ^ 2 / (c ^ 2 * D ^ 2)) ^ (8 * c ^ 2) := by
  have hD := h.hD
  have hc := h.hc
  have h1 : 0 < 1 + 2 * (revMap W s z).im ^ 2 / (c ^ 2 * D ^ 2) := by positivity
  rw [dl_eq h.hW h.hz h.hw hs.1, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD,
    mul_div_cancel_left₀ _ hD.ne', Real.rpow_def_of_pos h1, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((h.ld_le hs).trans (le_of_eq ?_))
  ring

/-- **Koebe separation along the flow.** -/
theorem koebe_flow (hW : Continuous W) (hz : z ∈ H) (hw : w ∈ H) (hs : s ∈ Icc (0 : ℝ) T)
    (h : (revMap W s z).im / 2 ≤ ddl W z w s) :
    (revMap W s z).im * Real.exp (ld W z T) ≤ 96 * ddl W z w T * Real.exp (ld W z s) := by
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hTs : 0 ≤ T - s := sub_nonneg.2 hs.2
  have hW' := continuous_shiftDrive hW s
  set f := revMap (shiftDrive W s) (T - s) with hf
  have hcomp : ∀ u ∈ H, revMap W T u = f (revMap W s u) := fun u hu => by
    have := ReverseFlow.revMap_add W hW u hu hs.1 hTs
    rw [show s + (T - s) = T by ring] at this
    exact this
  have hdz := (differentiableOn_revMap W hW hs.1).differentiableAt (isOpen_H.mem_nhds hz)
  have hZ : revMap W s z ∈ H := im_pos' hW hz hs.1
  have hdf := (differentiableOn_revMap _ hW' hTs).differentiableAt (isOpen_H.mem_nhds hZ)
  have e : deriv (revMap W T) z = deriv f (revMap W s z) * deriv (revMap W s) z := by
    have h1 : revMap W T =ᶠ[𝓝 z] f ∘ revMap W s := by
      filter_upwards [isOpen_H.mem_nhds hz] with u hu using hcomp u hu
    rw [h1.deriv_eq]
    exact (hdf.hasDerivAt.comp z hdz.hasDerivAt).deriv
  have hk := koebe_sep (differentiableOn_revMap _ hW' hTs) (injOn_revMap _ hW' hTs)
    (im_pos' hW hw hs.1) hZ (by rw [dist_eq_norm]; exact h)
  rw [← hf, ← hcomp z hz, ← hcomp w hw] at hk
  rw [← norm_deriv_eq hW hz hT, ← norm_deriv_eq hW hz hs.1, e, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- The good event of one point: the ratio `X / Y` stays above `K` until time `u ≤ T₁`, and after
`u` the angle is good. -/
def GX (K Λ δ T₁ T : ℝ) (W : ℝ → ℝ) (z : ℂ) : Prop := ∃ u ∈ Icc (0 : ℝ) T₁,
  (∀ s ∈ Ico (0 : ℝ) u, K * (revMap W s z).im < (revMap W s z).re) ∧
    (revMap W u z).re ≤ K * (revMap W u z).im ∧ GoodA W z Λ δ u T

theorem le_on_Icc {f : ℝ → ℝ} {t : ℝ} (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc (0 : ℝ) T)
    (h0 : f 0 ≤ 0) (h : ∀ s ∈ Ico (0 : ℝ) t, f s ≤ 0) : ∀ s ∈ Icc (0 : ℝ) t, f s ≤ 0 := by
  intro s hs
  rcases hs.2.lt_or_eq with h1 | h1
  · exact h s ⟨hs.1, h1⟩
  subst h1
  rcases hs.1.lt_or_eq with h2 | h2
  · have h3 : (𝓝[Ioo 0 s] s).NeBot := right_nhdsWithin_Ioo_neBot h2
    refine le_of_tendsto (x := 𝓝[Ioo 0 s] s) ((hc s ht).mono_left
      (nhdsWithin_mono _ fun q hq => ⟨hq.1.le, hq.2.le.trans ht.2⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using h q ⟨hq.1.le, hq.2⟩
  · rw [← h2]; exact h0

/-- The first stopping time: the first point reaches the ratio `K`, or the two points come close. -/
structure First (K c : ℝ) (W : ℝ → ℝ) (z : ℂ) (D T t : ℝ) : Prop where
  mem : t ∈ Icc (0 : ℝ) T
  lt : ∀ s ∈ Ico (0 : ℝ) t, K * (revMap W s z).im < (revMap W s z).re ∧
    max (revMap W s z).im (revMap W s (z + D)).im < c * ddl W z (z + D) s
  at_ : (revMap W t z).re ≤ K * (revMap W t z).im ∨
    c * ddl W z (z + D) t ≤ max (revMap W t z).im (revMap W t (z + D)).im ∨ t = T

/-- The starting configuration of two points. -/
structure Start (K c : ℝ) (W : ℝ → ℝ) (z : ℂ) (D T : ℝ) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  hz : z ∈ H
  hz1 : z.im ≤ 1
  hK : 0 ≤ K
  hx : K * z.im ≤ z.re
  hD : 0 < D
  hD1 : D ≤ 1
  hc : 0 < c
  hc4 : c ≤ 1 / 4
  hT : 0 ≤ T
  hy : z.im ≤ c * D

variable {t : ℝ}

theorem Start.sep (h : Start K c W z D T) (hf : First K c W z D T t) : Sep W z D c t := by
  have hw : z + D ∈ H := by
    have e : (z + (D : ℂ)).im = z.im := by simp
    show 0 < (z + D).im
    rw [e]; exact h.hz
  have ci : ∀ {u : ℂ}, u ∈ H → ContinuousOn (fun s => (revMap W s u).im) (Icc 0 T) := fun hu =>
    Complex.continuous_im.comp_continuousOn (continuousOn_revMap_time W h.hW hu h.hT)
  have cr : ContinuousOn (fun s => (revMap W s z).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_revMap_time W h.hW h.hz h.hT)
  have cd : ContinuousOn (ddl W z (z + D)) (Icc 0 T) :=
    ((continuousOn_revMap_time W h.hW hw h.hT).sub (continuousOn_revMap_time W h.hW h.hz h.hT)).norm
  have d0 : ddl W z (z + D) 0 = D := by
    rw [ddl, revMap_zero' h.hW h.hW0 h.hz, revMap_zero' h.hW h.hW0 hw, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.hD]
  have z0 := revMap_zero' h.hW h.hW0 h.hz
  have w0 := revMap_zero' h.hW h.hW0 hw
  refine ⟨h.hW, h.hW0, h.hz, h.hD, h.hc, h.hc4, hf.mem.1, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have := le_on_Icc ((ci h.hz).sub (cd.const_smul c)) hf.mem (by
      simp only [Pi.sub_apply, Pi.smul_apply, z0, d0, smul_eq_mul]; linarith [h.hy]) (fun s hs => by
      have := (le_max_left _ _).trans (hf.lt s hs).2.le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith) s hs
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  · have := le_on_Icc ((ci hw).sub (cd.const_smul c)) hf.mem (by
      have e : (z + (D : ℂ)).im = z.im := by simp
      simp only [Pi.sub_apply, Pi.smul_apply, w0, d0, smul_eq_mul, e]; linarith [h.hy]) (fun s hs => by
      have := (le_max_right _ _).trans (hf.lt s hs).2.le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith) s hs
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  · have hpos : ∀ s, 0 ≤ s → 0 ≤ K * (revMap W s z).im := fun s hs =>
      mul_nonneg h.hK (im_pos' h.hW h.hz hs).le
    have := le_on_Icc (f := fun s => -(revMap W s z).re) cr.neg hf.mem (by
      have : 0 ≤ K * z.im := mul_nonneg h.hK (show (0 : ℝ) < z.im from h.hz).le
      simp only [z0]; linarith [h.hx]) (fun s hs => by
      have := (hf.lt s hs).1; have := hpos s hs.1; linarith) s hs
    linarith

/-- At a time of the second kind the height of the first point is `c` times the distance. -/
theorem Start.near (h : Start K c W z D T) (hf : First K c W z D T t)
    (h2 : c * ddl W z (z + D) t ≤ max (revMap W t z).im (revMap W t (z + D)).im) :
    (revMap W t z).im = c * ddl W z (z + D) t := by
  have hs := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  rw [max_eq_left (hs.im_le ht)] at h2
  exact le_antisymm (hs.h1 t ht) h2

/-- The upper bound of the heights. -/
def yU (T : ℝ) : ℝ := √(1 + 4 * T)

theorem Start.im_le (h : Start K c W z D T) (hw : w ∈ H) (hw1 : w.im ≤ 1) (hs : s ∈ Icc (0 : ℝ) T) :
    (revMap W s w).im ≤ yU T := by
  refine (SLE8.im_revMap_mem_Icc h.hW hw hs.1).2.trans (Real.sqrt_le_sqrt ?_)
  have hw0 : (0 : ℝ) < w.im := hw
  nlinarith [hs.2]

theorem one_le_yU (hT : 0 ≤ T) : 1 ≤ yU T := by
  rw [yU, Real.one_le_sqrt]; linarith

/-- The derivative of the second point at the first stopping time. -/
theorem Start.exp_ld_le (h : Start K c W z D T) (hf : First K c W z D T t) :
    Real.exp (ld W (z + D) t) ≤ ddl W z (z + D) t / D *
      ((1 + 2 * yU T ^ 2 / c ^ 2) ^ (8 * c ^ 2) * D ^ (-(16 * c ^ 2))) := by
  have hs := h.sep hf
  have ht : t ∈ Icc (0 : ℝ) t := ⟨hf.mem.1, le_rfl⟩
  have hD := h.hD
  have hc := h.hc
  refine (hs.exp_ld_le ht).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (hs.dl_pos hf.mem.1).le hD.le))
  have h1 := h.im_le h.hz h.hz1 hf.mem
  have h0 := im_pos' h.hW h.hz hf.mem.1
  have h2 : 1 + 2 * (revMap W t z).im ^ 2 / (c ^ 2 * D ^ 2) ≤ (1 + 2 * yU T ^ 2 / c ^ 2) * (D ^ 2)⁻¹ := by
    have h3 : (1 : ℝ) ≤ (D ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hD.le h.hD1)
    have h4 : 2 * (revMap W t z).im ^ 2 / (c ^ 2 * D ^ 2) ≤ 2 * yU T ^ 2 / c ^ 2 * (D ^ 2)⁻¹ := by
      rw [← div_div, div_eq_mul_inv]; gcongr
    linarith
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast D 2, ← Real.rpow_neg hD.le,
    ← Real.rpow_mul hD.le]
  congr 2
  push_cast; ring

end IGBlueprint.Lib.ExtMillerWu
