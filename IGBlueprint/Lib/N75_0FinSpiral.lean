import IGBlueprint.Lib.N75_0FinDefs
import IGBlueprint.Lib.N34_5FinDia
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! # Node 75.0, `SpiralStep`: bounded turning along a radius

`h` is univalent on the disk, `h 0 = 0`, `|h'(0)| ≤ 4`, and the unit disk lies in the image. With `g = h⁻¹` the function `m = ℓ ∘ g` is a logarithm of
`h'(0) g(z) / z` on the unit disk. Its real part is at most `log 4` (Schwarz), so it is bounded on a disk of radius `r₀ < 1` (Borel–Carathéodory).
On the rest of a radius `g` moves by little (the diameter estimate `diam_small`), and `|g|` is bounded below there, so the argument changes by at most one. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin
open QuantumZipper.CA QuantumZipper.CA.Koebe

/-- The constant of the linear growth bound on the half disk. -/
def grow : ℝ := 4 * (1 / 2) ^ (-koebeDistExp)

theorem grow_ge : 4 ≤ grow := by
  have h : (1 : ℝ) ≤ (1 / 2) ^ (-koebeDistExp) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by linarith [koebeDistExp_pos])
  unfold grow; linarith

/-- A point whose image is not near zero is not near zero, with a constant which does not depend on the map. -/
theorem far {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h D) (hi : InjOn h D) (h0 : h 0 = 0) (h4 : ‖deriv h 0‖ ≤ 4) {w : ℂ} (hw : w ∈ D)
    (hh : 1 / 2 ≤ ‖h w‖) : 1 / (2 * grow) ≤ ‖w‖ := by
  have hg := grow_ge
  by_cases hw2 : ‖w‖ ≤ 1 / 2
  · have h1 := norm_sub_le_growth_global hd hi hw
    rw [h0, sub_zero, dist_zero_right, div_one] at h1
    have h2 : (1 - ‖w‖) ^ (-koebeDistExp) ≤ (1 / 2 : ℝ) ^ (-koebeDistExp) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith [koebeDistExp_pos])
    have h3 : ‖h w‖ ≤ ‖w‖ * grow := h1.trans (by
      unfold grow
      have : 0 ≤ (1 - ‖w‖) ^ (-koebeDistExp) := Real.rpow_nonneg (by linarith) _
      gcongr)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have : 1 / (2 * grow) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le <;> linarith
    linarith

/-- Small images near a point of the unit circle come from small sets, for paths inside the open disk. -/
theorem seg_small {ε : ℝ} (hε : 0 < ε) : ∃ r₀ ∈ Ico (1 / 2 : ℝ) 1, ∀ h g : ℂ → ℂ, DifferentiableOn ℂ h D → InjOn h D → h 0 = 0 →
    ‖deriv h 0‖ ≤ 4 → ContinuousOn g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ∈ D ∧ h (g z) = z) → ∀ p : ℂ, ‖p‖ = 1 → ∀ r ∈ Ico r₀ 1,
      ‖g (r * p) - g (r₀ * p)‖ ≤ ε := by
  obtain ⟨ρ, hρ, H⟩ := diam_small 4 1 ε one_pos hε
  refine ⟨max (1 / 2) (1 - ρ / 2), ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩, ?_⟩
  set r₀ := max (1 / 2) (1 - ρ / 2)
  have hr1 : 1 / 2 ≤ r₀ := le_max_left _ _
  have hr2 : 1 - ρ / 2 ≤ r₀ := le_max_right _ _
  intro h g hd hi h0 h4 hgc hg p hp r hr
  have hin : ∀ u ∈ Icc r₀ r, ((u : ℂ) * p) ∈ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_ball_zero_iff, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
    exact hu.2.trans_lt hr.2
  have hcu : ContinuousOn (fun u : ℝ => g (u * p)) (Icc r₀ r) := hgc.comp (by fun_prop) hin
  -- the path stays in a smaller disk
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ u ∈ Icc r₀ r, ‖g (u * p)‖ ≤ s := by
    obtain ⟨u₀, hu₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hr.1) hcu.norm
    have h1 : ‖g (u₀ * p)‖ < 1 := mem_ball_zero_iff.1 (hg _ (hin u₀ hu₀)).1
    refine ⟨(‖g (u₀ * p)‖ + 1) / 2, by positivity, by linarith, fun u hu => ?_⟩
    have := hm hu
    simp only [mem_ofPred_eq] at this
    linarith
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsD : ∀ z ∈ closure D, (s : ℂ) * z ∈ D := fun z hz => by
    have hz1 : ‖z‖ ≤ 1 := by rwa [N29_1.closure_D_eq, mem_closedBall_zero_iff] at hz
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg z]
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hdf : DifferentiableOn ℂ (fun z => h (s * z)) D := hd.comp (by fun_prop) fun z hz => hsD z (subset_closure hz)
  have hder : HasDerivAt (fun z => h (s * z)) (deriv h 0 * s) 0 := by
    have h1 : HasDerivAt h (deriv h 0) ((s : ℂ) * 0) := by
      rw [mul_zero]; exact (hd.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => (s : ℂ) * z) s 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (s : ℂ)
    exact h1.comp (0 : ℂ) h2
  have key := H (fun z => h (s * z)) (fun z => pt (h (s * z))) ((fun u : ℝ => g (u * p) / s) '' Icc r₀ r) p hdf
    (fun a ha b hb hab => mul_left_cancel₀ hsc (hi (hsD a (subset_closure ha)) (hsD b (subset_closure hb)) hab))
    (by simp [h0])
    (by
      rw [hder.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg (deriv h 0)])
    hp.ge
    (OnePoint.continuous_coe.comp_continuousOn (hd.continuousOn.comp (by fun_prop) hsD))
    (fun _ _ => rfl)
    (by
      rintro _ ⟨u, hu, rfl⟩
      rw [N29_1.closure_D_eq, mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_le_one hs0]
      exact hs u hu)
    (isPreconnected_Icc.image _ (hcu.div_const _))
    (by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨u * p, ?_, ?_⟩
      · show pt (h (s * (g (u * p) / s))) = _
        rw [mul_div_cancel₀ _ hsc, (hg _ (hin u hu)).2]
      · rw [show (u : ℂ) * p - p = ((u - 1 : ℝ) : ℂ) * p by push_cast; ring, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hu.2, hr.2])]
        linarith [hu.1])
    _ ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩ _ ⟨r₀, ⟨le_rfl, hr.1⟩, rfl⟩
  have h5 : ‖g (r * p) / s - g (r₀ * p) / s‖ = ‖g (r * p) - g (r₀ * p)‖ / s := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  simp only [h5, div_le_iff₀ hs0] at key
  nlinarith

theorem ratio {a b c p : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) : a * b / p / (a * c / p) - 1 = (b - c) / c := by
  field_simp

theorem spiralStep : SpiralStep := by
  have hG := grow_ge
  have hG' : 0 < 1 / (2 * grow) := by positivity
  obtain ⟨r₀, hr₀, hseg⟩ := seg_small (ε := 1 / (2 * grow) / 4) (by positivity)
  have hr0 : 0 < r₀ := by linarith [hr₀.1]
  refine ⟨4 / (1 - r₀) + 1, by have := hr₀.2; have : 0 < 1 - r₀ := by linarith
                               positivity, ?_⟩
  intro h ℓ hd hi h0 h1 h4 hsub hℓ hℓ0 he w hw hw1
  have hDo : IsOpen D := isOpen_ball
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  set g : ℂ → ℂ := fun z => (univalentOPH hDo hd hi).symm z with hgdef
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (differentiableOn_univalentOPH_symm hDo hd hi).mono hsub
  have hg : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ D ∧ h (g z) = z := fun z hz =>
    ⟨(univalentOPH hDo hd hi).map_target (hsub hz), univalentOPH_apply_symm_apply hDo hd hi (hsub hz)⟩
  have hgh : ∀ z ∈ D, g (h z) = z := fun z hz => univalentOPH_symm_apply_apply hDo hd hi hz
  have hg0 : g 0 = 0 := by simpa [h0] using hgh 0 h0D
  set m : ℂ → ℂ := fun z => ℓ (g z)
  have hmd : DifferentiableOn ℂ m (ball 0 1) := hℓ.comp hgd fun z hz => (hg z hz).1
  have hm0 : m 0 = 0 := by show ℓ (g 0) = 0; rw [hg0, hℓ0]
  have hme : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (m z) * z = deriv h 0 * g z := fun z hz => by
    have := he (g z) (hg z hz).1
    rwa [(hg z hz).2] at this
  have hsch : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ ‖z‖ := fun z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hgd (fun y hy => ball_subset_closedBall (hg y hy).1) hg0 (mem_ball_zero_iff.1 hz)
  have hre : MapsTo m (ball 0 1) {z | z.re ≤ 2} := fun z hz => by
    show (m z).re ≤ 2
    by_cases hz0 : z = 0
    · rw [hz0, hm0]; norm_num
    · have h2 := congrArg norm (hme z hz)
      rw [norm_mul, norm_mul, Complex.norm_exp] at h2
      have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h5 : Real.exp (m z).re ≤ 4 := by
        refine le_of_mul_le_mul_right ?_ h3
        rw [h2]
        exact mul_le_mul h4 (hsch z hz) (norm_nonneg _) (by norm_num)
      have h6 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      exact Real.exp_le_exp.1 (h5.trans h6)
  have hbc : ∀ z : ℂ, ‖z‖ ≤ r₀ → ‖m z‖ ≤ 4 / (1 - r₀) := fun z hz => by
    have h2 := Complex.borelCaratheodory_zero (by norm_num : (0 : ℝ) < 2) hmd hre one_pos (mem_ball_zero_iff.2 (hz.trans_lt hr₀.2)) hm0
    refine h2.trans ?_
    have h3 : 0 < 1 - r₀ := by linarith [hr₀.2]
    apply div_le_div₀ (by norm_num) _ h3 (by linarith)
    have := hr₀.2
    linarith
  -- the point
  have hwm : ℓ w = m (h w) := by show ℓ w = ℓ (g (h w)); rw [hgh w hw]
  rw [hwm]
  by_cases hcase : ‖h w‖ ≤ r₀
  · exact ((Complex.abs_im_le_norm _).trans (hbc _ hcase)).trans (by linarith)
  · rw [not_le] at hcase
    set r := ‖h w‖
    have hrpos : 0 < r := hr0.trans hcase
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    set p := h w / r
    have hp : ‖p‖ = 1 := by
      show ‖h w / (r : ℂ)‖ = 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      exact div_self hrpos.ne'
    have hp0 : p ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
    have hwp : h w = r * p := (mul_div_cancel₀ _ hrc).symm
    have hin : ∀ u ∈ Icc r₀ r, ((u : ℂ) * p) ∈ ball (0 : ℂ) 1 := fun u hu => by
      rw [mem_ball_zero_iff, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
      exact hu.2.trans_lt hw1
    have hnu : ∀ u ∈ Icc r₀ r, ‖(u : ℂ) * p‖ = u := fun u hu => by
      rw [norm_mul, hp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
    have hr0m : r₀ ∈ Icc r₀ r := ⟨le_rfl, hcase.le⟩
    have hfar : 1 / (2 * grow) ≤ ‖g (r₀ * p)‖ := far hd hi h0 h4 (hg _ (hin r₀ hr0m)).1 (by
      rw [(hg _ (hin r₀ hr0m)).2, hnu r₀ hr0m]; exact hr₀.1)
    have hinc := N29_1.log_increment (L := fun u : ℝ => m (u * p) + (Real.log u : ℂ)) (V := fun u : ℝ => deriv h 0 * g (u * p) / p) hcase.le
      ((hmd.continuousOn.comp (by fun_prop) hin).add
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun u hu => by
          have : 0 < u := hr0.trans_le hu.1
          exact this.ne')))
      ((continuousOn_const.mul (hgd.continuousOn.comp (by fun_prop) hin)).div_const _)
      (fun u hu => by
        have hu0 : 0 < u := hr0.trans_le hu.1
        show Complex.exp (m (u * p) + (Real.log u : ℂ)) = _
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hu0, eq_div_iff hp0, mul_assoc]
        exact hme _ (hin u hu))
      (fun u hu => by
        have hgr : g (r₀ * p) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hfar)
        have h2 : deriv h 0 * g (u * p) / p / (deriv h 0 * g (r₀ * p) / p) - 1 = (g (u * p) - g (r₀ * p)) / g (r₀ * p) :=
          ratio h1 hgr hp0
        show ‖deriv h 0 * g (u * p) / p / (deriv h 0 * g (r₀ * p) / p) - 1‖ ≤ _
        rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hgr)]
        have h3 := hseg h g hd hi h0 h4 hgd.continuousOn hg p hp u ⟨hu.1, hu.2.trans_lt hw1⟩
        linarith)
    have hrm : r ∈ Icc r₀ r := ⟨hcase.le, le_rfl⟩
    have hgr : g (r₀ * p) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hfar)
    have h2 : deriv h 0 * g (r * p) / p / (deriv h 0 * g (r₀ * p) / p) - 1 = (g (r * p) - g (r₀ * p)) / g (r₀ * p) :=
      ratio h1 hgr hp0
    have h3 : ‖(g (r * p) - g (r₀ * p)) / g (r₀ * p)‖ ≤ 1 / 4 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hgr)]
      have := hseg h g hd hi h0 h4 hgd.continuousOn hg p hp r ⟨hrm.1, hw1⟩
      linarith
    simp only [h2] at hinc
    have h5 : |((m (r * p) + (Real.log r : ℂ)) - (m (r₀ * p) + (Real.log r₀ : ℂ))).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans (hinc.trans (by linarith))
    rw [Complex.sub_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero, add_zero] at h5
    have h6 := (Complex.abs_im_le_norm (m (r₀ * p))).trans (hbc _ (hnu r₀ hr0m).le)
    rw [hwp]
    have := abs_sub_abs_le_abs_sub (m (r * p)).im (m (r₀ * p)).im
    linarith

end IGBlueprint.Lib.N75_0Fin
