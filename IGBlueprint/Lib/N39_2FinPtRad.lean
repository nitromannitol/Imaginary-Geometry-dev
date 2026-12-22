import IGBlueprint.Lib.N39_2FinPtLaw
import IGBlueprint.Lib.N39_2FinPtHit
import IGBlueprint.Lib.N20_1Rotate

/-!
# The one-point estimate for a ray with a weight zero mark

`RadStep`: the bound for the radial ray without marks at marks `w` with `‖w‖ > 4/29`. `radStep_of` takes it from the
exact statement of Alberts, Kozdron and Lawler (`External.AlbertsKozdronLawler`). `drop_bound` carries it to every
start and to rays with marks of weight zero.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib

/-- The one-point estimate for the radial ray without marks. -/
def RadStep : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : ℂ) (ε : ℝ), 4 / 29 < ‖w‖ → ‖w‖ < 1 → 0 < ε → ε ≤ 1 / 2 →
    radial 2 0 ⟨0, []⟩ {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ (3 / 4 : ℝ))

theorem radStep_of
    (h : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x y ε : ℝ, x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) → 0 < y → y ≤ 1 → 0 < ε → ε ≤ 1 / 2 →
        let w : ℂ := Complex.exp (2 * Complex.I * (x + y * Complex.I))
        let S : ℝ := y / ‖(x + y * Complex.I : ℂ)‖
        let E : Set Radial := {r | ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, w ∈ r.dom t →
          (1 - ‖r.g t w‖ ^ 2) / ‖deriv (r.g t) w‖ ≤ (ε + δ) * (1 - ‖w‖ ^ 2)}
        ENNReal.ofReal (c₁ * S ^ 3 * ε ^ (3 / 4 : ℝ)) ≤ radial 2 0 ⟨0, []⟩ E ∧
          radial 2 0 ⟨0, []⟩ E ≤ ENNReal.ofReal (c₂ * S ^ 3 * ε ^ (3 / 4 : ℝ))) : RadStep := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := h
  have hc : 0 < c₂ := h1.trans h2
  refine ⟨c₂, hc, fun w ε hw hw1 hε hε2 => ?_⟩
  have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) hw
  let y : ℝ := -Real.log ‖w‖ / 2
  let x : ℝ := w.arg / 2
  have hlog : Real.log ‖w‖ < 0 := Real.log_neg hw0 hw1
  have hy : 0 < y := by simp only [y]; linarith
  have hy1 : y ≤ 1 := by
    have h4 : -2 ≤ Real.log ‖w‖ := by
      rw [Real.le_log_iff_exp_le hw0]
      refine le_trans ?_ hw.le
      have h5 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), h6]
      nlinarith
    simp only [y]; linarith
  have hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h4 := Complex.neg_pi_lt_arg w
    have h5 := Complex.arg_le_pi w
    constructor <;> simp only [x] <;> linarith
  have hwe : Complex.exp (2 * Complex.I * (x + y * Complex.I)) = w := by
    have h4 : 2 * Complex.I * ((x : ℂ) + y * Complex.I) = (Real.log ‖w‖ : ℂ) + w.arg * Complex.I := by
      simp only [x, y]
      push_cast
      linear_combination (-(Real.log ‖w‖ : ℂ)) * Complex.I_mul_I
    rw [h4, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw0]
    exact Complex.norm_mul_exp_arg_mul_I w
  have h4 := (h3 x y ε hx hy hy1 hε hε2).2
  simp only [hwe] at h4
  refine (measure_mono ?_).trans (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro r ⟨t, ht, hd⟩ δ hδ
    refine ⟨t, fun _ => hd.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)⟩
    nlinarith [norm_nonneg w]
  · have h5 : y / ‖(x + y * Complex.I : ℂ)‖ ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      have := Complex.abs_im_le_norm (x + y * Complex.I : ℂ)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re] at this
      have h6 := le_abs_self (0 + (y * 1 + 0 * 0))
      linarith
    have h6 : (y / ‖(x + y * Complex.I : ℂ)‖) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h5
    have h7 : 0 ≤ ε ^ (3 / 4 : ℝ) := Real.rpow_nonneg hε.le _
    exact mul_le_mul_of_nonneg_right (by nlinarith) h7

/-- The drop is carried by a rotation. -/
theorem drop_rotate {W : Angle} (hW : Continuous W) {w : ℂ} {ε : ℝ} (h : Drop w ε W) (c : ℝ) :
    Drop (cis c * w) ε (fun s => c + W s) := by
  obtain ⟨t, ht, h1⟩ := h
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hm : ∀ z ∈ radialDomain W t, radialMap (fun s => c + W s) t (cis c * z) = cis c * radialMap W t z := by
    rintro z ⟨y, hy⟩
    rw [radialMap_eq (N20_1.DiskSol.rotate hy c), radialMap_eq hy]
  have hcc : ∀ z : ℂ, cis (-c) * (cis c * z) = z := fun z => by
    rw [← mul_assoc, cis_mul_cis, neg_add_cancel]; simp [cis]
  have hcc' : ∀ z : ℂ, cis c * (cis (-c) * z) = z := fun z => by
    rw [← mul_assoc, cis_mul_cis, add_neg_cancel]; simp [cis]
  have hg := N21_1Pair.radialMap_deriv_inverse hWc ht
  set g' := (deriv (radialInv W t) (radialMap W t w))⁻¹
  have hd : HasDerivAt (radialMap (fun s => c + W s) t) (cis c * (g' * cis (-c))) (cis c * w) := by
    have h2 : HasDerivAt (fun z => cis (-c) * z) (cis (-c)) (cis c * w) := by
      simpa using (hasDerivAt_id (cis c * w)).const_mul (cis (-c))
    have h3 : HasDerivAt (radialMap W t) g' (cis (-c) * (cis c * w)) := by rwa [hcc]
    have h4 := (h3.comp (cis c * w) h2).const_mul (cis c)
    refine h4.congr_of_eventuallyEq ?_
    have h5 : ∀ᶠ z in 𝓝 (cis c * w), cis (-c) * z ∈ radialDomain W t := by
      refine h2.continuousAt.eventually_mem ((RadGen.isOpen_radialDomain hWc).mem_nhds ?_)
      rwa [hcc]
    filter_upwards [h5] with z hz
    have h6 := hm _ hz
    rw [hcc'] at h6
    exact h6
  refine ⟨t, by rw [N20_1.radialDomain_rotate]; exact ⟨w, ht, rfl⟩, ?_⟩
  rw [hd.deriv, hm w ht]
  rw [hg.deriv] at h1
  simpa only [norm_mul, norm_cis, one_mul, mul_one] using h1

/-- **The one-point estimate for every start and marks of weight zero.** -/
theorem drop_bound {C : ℝ}
    (hC : ∀ (w : ℂ) (ε : ℝ), 4 / 29 < ‖w‖ → ‖w‖ < 1 → 0 < ε → ε ≤ 1 / 2 →
      radial 2 0 ⟨0, []⟩ {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ (3 / 4 : ℝ)))
    {a : CircleWord} (ha : ∀ i, a.ρ i = 0) {ν : Measure Radial} (h : RadialLaw 2 0 a ν) {w : ℂ} {ε : ℝ}
    (hw : 4 / 29 < ‖w‖) (hw1 : ‖w‖ < 1) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ν {r | Drop w ε r.W} ≤ ENNReal.ofReal (C * ε ^ (3 / 4 : ℝ)) := by
  have hn : ‖cis (-a.w) * w‖ = ‖w‖ := by rw [norm_mul, norm_cis, one_mul]
  refine le_trans ?_ ((bare_bound ha h {r | Drop (cis (-a.w) * w) ε r.W}).trans
    (hC _ ε (by rwa [hn]) (by rwa [hn]) hε hε2))
  refine measure_mono_ae ?_
  filter_upwards [ae_cts h] with r hr hd
  have h1 := drop_rotate hr.1 hd (-a.w)
  have h2 : (fun s => -a.w + r.W s) = frm a.w r := by
    funext s
    simp only [frm]
    ring
  rw [h2] at h1
  exact h1

end IGBlueprint.Lib.N39_2Fin
