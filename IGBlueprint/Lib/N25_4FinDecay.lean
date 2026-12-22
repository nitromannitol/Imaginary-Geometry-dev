import IGBlueprint.Lib.N25_4FinStep

/-!
# Node 25.4: decay of the Riesz vectors near a connected wall

`decay`: let every circle about `a` of radius less than `2^K (4t)` meet the complement of `W`, and
let `φ` be a test of size `C₀ / t²` in the annulus `t/4 < |x - a| < 4t`. If `V ⊆ W` contains the
part of `W` in the disk of radius `2^K (4t)`, then the Riesz vectors of `φ` in `W` and in `V`
differ by at most a constant times `C₀ θ^(K/2)`, with `θ < 1` universal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_4Fin

open LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3 N25_1Fin N25_3Fin

/-- The product of a test function with the cutoff. -/
def cutS (a : ℂ) (r : ℝ) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : zsSub ((⊤ : Opens ℂ) : Set ℂ) :=
  ⟨fun y => cut a r y * f.1 y, (contDiff_cut a r).mul f.2.1, f.2.2.1.mul_left, subset_univ _⟩

theorem en_nonneg (a : ℂ) (r : ℝ) (f : ℂ → ℝ) : 0 ≤ En a r f := integral_nonneg fun _ => sq_nonneg _

theorem en_le_total (a : ℂ) (r : ℝ) (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    En a r f.1 ≤ 2 * π * ‖gd f‖ ^ 2 := by
  rw [norm_gd_sq', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact setIntegral_le_integral (integrable_grad f) (ae_of_all _ fun x => sq_nonneg _)

/-- **One step.** -/
theorem hole_fill {D : ℝ} (hD : ∀ x, ‖fderiv ℝ (cut0 : ℂ → ℝ) x‖ ≤ D) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (f : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (hz : ∀ s ∈ Ioo r (2 * r), ∃ z, ‖z - a‖ = s ∧ f.1 z = 0)
    {u : HH} (hu : ⟪u, gd (cutS a r f)⟫ = 0) :
    En a r f.1 ≤ (1 - 1 / (2 + 32 * π ^ 2 * D ^ 2)) * En a (2 * r) f.1 +
      8 * π * (‖gd f - u‖ * ‖gd f‖) := by
  set C₁ := 2 + 32 * π ^ 2 * D ^ 2 with hC₁
  have hC : 1 ≤ C₁ := by have : 0 ≤ 32 * π ^ 2 * D ^ 2 := by positivity
                         linarith
  have h1 := cut_energy hD hr f.2.1 f.2.2.1 hz
  set S := ‖gd f‖
  set κ := ‖gd f - u‖
  set G := ‖gd (f - cutS a r f)‖ with hG
  have e1 : ∫ x, ‖fderiv ℝ (fun y => f.1 y - cut a r y * f.1 y) x‖ ^ 2 = 2 * π * G ^ 2 := by
    rw [hG, norm_gd_sq', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; rfl
  have e2 : ∫ x, ‖fderiv ℝ f.1 x‖ ^ 2 = 2 * π * S ^ 2 := by
    rw [norm_gd_sq', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [e1, e2] at h1
  have hκ : 0 ≤ κ := norm_nonneg _
  have hS : 0 ≤ S := norm_nonneg _
  have hG0 : 0 ≤ G := norm_nonneg _
  have h2 : ‖u‖ ≤ ‖u - gd (cutS a r f)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real, hu]
    linarith [sq_nonneg ‖gd (cutS a r f)‖]
  have h3 : ‖u - gd (cutS a r f)‖ ≤ κ + G := by
    have e : u - gd (cutS a r f) = -(gd f - u) + gd (f - cutS a r f) := by rw [map_sub]; abel
    rw [e]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  have h4 : S ≤ ‖u‖ + κ := by
    have := norm_add_le u (gd f - u)
    rwa [add_sub_cancel] at this
  have h5 : S ^ 2 - 4 * κ * S ≤ G ^ 2 := by
    by_cases h : S ≤ 2 * κ
    · nlinarith
    · have h6 : S - 2 * κ ≤ G := by linarith
      have h7 := pow_le_pow_left₀ (by linarith : 0 ≤ S - 2 * κ) h6 2
      nlinarith [sq_nonneg κ]
  have hE1 := en_nonneg a r f.1
  have h8 : C₁ * En a r f.1 ≤ (C₁ - 1) * En a (2 * r) f.1 + 8 * π * (κ * S) := by
    have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * π)
    nlinarith
  have hC0 : 0 < C₁ := by linarith
  have h10 : En a r f.1 ≤ ((C₁ - 1) * En a (2 * r) f.1 + 8 * π * (κ * S)) / C₁ := by
    rw [le_div_iff₀ hC0]; linarith
  refine h10.trans ?_
  have h11 : 8 * π * (κ * S) / C₁ ≤ 8 * π * (κ * S) := div_le_self (by positivity) hC
  have e3 : ((C₁ - 1) * En a (2 * r) f.1 + 8 * π * (κ * S)) / C₁ =
      (1 - 1 / C₁) * En a (2 * r) f.1 + 8 * π * (κ * S) / C₁ := by field_simp
  rw [e3]
  linarith

/-- The numerical iteration. -/
theorem iter {θ b : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hb : 0 ≤ b) {e : ℕ → ℝ} {K : ℕ}
    (h : ∀ j < K, e j ≤ θ * e (j + 1) + b) : e 0 ≤ θ ^ K * e K + b / (1 - θ) := by
  have key : ∀ k ≤ K, e 0 ≤ θ ^ k * e k + b * (1 - θ ^ k) / (1 - θ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 := mul_le_mul_of_nonneg_left (h k (by omega)) (pow_nonneg h0 k)
      have h4 : (1 - θ) ≠ 0 := by linarith
      have e1 : b * (1 - θ ^ (k + 1)) / (1 - θ) = b * (1 - θ ^ k) / (1 - θ) + θ ^ k * b := by
        field_simp; ring
      rw [e1, pow_succ]
      linarith
  refine (key K le_rfl).trans ?_
  have h2 : b * (1 - θ ^ K) / (1 - θ) ≤ b / (1 - θ) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_of_le_one_right hb (by linarith [pow_nonneg h0 K])
  linarith

theorem integrable_sq {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun z => g z ^ 2 := by
  have h1 : Continuous fun z => g z ^ 2 := hg.pow 2
  refine h1.integrable_of_hasCompactSupport (HasCompactSupport.intro hgc.isCompact fun z hz => ?_)
  rw [image_eq_zero_of_notMem_tsupport hz]
  exact zero_pow two_ne_zero

/-- **Pairing with a test in the annulus.** -/
theorem pair_bound {a : ℂ} {t C₀ : ℝ} (ht : 0 < t) (φ : TestC)
    (hφ : ∀ x, |φ x| ≤ C₀ / t ^ 2) (hφs : ∀ x, φ x ≠ 0 → t / 4 < ‖x - a‖ ∧ ‖x - a‖ < 4 * t)
    (f : zsSub ((⊤ : Opens ℂ) : Set ℂ))
    (hz : ∀ s ∈ Ioo (t / 4) (4 * t), ∃ z, ‖z - a‖ = s ∧ f.1 z = 0) :
    (∫ x, φ x * f.1 x) ^ 2 ≤ 1024 * π ^ 3 * C₀ ^ 2 * En a (4 * t) f.1 := by
  set A := Ann a (t / 4) (4 * t) with hA
  have hAm : MeasurableSet A := (isOpen_Ann _ _ _).measurableSet
  have hfc : Continuous f.1 := f.2.1.continuous
  have hsub : A ⊆ ball a (4 * t) := fun x hx => by rw [mem_ball, dist_eq_norm]; exact hx.2
  have e1 : ∫ x, φ x * f.1 x = ∫ x in A, φ x * f.1 x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      by_cases h : φ x = 0
      · rw [h, zero_mul]
      · exact absurd (hφs x h) hx).symm
  have i1 : Integrable (fun x => φ x ^ 2) := integrable_sq φ.continuous φ.hasCompactSupport
  have i2 : Integrable (fun x => f.1 x ^ 2) := integrable_sq hfc f.2.2.1
  have i3 : Integrable (fun x => φ x * f.1 x) := integrable_test_mul φ hfc
  have h1 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict A) i1.integrableOn i2.integrableOn
    i3.integrableOn
  -- the test
  have hvol : volume.real (ball a (4 * t)) = 16 * π * t ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    show (4 * t) ^ 2 * π = _
    ring
  have h2 : ∫ x in A, φ x ^ 2 ≤ C₀ ^ 2 / t ^ 4 * (16 * π * t ^ 2) := by
    calc ∫ x in A, φ x ^ 2 ≤ ∫ x in ball a (4 * t), φ x ^ 2 :=
          setIntegral_mono_set i1.integrableOn (ae_of_all _ fun x => sq_nonneg _) hsub.eventuallySubset
      _ ≤ ∫ _ in ball a (4 * t), C₀ ^ 2 / t ^ 4 := by
          refine setIntegral_mono_on i1.integrableOn (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun x _ => ?_
          have := pow_le_pow_left₀ (abs_nonneg _) (hφ x) 2
          rw [sq_abs] at this
          refine this.trans (le_of_eq ?_)
          rw [div_pow, ← pow_mul]
      _ = _ := by rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
  -- the function
  have hf1 : ContDiff ℝ 1 f.1 := f.2.1.of_le (by simp)
  have hH := hardy_annulus hf1 f.2.2.1 a (by positivity : 0 < t / 4) (by linarith : t / 4 < 4 * t) hz
  have hJ : IntegrableOn (fun x => f.1 x ^ 2 / ‖x - a‖ ^ 2) A := by
    refine ((i2.integrableOn (s := A)).const_mul (16 / t ^ 2)).mono' ?_ ?_
    · exact ((hfc.pow 2).measurable.div
        (by fun_prop : Continuous fun x : ℂ => ‖x - a‖ ^ 2).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict hAm] with x hx
      have hx0 : t / 4 < ‖x - a‖ := hx.1
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← one_div, div_le_div_iff₀ (by have := (by positivity : 0 < t / 4).trans hx0; positivity)
        (by positivity)]
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ t / 4) hx0.le 2
      nlinarith
  have h3 : ∫ x in A, f.1 x ^ 2 ≤ 16 * t ^ 2 * ∫ x in A, f.1 x ^ 2 / ‖x - a‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on i2.integrableOn (hJ.const_mul _) hAm fun x hx => ?_
    have hx0 : 0 < ‖x - a‖ := (by positivity : 0 < t / 4).trans hx.1
    have hx1 := pow_le_pow_left₀ hx0.le hx.2.le 2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (f.1 x)]
  have h4 : ∫ x in A, ‖fderiv ℝ f.1 x‖ ^ 2 ≤ En a (4 * t) f.1 :=
    setIntegral_mono_set (integrable_grad f).integrableOn (ae_of_all _ fun x => sq_nonneg _)
      (show A ⊆ {x | ‖x - a‖ < 4 * t} from fun x hx => hx.2).eventuallySubset
  have h5 : ∫ x in A, f.1 x ^ 2 ≤ 16 * t ^ 2 * (4 * π ^ 2 * En a (4 * t) f.1) := by
    refine h3.trans (mul_le_mul_of_nonneg_left (hH.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [e1]
  refine h1.trans ((mul_le_mul h2 h5 (integral_nonneg fun _ => sq_nonneg _)
    (by positivity)).trans (le_of_eq ?_))
  field_simp
  ring

theorem zero_off {W : Opens ℂ} (f : zsSub (W : Set ℂ)) {z : ℂ} (hz : z ∉ W) : f.1 z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (f.2.2.2 h)

/-- **Decay of the harmonic part near a wall that is met by all small circles.** -/
theorem decay : ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (W V : Opens ℂ) (a : ℂ) (t C₀ : ℝ) (K : ℕ) (φ : TestC), ZBAdmissible W → V ≤ W → 0 < t →
      0 ≤ C₀ → (∀ x, |φ x| ≤ C₀ / t ^ 2) →
      (∀ x, φ x ≠ 0 → t / 4 < ‖x - a‖ ∧ ‖x - a‖ < 4 * t) →
      (∀ s ∈ Ioo 0 (2 ^ K * (4 * t)), ∃ z, ‖z - a‖ = s ∧ z ∉ W) →
      (∀ z ∈ W, ‖z - a‖ < 2 ^ K * (4 * t) → z ∈ V) →
      ‖rv W φ - rv V φ‖ ^ 2 ≤ C * C₀ ^ 2 * θ ^ K := by
  obtain ⟨D, hD0, hD⟩ := exists_cut_bound
  set C₁ := 2 + 32 * π ^ 2 * D ^ 2 with hC₁
  have hC : 2 ≤ C₁ := by have : 0 ≤ 32 * π ^ 2 * D ^ 2 := by positivity
                         linarith
  have hi : 1 / C₁ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hC
  have hi0 : 0 < 1 / C₁ := by positivity
  refine ⟨1024 * π ^ 3 * (2 * π), 1 - 1 / C₁, by positivity, by linarith, by linarith,
    fun W V a t C₀ K φ hW hVW ht hC₀ hφ hφs hz hV => ?_⟩
  set θ := 1 - 1 / C₁ with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ < 1 := by linarith
  set u := rv W φ - rv V φ with hu
  have huW : u ∈ rg W := sub_mem (rv_mem _ _) (rg_mono hVW (rv_mem _ _))
  have huV : ∀ v ∈ rg V, ⟪u, v⟫ = 0 := fun v hv => by
    rw [hu, inner_sub_left, inner_rv_of_le hVW hW φ hv, sub_self]
  obtain ⟨f, hf⟩ := exists_seq_rg huW
  have hpow : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * (4 * t) := fun j => by positivity
  -- the energy near the wall
  have hE : ∀ n, En a (4 * t) (f n).1 ≤ θ ^ K * (2 * π * ‖gd (up (f n))‖ ^ 2) +
      8 * π * (‖gd (up (f n)) - u‖ * ‖gd (up (f n))‖) / (1 - θ) := by
    intro n
    have h1 := iter (e := fun j => En a (2 ^ j * (4 * t)) (f n).1) (K := K)
      (b := 8 * π * (‖gd (up (f n)) - u‖ * ‖gd (up (f n))‖)) hθ0 hθ1 (by positivity) (fun j hj => ?_)
    · simp only [pow_zero, one_mul] at h1
      refine h1.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_of_nonneg_left (en_le_total a _ (up (f n))) (pow_nonneg hθ0 K)
    · have hle : (2 : ℝ) ^ (j + 1) * (4 * t) ≤ 2 ^ K * (4 * t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have e : (2 : ℝ) ^ (j + 1) * (4 * t) = 2 * (2 ^ j * (4 * t)) := by ring
      show En a (2 ^ j * (4 * t)) (f n).1 ≤ θ * En a (2 ^ (j + 1) * (4 * t)) (f n).1 + _
      rw [e]
      refine hole_fill hD (hpow j) (up (f n)) (fun s hs => ?_) ?_
      · obtain ⟨z, hz1, hz2⟩ := hz s ⟨(hpow j).trans hs.1, hs.2.trans_le (e ▸ hle)⟩
        exact ⟨z, hz1, zero_off (f n) hz2⟩
      · refine huV _ ?_
        have hs : tsupport (fun y => cut a (2 ^ j * (4 * t)) y * (f n).1 y) ⊆ (V : Set ℂ) := by
          intro y hy
          have h2 := tsupport_cut (hpow j) (tsupport_mul_subset_left hy)
          have h3 := (f n).2.2.2 (tsupport_mul_subset_right hy)
          exact hV y h3 (lt_of_lt_of_le h2 (e ▸ hle))
        exact gd_mem (W := V) ⟨_, (contDiff_cut a _).mul (f n).2.1, (f n).2.2.1.mul_left, hs⟩
  -- the pairing
  have h4K : 4 * t ≤ 2 ^ K * (4 * t) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hP : ∀ n, ⟪rv W φ, gd (up (f n))⟫ ^ 2 ≤ 1024 * π ^ 3 * C₀ ^ 2 *
      (θ ^ K * (2 * π * ‖gd (up (f n))‖ ^ 2) +
        8 * π * (‖gd (up (f n)) - u‖ * ‖gd (up (f n))‖) / (1 - θ)) := by
    intro n
    rw [inner_rv_gd hW]
    refine (pair_bound ht φ hφ hφs (up (f n)) fun s hs => ?_).trans
      (mul_le_mul_of_nonneg_left (hE n) (by positivity))
    obtain ⟨z, hz1, hz2⟩ := hz s ⟨(by positivity : 0 < t / 4).trans hs.1, hs.2.trans_le h4K⟩
    exact ⟨z, hz1, zero_off (f n) hz2⟩
  -- the limit
  have hn : Tendsto (fun n => ‖gd (up (f n))‖) atTop (𝓝 ‖u‖) := hf.norm
  have hκ : Tendsto (fun n => ‖gd (up (f n)) - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hf
  have hl : Tendsto (fun n => ⟪rv W φ, gd (up (f n))⟫ ^ 2) atTop (𝓝 (⟪rv W φ, u⟫ ^ 2)) :=
    ((tendsto_const_nhds (x := rv W φ)).inner hf).pow 2
  have hr := (((hn.pow 2).const_mul (2 * π)).const_mul (θ ^ K)).add
    (((hκ.mul hn).const_mul (8 * π)).div_const (1 - θ))
  have h5 := le_of_tendsto_of_tendsto' hl (hr.const_mul (1024 * π ^ 3 * C₀ ^ 2)) hP
  have h6 : ⟪rv W φ, u⟫ = ‖u‖ ^ 2 := by
    have h7 : ⟪u, rv V φ⟫ = 0 := huV _ (rv_mem _ _)
    have h8 : ⟪rv W φ, u⟫ = ⟪u, u⟫ + ⟪rv V φ, u⟫ := by
      rw [← inner_add_left]; congr 1; rw [hu]; abel
    rw [h8, real_inner_comm u (rv V φ), h7, add_zero, real_inner_self_eq_norm_sq]
  rw [h6] at h5
  simp only [zero_mul, mul_zero, zero_div, add_zero] at h5
  by_cases h0 : ‖u‖ ^ 2 = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    refine le_of_mul_le_mul_right ?_ hp
    calc ‖u‖ ^ 2 * ‖u‖ ^ 2 = (‖u‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h5
      _ = _ := by ring

end IGBlueprint.Lib.N25_4Fin
