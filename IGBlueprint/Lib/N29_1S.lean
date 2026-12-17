import IGBlueprint.Lib.N29_1R

/-!
# Node 29.1, step 4b: the radial inverse map is close to the identity for small times

A backward radial trajectory either stays at distance `κ` from the driver (then it moves by at
most `2T/κ`), or it comes within `κ` of the driver at some time `r₀`. In the second case its log
lift `ℓ` (with `y = e^ℓ`) has angle trapped between the extreme driver values up to
`√((3κ/2)² + 2πT)` (barrier lemma, the angle moves away from the driver forward in time and
towards it backward), and `(1-|y|)² + 4r` is nondecreasing. Hence
`‖radialInv W T v - v‖ ≤ 2T/κ + 2(√(κ²+4T) + osc W + √((3κ/2)²+2πT))`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Real
open scoped NNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

variable {W : Angle}

theorem norm_lt_one_of_mem_D {z : ℂ} (h : z ∈ D) : ‖z‖ < 1 := mem_ball_zero_iff.1 h

theorem solOn_far {δ : ℝ} (hδ : 0 ≤ δ) {y : ℝ → ℂ} (hy : SolOn W 0 δ y) {κ : ℝ} (hκ : 0 < κ)
    (hfar : ∀ r ∈ Icc 0 δ, κ ≤ ‖cis (W r.toNNReal) - y r‖) : ‖y δ - y 0‖ ≤ 2 / κ * δ := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (a := 0) (b := δ)
    (f' := fun r => radField W r (y r)) (C := 2 / κ) (fun r hr => (hy r hr).2)
    (fun r hr => norm_radField_le W r (norm_lt_one_of_mem_D (hy r (Ico_subset_Icc_self hr)).1)
      hκ (hfar r (Ico_subset_Icc_self hr))) δ ⟨hδ, le_rfl⟩
  simpa using this

theorem cis_neg_mul_cis (x : ℝ) : cis (-x) * cis x = 1 := by
  unfold cis
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem radQ_solOn_continuousOn {δ : ℝ} (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 δ))
    {y : ℝ → ℂ} (hy : SolOn W 0 δ y) :
    ContinuousOn (fun u => radQ (y u * cis (-W u.toNNReal))) (Icc 0 δ) := by
  have hyc : ContinuousOn y (Icc 0 δ) := fun r hr => (hy r hr).2.continuousWithinAt
  have hc : ContinuousOn (fun u : ℝ => cis (-W u.toNNReal)) (Icc 0 δ) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hW.neg).mul continuousOn_const)
  have hne : ∀ u ∈ Icc (0 : ℝ) δ, (1 : ℂ) - y u * cis (-W u.toNNReal) ≠ 0 := by
    intro u hu h
    have hD := norm_lt_one_of_mem_D (hy u hu).1
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    linarith
  unfold radQ
  exact (continuousOn_const.add (hyc.mul hc)).div (continuousOn_const.sub (hyc.mul hc)) hne

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (h : HasDerivAt f f' r) :
    HasDerivAt (fun u => (f u).re) f'.re r := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h
  exact this

theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (h : HasDerivAt f f' r) :
    HasDerivAt (fun u => (f u).im) f'.im r := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h
  exact this

/-- A trajectory that comes within `κ` of the driver stays near the driver value at that time. -/
theorem solOn_near {δ : ℝ} (hδ : 0 ≤ δ) (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 δ))
    {y : ℝ → ℂ} (hy : SolOn W 0 δ y) {m M κ : ℝ}
    (hmM : ∀ r ∈ Icc 0 δ, W r.toNNReal ∈ Icc m M) (hMm : M - m ≤ π / 2) (hκ : 0 < κ)
    (hκ2 : κ ≤ 1 / 2) (hs : (3 / 2 * κ) ^ 2 + 2 * π * δ < (π / 2) ^ 2) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc 0 δ) (hnear : ‖cis (W r₀.toNNReal) - y r₀‖ < κ) :
    ∀ r ∈ Icc 0 δ, ‖y r - cis (W r₀.toNNReal)‖ ≤
      √(κ ^ 2 + 4 * δ) + (M - m) + √((3 / 2 * κ) ^ 2 + 2 * π * δ) := by
  set w : ℝ → ℝ := fun r => W r.toNNReal with hw
  set c₀ := cis (w r₀)
  set ζ₀ := y r₀ * cis (-w r₀)
  have hζ₀1 : ‖ζ₀ - 1‖ < κ := by
    have : ζ₀ - 1 = (y r₀ - c₀) * cis (-w r₀) := by
      show y r₀ * cis (-w r₀) - 1 = (y r₀ - cis (w r₀)) * cis (-w r₀)
      rw [sub_mul, mul_comm (cis (w r₀)), cis_neg_mul_cis]
    rw [this, norm_mul, norm_cis, mul_one, norm_sub_rev]
    exact hnear
  have hζ₀ : ζ₀ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hζ₀1
    linarith
  have hlog : ‖Complex.log ζ₀‖ ≤ 3 / 2 * κ := by
    have h1 : ‖ζ₀ - 1‖ ≤ 1 / 2 := hζ₀1.le.trans hκ2
    have := Complex.norm_log_one_add_half_le_self h1
    rw [add_sub_cancel] at this
    linarith
  have harg : |(Complex.log ζ₀).im| ≤ 3 / 2 * κ := (Complex.abs_im_le_norm _).trans hlog
  -- the extended speed and the log lift
  set A₀ := fun u => radQ (y u * cis (-W u.toNNReal))
  have hA₀ := radQ_solOn_continuousOn hW hy
  set A := fun u => A₀ (projIcc 0 δ hδ u)
  have hA : Continuous A :=
    hA₀.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u => (projIcc 0 δ hδ u).2)
  have hAu : ∀ u ∈ Icc 0 δ, A u = A₀ u := fun u hu => by
    show A₀ (projIcc 0 δ hδ u) = A₀ u
    rw [projIcc_of_mem hδ hu]
  set L₀ : ℂ := Complex.log ζ₀ + (w r₀ : ℂ) * Complex.I
  set ℓ := fun r => L₀ + ∫ u in r₀..r, A u
  have hℓ : ∀ r, HasDerivAt ℓ (A r) r := fun r =>
    (hA.integral_hasStrictDerivAt r₀ r).hasDerivAt.const_add L₀
  have hℓ0 : ℓ r₀ = L₀ := by simp [ℓ]
  have hL₀ : Complex.exp L₀ = y r₀ := by
    show Complex.exp (Complex.log ζ₀ + (w r₀ : ℂ) * Complex.I) = y r₀
    rw [Complex.exp_add, Complex.exp_log hζ₀]
    show y r₀ * cis (-w r₀) * cis (w r₀) = y r₀
    rw [mul_assoc, cis_neg_mul_cis, mul_one]
  -- `y = exp ℓ` on the interval
  have hyℓ : ∀ r ∈ Icc 0 δ, y r = Complex.exp (ℓ r) := by
    set E := fun u => y u * Complex.exp (-ℓ u)
    have hyc : ContinuousOn y (Icc 0 δ) := fun r hr => (hy r hr).2.continuousWithinAt
    have hEc : ContinuousOn E (Icc 0 δ) := hyc.mul (Continuous.continuousOn
      (Complex.continuous_exp.comp (continuous_iff_continuousAt.2
        fun r => (hℓ r).continuousAt).neg))
    have hE : ∀ u ∈ Ico 0 δ, HasDerivWithinAt E 0 (Ici u) u := by
      intro u hu
      have hu' := Ico_subset_Icc_self hu
      have h1 := (hy u hu').2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
      have h2 := ((hℓ u).neg.cexp).hasDerivWithinAt (s := Ici u)
      refine (h1.mul h2).congr_deriv ?_
      rw [hAu u hu']
      unfold radField
      ring
    have hconst := constant_of_has_deriv_right_zero hEc hE
    intro r hr
    have e1 := hconst r hr
    have e2 := hconst r₀ hr₀
    have hEr₀ : E r₀ = 1 := by
      show y r₀ * Complex.exp (-ℓ r₀) = 1
      rw [hℓ0, Complex.exp_neg, hL₀]
      have : y r₀ ≠ 0 := by
        rw [← hL₀]
        exact Complex.exp_ne_zero _
      field_simp
    have hEr : E r = 1 := by rw [e1, ← e2, hEr₀]
    have : y r * Complex.exp (-ℓ r) = 1 := hEr
    rw [Complex.exp_neg] at this
    field_simp at this
    exact this
  -- real coordinates
  set x := fun r => (ℓ r).re
  set φ := fun r => (ℓ r).im
  have hx : ∀ r, HasDerivAt x (A r).re r := fun r => hasDerivAt_re (hℓ r)
  have hφ : ∀ r, HasDerivAt φ (A r).im r := fun r => hasDerivAt_im (hℓ r)
  have hφ0 : φ r₀ = (Complex.log ζ₀).im + w r₀ := by
    show (ℓ r₀).im = _
    rw [hℓ0]
    simp [L₀]
  have hyx : ∀ r ∈ Icc 0 δ, ‖y r‖ = Real.exp (x r) := by
    intro r hr
    rw [hyℓ r hr, Complex.norm_exp]
  have hxneg : ∀ r ∈ Icc 0 δ, x r < 0 := by
    intro r hr
    have := norm_lt_one_of_mem_D (hy r hr).1
    rw [hyx r hr] at this
    exact Real.exp_lt_one_iff.1 this
  have hAexp : ∀ r ∈ Icc 0 δ,
      A r = radQ (Complex.exp (x r + ((φ r - w r : ℝ) : ℂ) * Complex.I)) := by
    intro r hr
    rw [hAu r hr]
    show radQ (y r * cis (-w r)) = _
    congr 1
    rw [hyℓ r hr]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (ℓ r)]
    push_cast
    ring
  have hφM0 : max (φ r₀ - M) 0 ≤ 3 / 2 * κ := by
    apply max_le _ (by positivity)
    rw [hφ0]
    have := (hmM r₀ hr₀).2
    have := (abs_le.1 harg).2
    linarith
  have hφm0 : max (m - φ r₀) 0 ≤ 3 / 2 * κ := by
    apply max_le _ (by positivity)
    rw [hφ0]
    have := (hmM r₀ hr₀).1
    have := (abs_le.1 harg).1
    linarith
  set s := √((3 / 2 * κ) ^ 2 + 2 * π * δ)
  have hsq : ∀ a : ℝ, max a 0 ≤ 3 / 2 * κ → max a 0 ^ 2 ≤ (3 / 2 * κ) ^ 2 := fun a ha =>
    pow_le_pow_left₀ (le_max_right _ _) ha 2
  have hpi : 0 < π / 2 := by positivity
  have h32 : 3 / 2 * κ ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_pos])
  -- upper angular bound
  have hθpos : ∀ r ∈ Icc 0 δ, 0 < φ r - M → φ r - M < π / 2 → φ r - w r ∈ Ioo 0 π := by
    intro r hr h1 h2
    have := hmM r hr
    constructor <;> linarith [this.1, this.2]
  have hθneg : ∀ r ∈ Icc 0 δ, 0 < m - φ r → m - φ r < π / 2 → φ r - w r ∈ Ioo (-π) 0 := by
    intro r hr h1 h2
    have := hmM r hr
    constructor <;> linarith [this.1, this.2]
  have hup : ∀ r ∈ Icc 0 δ, φ r - M ≤ s := by
    intro r hr
    rcases le_total r₀ r with hle | hle
    · have hb := barrier (f := fun r => φ r - M) (f' := fun r => (A r).im) (a := r₀) (b := δ)
        (K := π) (L := π / 2) (fun r => (hφ r).sub_const M) (by
          intro u hu h1 h2
          have hu' : u ∈ Icc 0 δ := ⟨hr₀.1.trans hu.1, hu.2⟩
          have hθ := hθpos u hu' h1 h2
          rw [hAexp u hu']
          obtain ⟨hi0, hi1⟩ := im_radQ_exp_pos (hxneg u hu') hθ
          have hle' : φ u - M ≤ φ u - w u := by linarith [(hmM u hu').2]
          calc (φ u - M) * _ ≤ (φ u - w u) * (π / (φ u - w u)) := by
                apply mul_le_mul hle' hi1 hi0 hθ.1.le
            _ = π := by field_simp [hθ.1.ne'])
        Real.pi_pos.le hpi (by
          have := hsq _ hφM0
          nlinarith [hr₀.1, Real.pi_pos]) r ⟨hle, hr.2⟩
      refine hb.trans (Real.sqrt_le_sqrt ?_)
      have := hsq _ hφM0
      nlinarith [hr.2, hr₀.1, Real.pi_pos]
    · have hb := barrier_back (f := fun r => φ r - M) (f' := fun r => (A r).im) (a := 0) (b := r₀)
        (K := 0) (L := π / 2) (fun r => (hφ r).sub_const M) (by
          intro u hu h1 h2
          have hu' : u ∈ Icc 0 δ := ⟨hu.1, hu.2.trans hr₀.2⟩
          have hθ := hθpos u hu' h1 h2
          rw [hAexp u hu']
          have hi0 := (im_radQ_exp_pos (hxneg u hu') hθ).1
          simp only [neg_zero]
          exact mul_nonneg h1.le hi0)
        le_rfl hpi (by
          have := hsq _ hφM0
          nlinarith [Real.pi_pos]) r ⟨hr.1, hle⟩
      simp only [mul_zero, zero_mul, add_zero] at hb
      rw [Real.sqrt_sq (le_max_right _ _)] at hb
      linarith
  have hdown : ∀ r ∈ Icc 0 δ, m - φ r ≤ s := by
    intro r hr
    rcases le_total r₀ r with hle | hle
    · have hb := barrier (f := fun r => m - φ r) (f' := fun r => -(A r).im) (a := r₀) (b := δ)
        (K := π) (L := π / 2) (fun r => (hφ r).const_sub m) (by
          intro u hu h1 h2
          have hu' : u ∈ Icc 0 δ := ⟨hr₀.1.trans hu.1, hu.2⟩
          have hθ := hθneg u hu' h1 h2
          rw [hAexp u hu']
          obtain ⟨hi0, hi1⟩ := im_radQ_exp_neg (hxneg u hu') hθ
          have hθ' : 0 < -(φ u - w u) := by linarith [hθ.2]
          have hle' : m - φ u ≤ -(φ u - w u) := by linarith [(hmM u hu').1]
          have hi1' : -(radQ (Complex.exp (x u + ((φ u - w u : ℝ) : ℂ) * Complex.I))).im ≤
              π / -(φ u - w u) := by
            rw [div_neg]
            linarith
          calc (m - φ u) * -(radQ _).im ≤ (-(φ u - w u)) * (π / -(φ u - w u)) := by
                apply mul_le_mul hle' hi1' (by linarith) hθ'.le
            _ = π := by field_simp [hθ'.ne', hθ.2.ne])
        Real.pi_pos.le hpi (by
          have := hsq _ hφm0
          nlinarith [hr₀.1, Real.pi_pos]) r ⟨hle, hr.2⟩
      refine hb.trans (Real.sqrt_le_sqrt ?_)
      have := hsq _ hφm0
      nlinarith [hr.2, hr₀.1, Real.pi_pos]
    · have hb := barrier_back (f := fun r => m - φ r) (f' := fun r => -(A r).im) (a := 0)
        (b := r₀) (K := 0) (L := π / 2) (fun r => (hφ r).const_sub m) (by
          intro u hu h1 h2
          have hu' : u ∈ Icc 0 δ := ⟨hu.1, hu.2.trans hr₀.2⟩
          have hθ := hθneg u hu' h1 h2
          rw [hAexp u hu']
          have hi0 := (im_radQ_exp_neg (hxneg u hu') hθ).1
          simp only [neg_zero]
          exact mul_nonneg h1.le (by linarith))
        le_rfl hpi (by
          have := hsq _ hφm0
          nlinarith [Real.pi_pos]) r ⟨hr.1, hle⟩
      simp only [mul_zero, zero_mul, add_zero] at hb
      rw [Real.sqrt_sq (le_max_right _ _)] at hb
      linarith
  -- radial bound
  have hrad : ∀ r ∈ Icc 0 δ, 1 - ‖y r‖ ≤ √(κ ^ 2 + 4 * δ) := by
    have hq0 : 1 - ‖y r₀‖ < κ := by
      have := norm_sub_norm_le c₀ (y r₀)
      rw [norm_cis] at this
      linarith
    have hq0' : 0 ≤ 1 - ‖y r₀‖ := by linarith [norm_lt_one_of_mem_D (hy r₀ hr₀).1]
    have hκs : κ ≤ √(κ ^ 2 + 4 * δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    intro r hr
    rcases le_total r₀ r with hle | hle
    · have := (SolOn.norm_mono hy) hr₀ hr hle
      simp only at this
      linarith
    · set g := fun r => (1 - Real.exp (x r)) ^ 2 + 4 * r
      have hg : ∀ r, HasDerivAt g (2 * (1 - Real.exp (x r)) * (-(Real.exp (x r) * (A r).re)) + 4)
          r := by
        intro r
        have h1 := (((hx r).exp.const_sub 1).pow 2).add ((hasDerivAt_id r).const_mul 4)
        refine h1.congr_deriv ?_
        simp <;> ring
      have hmono : MonotoneOn g (Icc 0 δ) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
        · exact fun r _ => (hg r).continuousAt.continuousWithinAt
        · exact fun r _ => (hg r).hasDerivWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu' : u ∈ Icc 0 δ := ⟨hu.1.le, hu.2.le⟩
          have hn : ‖Complex.exp (x u + ((φ u - w u : ℝ) : ℂ) * Complex.I)‖ = Real.exp (x u) := by
            rw [Complex.norm_exp]
            simp
          have hb := radial_bound (ζ := Complex.exp (x u + ((φ u - w u : ℝ) : ℂ) * Complex.I))
            (by rw [hn]; exact Real.exp_lt_one_iff.2 (hxneg u hu'))
          rw [hn, ← hAexp u hu'] at hb
          nlinarith
      have h := hmono ⟨hr.1, hr.2⟩ hr₀ hle
      simp only [g] at h
      rw [← hyx r hr, ← hyx r₀ hr₀] at h
      have hq : 0 ≤ 1 - ‖y r‖ := by linarith [norm_lt_one_of_mem_D (hy r hr).1]
      apply Real.le_sqrt_of_sq_le
      nlinarith [hr₀.2, hr.1]
  -- assemble
  intro r hr
  have hyr : y r = (Real.exp (x r) : ℂ) * Complex.exp (φ r * Complex.I) := by
    rw [hyℓ r hr, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (ℓ r)]
  have h1 : ‖y r - Complex.exp (φ r * Complex.I)‖ = 1 - ‖y r‖ := by
    rw [hyx r hr, hyr, ← sub_one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := Real.exp_lt_one_iff.2 (hxneg r hr)
    rw [abs_of_neg (by linarith)]
    ring
  have h2 : ‖Complex.exp (φ r * Complex.I) - c₀‖ ≤ |φ r - w r₀| := by
    have : Complex.exp (φ r * Complex.I) - c₀ =
        c₀ * (Complex.exp (Complex.I * ((φ r - w r₀ : ℝ) : ℂ)) - 1) := by
      show _ = cis (w r₀) * _
      unfold cis
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [this, norm_mul, norm_cis, one_mul]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := φ r - w r₀)
    rwa [Real.norm_eq_abs] at this
  have h3 : |φ r - w r₀| ≤ (M - m) + s := by
    have := hmM r₀ hr₀
    rw [abs_le]
    constructor
    · linarith [hdown r hr, this.2]
    · linarith [hup r hr, this.1]
  calc ‖y r - c₀‖ ≤ ‖y r - Complex.exp (φ r * Complex.I)‖ +
        ‖Complex.exp (φ r * Complex.I) - c₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ √(κ ^ 2 + 4 * δ) + ((M - m) + s) := by
        rw [h1]
        exact add_le_add (hrad r hr) (h2.trans h3)
    _ = _ := by ring

/-- **The radial inverse map is uniformly close to the identity for small times.** -/
theorem norm_radialInv_sub_le {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {m M κ : ℝ}
    (hmM : ∀ r ∈ Icc (0 : ℝ) T, W r.toNNReal ∈ Icc m M) (hMm : M - m ≤ π / 2) (hκ : 0 < κ)
    (hκ2 : κ ≤ 1 / 2) (hs : (3 / 2 * κ) ^ 2 + 2 * π * T < (π / 2) ^ 2) {v : ℂ} (hv : v ∈ D) :
    ‖radialInv W T v - v‖ ≤
      2 / κ * T + 2 * (√(κ ^ 2 + 4 * T) + (M - m) + √((3 / 2 * κ) ^ 2 + 2 * π * T)) := by
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hv
  rw [radialInv_eq_of_solOn hW hv hy hyT, ← hyT, norm_sub_rev]
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hB : 0 ≤ √(κ ^ 2 + 4 * T) + (M - m) + √((3 / 2 * κ) ^ 2 + 2 * π * T) := by
    have : 0 ≤ M - m := by
      have := hmM 0 ⟨le_rfl, hT⟩
      linarith [this.1, this.2]
    positivity
  by_cases hfar : ∀ r ∈ Icc (0 : ℝ) T, κ ≤ ‖cis (W r.toNNReal) - y r‖
  · have := solOn_far hT hy hκ hfar
    nlinarith
  · push_neg at hfar
    obtain ⟨r₀, hr₀, hnear⟩ := hfar
    have hn := solOn_near hT hW hy hmM hMm hκ hκ2 hs hr₀ hnear
    have h1 := hn T ⟨hT, le_rfl⟩
    have h2 := hn 0 ⟨le_rfl, hT⟩
    have : ‖y T - y 0‖ ≤ ‖y T - cis (W r₀.toNNReal)‖ + ‖y 0 - cis (W r₀.toNNReal)‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (y T) (cis (W r₀.toNNReal)) (y 0)
      rwa [norm_sub_rev (cis _) (y 0)] at this
    have hκT : 0 ≤ 2 / κ * T := by positivity
    linarith

end IGBlueprint.Lib.N29_1
