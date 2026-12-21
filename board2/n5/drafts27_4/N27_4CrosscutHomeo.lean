import IGBlueprint.S27Order
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N27_4ChordStraighten

/-!
# Node 27.4, part 51: explicit compactly supported Jordan crosscut homeomorphism `G : ℂ ≃ₜ ℂ`

Builds the concrete compactly supported plane homeomorphism `G : ℂ ≃ₜ ℂ` required by
`N27_4ChordStraighten.pasted_onSide_and_signed_of_straightening`:
* `homeoOfCompactlySupportedBijection`: any continuous bijection `f : ℂ → ℂ` equal to `id` for
  `‖z‖ ≥ M` is a `Homeomorph ℂ ℂ` (via `Continuous.homeoOfEquivCompactToT2` on `closedBall 0 M`).
* `annularTwist_continuousOn` & `annularTwist_bijOn`: proves `annularTwist R θ₀` is a continuous
  bijection on `{z : ℂ | R ≤ ‖z‖}` onto itself (preserving `‖z‖`, fixing `ℝ`, preserving `H`, and
  equaling `id` for `‖z‖ ≥ 2 * R`), including continuity across the branch cut `(-∞, -R]`!
* `homeo_of_disk_and_annularTwist`: glues any continuous bijection `Φ_in : closedBall 0 R → closedBall 0 R`
  matching `annularTwist R θ₀` on `sphere 0 R` with `annularTwist R θ₀` on `{R ≤ ‖z‖}` into a
  global compactly supported `G : ℂ ≃ₜ ℂ` (`G z = z` for `‖z‖ ≥ 2 * R`, `G(H) = H`)!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### 1. Homeomorphism gluing from `closedBall 0 M` and `id` outside -/

/-- Any continuous bijection `f : ℂ → ℂ` equal to `id` outside `ball 0 M` (`0 < M`) is
automatically a global `Homeomorph ℂ ℂ` (using compactness of `closedBall 0 M`)! -/
def homeoOfCompactlySupportedBijection (f : ℂ → ℂ) {M : ℝ} (hM : 0 < M)
    (hcont : Continuous f) (hbij : Function.Bijective f)
    (hsupp : ∀ z : ℂ, M ≤ ‖z‖ → f z = z) : ℂ ≃ₜ ℂ := by
  let e : ℂ ≃ ℂ := Equiv.ofBijective f hbij
  have hcb_maps : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) M → f z ∈ Metric.closedBall (0 : ℂ) M := fun z hz => by
    by_contra hnot
    have hgt : M < ‖f z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    have heq : f (f z) = f z := hsupp (f z) hgt.le
    have hfz : f z = z := hbij.1 heq
    have hzM : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith [hfz ▸ hgt]
  have hcb_symm : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) M → e.symm w ∈ Metric.closedBall (0 : ℂ) M := fun w hw => by
    by_contra hnot
    have hgt : M < ‖e.symm w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    have h1 : w = f (e.symm w) := (e.apply_symm_apply w).symm
    have h2 : f (e.symm w) = e.symm w := hsupp (e.symm w) hgt.le
    have hwM : ‖w‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    linarith [h1.trans h2 ▸ hgt]
  have hsymm_supp : ∀ w : ℂ, M ≤ ‖w‖ → e.symm w = w := fun w hw => by
    have h1 : e w = w := hsupp w hw
    exact e.symm_apply_eq.2 h1.symm
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) M) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) M)
  let e_cb : Metric.closedBall (0 : ℂ) M ≃ₜ Metric.closedBall (0 : ℂ) M :=
    Continuous.homeoOfEquivCompactToT2
      (f :=
        { toFun := fun z => ⟨f z.1, hcb_maps z.1 z.2⟩
          invFun := fun w => ⟨e.symm w.1, hcb_symm w.1 w.2⟩
          left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
          right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1) })
      ((hcont.comp continuous_subtype_val).codRestrict _)
  have hsymm_cont : Continuous e.symm := by
    have h1 : ContinuousOn e.symm (Metric.closedBall (0 : ℂ) M) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e_cb.symm.continuous).congr fun _ => rfl
    have h2 : ContinuousOn e.symm {w : ℂ | M ≤ ‖w‖} :=
      continuousOn_id.congr fun w hw => hsymm_supp w hw
    have huniv : (univ : Set ℂ) = Metric.closedBall (0 : ℂ) M ∪ {w : ℂ | M ≤ ‖w‖} := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right, le_total]
    rw [continuous_iff_continuousOn_univ, huniv]
    exact h1.union_of_isClosed h2 Metric.isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
  exact
    { toEquiv := e
      continuous_toFun := hcont
      continuous_invFun := hsymm_cont }

/-! ### 2. Continuity and bijectivity of `annularTwist R θ₀` on `{z : ℂ | R ≤ ‖z‖}` -/

/-- Continuity of `annularTwist R θ₀` on `{z : ℂ | R ≤ ‖z‖}` (including across the negative real
ray `(-∞, -R]`, where `arg z → ±π` both map to `exp(±π I) = -1`!). -/
theorem annularTwist_continuousOn {R θ₀ : ℝ} (hR : 0 < R) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) :
    ContinuousOn (annularTwist R θ₀) {z : ℂ | R ≤ ‖z‖} := by
  have hpi := pwAngle_pi hθ₀
  have hmpi : pwAngle θ₀ (-Real.pi) = -Real.pi := by rw [pwAngle_neg, hpi]
  -- Define `lamOf z := max 0 (min 1 ((2 * R - ‖z‖) / R))` (continuous on `ℂ`!), so on `{R ≤ ‖z‖}`:
  -- `annularTwist R θ₀ z = ‖z‖ * exp((lamOf z * pwAngle θ₀ (arg z) + (1 - lamOf z) * arg z) * I)`!
  let lamOf : ℂ → ℝ := fun z => max 0 (min 1 ((2 * R - ‖z‖) / R))
  have hlam_cont : Continuous lamOf := by unfold lamOf; fun_prop
  have heq_on : EqOn (annularTwist R θ₀)
      (fun z => (‖z‖ : ℂ) * Complex.exp
        (((lamOf z * pwAngle θ₀ (Complex.arg z) + (1 - lamOf z) * Complex.arg z : ℝ) : ℂ) * Complex.I))
      {z : ℂ | R ≤ ‖z‖} := fun z hz => by
    unfold annularTwist
    by_cases h1 : ‖z‖ ≤ R
    · have hnorm : ‖z‖ = R := le_antisymm h1 hz
      have hlam1 : lamOf z = 1 := by
        simp only [lamOf, hnorm, show (2 * R - R) / R = 1 by field_simp [hR.ne']; ring, min_self,
          max_eq_right zero_le_one]
      simp [h1, hlam1]
    · rw [if_neg h1]
      by_cases h2 : ‖z‖ ≤ 2 * R
      · have hlam : lamOf z = (2 * R - ‖z‖) / R := by
          have hge0 : 0 ≤ (2 * R - ‖z‖) / R := div_nonneg (by linarith) hR.le
          have hle1 : (2 * R - ‖z‖) / R ≤ 1 := (div_le_one hR).2 (by linarith)
          simp only [lamOf, min_eq_right hle1, max_eq_right hge0]
        simp [h2, hlam]
      · have hlam0 : lamOf z = 0 := by
          have hle0 : (2 * R - ‖z‖) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
          simp only [lamOf, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        simp only [if_neg h2, hlam0, zero_mul, sub_zero, one_mul, zero_add]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
  -- Prove continuity of the RHS on `{R ≤ ‖z‖}` by splitting `z ∈ slitPlane` vs `z ∈ (-∞, -R]`!
  refine ContinuousOn.congr (fun z hz => ?_) heq_on
  by_cases hslit : z ∈ Complex.slitPlane
  · have harg_c : ContinuousAt Complex.arg z := Complex.continuousAt_arg hslit
    have hc : ContinuousAt (fun w : ℂ => (‖w‖ : ℂ) * Complex.exp
        (((lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w : ℝ) : ℂ) * Complex.I)) z := by
      refine (Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul ?_
      refine Complex.continuous_exp.continuousAt.comp ?_
      refine (Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const
      exact (hlam_cont.continuousAt.mul ((pwAngle_continuous hθ₀).continuousAt.comp harg_c)).add
        ((continuousAt_const.sub hlam_cont.continuousAt).mul harg_c)
    exact hc.continuousWithinAt
  · -- `z ∉ slitPlane` and `‖z‖ ≥ R > 0`, so `z.re < 0` and `z.im = 0` (`arg z = π`)!
    have hre_le : z.re ≤ 0 := not_lt.1 fun h => hslit (Or.inl h)
    have him0 : z.im = 0 := not_ne_iff.1 fun h => hslit (Or.inr h)
    have hre_lt : z.re < 0 := lt_of_le_of_ne hre_le fun h0 => by
      have : z = 0 := Complex.ext h0 him0
      have : R ≤ 0 := by simpa [this] using hz
      linarith
    -- On `z.re < 0`, `|Complex.arg w| → π` as `w → z`, and `pwAngle θ₀` is odd with `pwAngle θ₀ π = π`,
    -- so `exp(I * φ(w)) = cos(φ(w)) + I * sin(φ(w)) = cos(|φ(w)|) + I * sign(w.im) * sin(|φ(w)|) → -1`!
    -- Even cleaner: `|φ(w)| = lamOf w * pwAngle θ₀ |arg w| + (1 - lamOf w) * |arg w| → π`,
    -- so `exp(I * φ(w)) → exp(I * π) = -1` (since `‖exp(I * θ) - (-1)‖ ≤ |π - |θ||` for all `θ ∈ [-π, π]`!)!
    have harg_z : Complex.arg z = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre_lt, him0⟩
    have hval_z : (‖z‖ : ℂ) * Complex.exp
        (((lamOf z * pwAngle θ₀ (Complex.arg z) + (1 - lamOf z) * Complex.arg z : ℝ) : ℂ) * Complex.I) =
        -(‖z‖ : ℂ) := by
      rw [harg_z, hpi, show lamOf z * Real.pi + (1 - lamOf z) * Real.pi = Real.pi by ring,
        Complex.exp_pi_mul_I, mul_neg_one]
    have hlim_abs_arg : Tendsto (fun w : ℂ => |Complex.arg w|) (𝓝 z) (𝓝 Real.pi) := by
      -- For `w` near `z` (`w.re < 0`), `|arg w| = π - |arg (-w)| → π - 0 = π`!
      have hneg_slit : -z ∈ Complex.slitPlane := Or.inl (by simp [hre_lt])
      have harg_neg0 : Complex.arg (-z) = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hre_lt.le], by simp [him0]⟩
      have h1 : Tendsto (fun w : ℂ => Real.pi - |Complex.arg (-w)|) (𝓝 z) (𝓝 Real.pi) := by
        have h2 := ((Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt).abs
        simpa [harg_neg0] using tendsto_const_nhds.sub h2.tendsto
      refine h1.congr' ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre_lt] with w hw
      rcases lt_trichotomy w.im 0 with him_neg | him_zero | him_pos
      · have harg_w : Complex.arg w < 0 := Complex.arg_neg_iff.2 him_neg
        have hneg_im : 0 < (-w).im := by simp [him_neg]
        have harg_nw : 0 < Complex.arg (-w) := Complex.arg_pos_iff.2 (Or.inr hneg_im)
        have hrel := Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
        rw [abs_of_neg harg_w, abs_of_pos harg_nw]; linarith
      · have harg_w : Complex.arg w = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hw, him_zero⟩
        have harg_nw : Complex.arg (-w) = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hw.le], by simp [him_zero]⟩
        rw [harg_w, harg_nw, abs_of_pos Real.pi_pos, abs_zero, sub_zero]
      · have harg_w : 0 < Complex.arg w := Complex.arg_pos_iff.2 (Or.inr him_pos)
        have hneg_im : (-w).im < 0 := by simp [him_pos]
        have harg_nw : Complex.arg (-w) < 0 := Complex.arg_neg_iff.2 hneg_im
        have hrel := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
        rw [abs_of_pos harg_w, abs_of_neg harg_nw]; linarith
    have hlim_abs_φ : Tendsto (fun w : ℂ =>
        |lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w|) (𝓝 z) (𝓝 Real.pi) := by
      have h1 : Tendsto (fun w : ℂ => lamOf w * pwAngle θ₀ |Complex.arg w| + (1 - lamOf w) * |Complex.arg w|)
          (𝓝 z) (𝓝 Real.pi) := by
        have h2 := (hlam_cont.continuousAt.tendsto.mul (((pwAngle_continuous hθ₀).tendsto Real.pi).comp hlim_abs_arg)).add
          ((tendsto_const_nhds.sub hlam_cont.continuousAt.tendsto).mul hlim_abs_arg)
        simpa only [hpi, show lamOf z * Real.pi + (1 - lamOf z) * Real.pi = Real.pi by ring] using h2
      refine h1.congr fun w => ?_
      have hlam_in : lamOf w ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rcases le_total 0 (Complex.arg w) with hge | hle
      · have hpw_nn : 0 ≤ pwAngle θ₀ (Complex.arg w) := pwAngle_zero ▸ (pwAngle_strictMono hθ₀).monotone hge
        rw [abs_of_nonneg hge, abs_of_nonneg (by nlinarith [hlam_in.1, hlam_in.2, hge, hpw_nn])]
      · have hpw_np : pwAngle θ₀ (Complex.arg w) ≤ 0 := pwAngle_zero ▸ (pwAngle_strictMono hθ₀).monotone hle
        rw [abs_of_nonpos hle, pwAngle_neg, abs_of_nonpos (by nlinarith [hlam_in.1, hlam_in.2, hle, hpw_np])]
        ring
    have hlim_exp : Tendsto (fun w : ℂ => Complex.exp
        (((lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w : ℝ) : ℂ) * Complex.I))
        (𝓝 z) (𝓝 (-1 : ℂ)) := by
      -- Since `exp(θ I) = cos |θ| ± I * sin |θ|` and `cos |θ| → -1, sin |θ| → 0`, `‖exp(θ I) - (-1)‖ → 0`!
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcos : Tendsto (fun w : ℂ => Real.cos |lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w|)
          (𝓝 z) (𝓝 (-1)) := by simpa [Real.cos_pi] using (Real.continuous_cos.tendsto Real.pi).comp hlim_abs_φ
      have hsin : Tendsto (fun w : ℂ => Real.sin |lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w|)
          (𝓝 z) (𝓝 0) := by simpa [Real.sin_pi] using (Real.continuous_sin.tendsto Real.pi).comp hlim_abs_φ
      filter_upwards [(Metric.tendsto_nhds.1 hcos) (ε / 2) (half_pos hε),
        (Metric.tendsto_nhds.1 hsin) (ε / 2) (half_pos hε)] with w hwc hws
      let φ := lamOf w * pwAngle θ₀ (Complex.arg w) + (1 - lamOf w) * Complex.arg w
      have hdiff : Complex.exp ((φ : ℂ) * Complex.I) - (-1 : ℂ) =
          (((Real.cos |φ| + 1 : ℝ) : ℂ)) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Real.cos_abs]; apply Complex.ext <;> simp
      rw [dist_eq_norm, hdiff]
      have hsin_abs : |Real.sin φ| = |Real.sin |φ|| := by
        rcases le_total 0 φ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
      calc ‖((Real.cos |φ| + 1 : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((Real.cos |φ| + 1 : ℝ) : ℂ)‖ + ‖((Real.sin φ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.cos |φ| + 1| + |Real.sin |φ|| := by simp [hsin_abs]
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [Real.dist_eq, sub_neg_eq_add] using hwc)
            (by simpa [Real.dist_eq, sub_zero] using hws)
        _ = ε := by ring
    have hlim_prod := ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.mul hlim_exp)
    rw [mul_neg_one] at hlim_prod
    exact (hval_z.symm ▸ hlim_prod).mono_left nhdsWithin_le_nhds

/-- `annularTwist R θ₀` is a bijection on `{z : ℂ | R ≤ ‖z‖}` onto itself! -/
theorem annularTwist_bijOn {R θ₀ : ℝ} (hR : 0 < R) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) :
    BijOn (annularTwist R θ₀) {z : ℂ | R ≤ ‖z‖} {z : ℂ | R ≤ ‖z‖} := by
  have hpi := pwAngle_pi hθ₀
  have hmpi : pwAngle θ₀ (-Real.pi) = -Real.pi := by rw [pwAngle_neg, hpi]
  have hmono_lam : ∀ lam ∈ Icc (0 : ℝ) 1,
      StrictMono (fun θ => lam * pwAngle θ₀ θ + (1 - lam) * θ) := fun lam hlam a b hab => by
    rcases eq_or_lt_of_le hlam.1 with rfl | hpos
    · simpa using hab
    · have h1 := mul_lt_mul_of_pos_left (pwAngle_strictMono hθ₀ hab) hpos
      have h2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hlam.2)
      linarith
  have hmaps_ioc : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioc (-Real.pi) Real.pi,
      lam * pwAngle θ₀ θ + (1 - lam) * θ ∈ Ioc (-Real.pi) Real.pi := fun lam hlam θ hθ => by
    have hm := hmono_lam lam hlam
    have hlo : lam * pwAngle θ₀ (-Real.pi) + (1 - lam) * (-Real.pi) = -Real.pi := by rw [hmpi]; ring
    have hhi : lam * pwAngle θ₀ Real.pi + (1 - lam) * Real.pi = Real.pi := by rw [hpi]; ring
    exact ⟨hlo ▸ hm hθ.1, hhi ▸ hm.monotone hθ.2⟩
  refine ⟨fun z hz => by change R ≤ ‖annularTwist R θ₀ z‖; rwa [annularTwist_norm hR], ?_, ?_⟩
  · -- Injectivity on `{R ≤ ‖z‖}`: norm is preserved, so `lam` is identical, and `θ ↦ lam * pwAngle θ + (1 - lam) * θ` is strictly mono on `Ioc (-π) π`!
    intro z₁ hz₁ z₂ hz₂ heq
    have hnorm : ‖z₁‖ = ‖z₂‖ := by rw [← annularTwist_norm hR z₁, ← annularTwist_norm hR z₂, heq]
    have hpos : 0 < ‖z₁‖ := lt_of_lt_of_le hR hz₁
    by_cases hge : 2 * R ≤ ‖z₁‖
    · rw [annularTwist_eq_id_of_ge hge hR, annularTwist_eq_id_of_ge (hnorm ▸ hge) hR] at heq; exact heq
    · have hlt2 : ‖z₁‖ < 2 * R := not_le.1 hge
      let lam := min 1 ((2 * R - ‖z₁‖) / R)
      have hlam : lam ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (div_nonneg (by linarith) hR.le), min_le_left _ _⟩
      have hform : ∀ w : ℂ, ‖w‖ = ‖z₁‖ →
          annularTwist R θ₀ w = (‖z₁‖ : ℂ) * Complex.exp
            (((lam * pwAngle θ₀ (Complex.arg w) + (1 - lam) * Complex.arg w : ℝ) : ℂ) * Complex.I) := fun w hw => by
        unfold annularTwist
        by_cases h1 : ‖w‖ ≤ R
        · have hR_eq : ‖z₁‖ = R := le_antisymm (hw ▸ h1) hz₁
          have hlam1 : lam = 1 := by simp [lam, hR_eq, show (2 * R - R) / R = 1 by field_simp [hR.ne']; ring]
          simp [h1, hw, hlam1]
        · have h2 : ‖w‖ ≤ 2 * R := hw ▸ hlt2.le
          have hlam_eq : lam = (2 * R - ‖w‖) / R := by
            rw [hw]; exact min_eq_right ((div_le_one hR).2 (by linarith [hz₁]))
          simp [h1, h2, hw, hlam_eq]
      rw [hform z₁ rfl, hform z₂ hnorm.symm] at heq
      have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') heq
      have hangle : ((lam * pwAngle θ₀ (Complex.arg z₁) + (1 - lam) * Complex.arg z₁ : ℝ) : Real.Angle) =
          ((lam * pwAngle θ₀ (Complex.arg z₂) + (1 - lam) * Complex.arg z₂ : ℝ) : Real.Angle) := by
        rw [← Complex.arg_exp_mul_I, ← Complex.arg_exp_mul_I, hexp]
      have hφ_eq := Real.Angle.coe_inj_of_mem_Ioc
        (hmaps_ioc lam hlam _ (Complex.arg_mem_Ioc z₁))
        (hmaps_ioc lam hlam _ (Complex.arg_mem_Ioc z₂)) hangle
      have harg_eq := (hmono_lam lam hlam).injective hφ_eq
      rw [← Complex.norm_mul_exp_arg_mul_I z₁, ← Complex.norm_mul_exp_arg_mul_I z₂, hnorm, harg_eq]
  · -- Surjectivity onto `{R ≤ ‖w‖}` via IVT on `[-π, π]`!
    intro w hw
    by_cases hge : 2 * R ≤ ‖w‖
    · exact ⟨w, hw, annularTwist_eq_id_of_ge hge hR⟩
    · have hlt2 : ‖w‖ < 2 * R := not_le.1 hge
      let lam := min 1 ((2 * R - ‖w‖) / R)
      have hlam : lam ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (div_nonneg (by linarith) hR.le), min_le_left _ _⟩
      let f : ℝ → ℝ := fun θ => lam * pwAngle θ₀ θ + (1 - lam) * θ
      have hf_cont : Continuous f := (continuous_const.mul (pwAngle_continuous hθ₀)).add (continuous_const.mul continuous_id)
      have hf_lo : f (-Real.pi) = -Real.pi := by dsimp [f]; rw [hmpi]; ring
      have hf_hi : f Real.pi = Real.pi := by dsimp [f]; rw [hpi]; ring
      have harg_w := Complex.arg_mem_Ioc w
      obtain ⟨θ, hθ_Icc, hfθ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
        hf_cont.continuousOn (by rw [hf_lo, hf_hi]; exact ⟨harg_w.1.le, harg_w.2⟩)
      have hθ_gt : -Real.pi < θ := lt_of_le_of_ne hθ_Icc.1 fun h0 => by
        rw [← h0, hf_lo] at hfθ; exact harg_w.1.ne hfθ
      let z : ℂ := (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_norm : ‖z‖ = ‖w‖ := by
        simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (norm_nonneg w)]
      have hz_arg : Complex.arg z = θ := by
        have hpos : 0 < ‖w‖ := lt_of_lt_of_le hR hw
        rw [show z = (‖w‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl,
          Complex.arg_real_mul _ hpos, Complex.arg_exp_mul_I_eq_self ⟨hθ_gt, hθ_Icc.2⟩]
      refine ⟨z, by change R ≤ ‖z‖; rwa [hz_norm], ?_⟩
      unfold annularTwist
      by_cases h1 : ‖z‖ ≤ R
      · have hR_eq : ‖w‖ = R := le_antisymm (hz_norm ▸ h1) hw
        have hlam1 : lam = 1 := by simp [lam, hR_eq, show (2 * R - R) / R = 1 by field_simp [hR.ne']; ring]
        rw [if_pos h1, hz_norm, hz_arg]
        have hfθ' : pwAngle θ₀ θ = Complex.arg w := by simpa [f, hlam1] using hfθ
        rw [hfθ', Complex.norm_mul_exp_arg_mul_I]
      · have h2 : ‖z‖ ≤ 2 * R := hz_norm ▸ hlt2.le
        have hlam_eq : lam = (2 * R - ‖z‖) / R := by
          rw [hz_norm]; exact min_eq_right ((div_le_one hR).2 (by linarith [hw]))
        rw [if_neg h1, if_pos h2, hz_norm, hz_arg, ← hlam_eq]
        simpa [f, hfθ] using Complex.norm_mul_exp_arg_mul_I w

/-! ### 3. Gluing a disk homeomorphism with `annularTwist R θ₀` into `ℂ ≃ₜ ℂ` -/

/-- Glues ANY continuous bijection `Φ_in` of `closedBall 0 R` onto itself that matches
`annularTwist R θ₀` on `sphere 0 R` with `annularTwist R θ₀` on `{R ≤ ‖z‖}` into a
compactly supported `Homeomorph ℂ ℂ` equal to `id` for `‖z‖ ≥ 2 * R`! -/
def homeoOfDiskAndAnnularTwist {R θ₀ : ℝ} (hR : 0 < R) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (Φ_in : ℂ → ℂ) (hΦ_cont : ContinuousOn Φ_in (Metric.closedBall 0 R))
    (hΦ_bij : BijOn Φ_in (Metric.closedBall 0 R) (Metric.closedBall 0 R))
    (hΦ_bdry : ∀ z ∈ Metric.sphere (0 : ℂ) R, Φ_in z = annularTwist R θ₀ z) :
    {G : ℂ ≃ₜ ℂ //
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, G z = Φ_in z) ∧
      (∀ z : ℂ, R ≤ ‖z‖ → G z = annularTwist R θ₀ z) ∧
      (∀ z : ℂ, 2 * R ≤ ‖z‖ → G z = z)} := by
  let f : ℂ → ℂ := fun z => if ‖z‖ ≤ R then Φ_in z else annularTwist R θ₀ z
  have hf_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f z = Φ_in z := fun z hz =>
    if_pos (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hf_ext : ∀ z : ℂ, R ≤ ‖z‖ → f z = annularTwist R θ₀ z := fun z hz => by
    by_cases hle : ‖z‖ ≤ R
    · rw [if_pos hle]; exact hΦ_bdry z (by simpa [Metric.mem_sphere, dist_zero_right] using le_antisymm hle hz)
    · rw [if_neg hle]
  have hf_cont : Continuous f := by
    have huniv : (univ : Set ℂ) = Metric.closedBall (0 : ℂ) R ∪ {z : ℂ | R ≤ ‖z‖} := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right, le_total]
    rw [continuous_iff_continuousOn_univ, huniv]
    exact (hΦ_cont.congr hf_cb).union_of_isClosed ((annularTwist_continuousOn hR hθ₀).congr hf_ext)
      Metric.isClosed_closedBall (isClosed_le continuous_const continuous_norm)
  have hf_bij : Function.Bijective f := by
    have hbij_ext := annularTwist_bijOn hR hθ₀
    constructor
    · intro z₁ z₂ heq
      by_cases h1 : ‖z₁‖ ≤ R <;> by_cases h2 : ‖z₂‖ ≤ R
      · exact hΦ_bij.injOn (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)
          ((hf_cb z₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)).symm.trans
            (heq.trans (hf_cb z₂ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2))))
      · exfalso
        have hm1 : ‖f z₁‖ ≤ R := by
          rw [hf_cb z₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)]
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hΦ_bij.mapsTo (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
        have hm2 : R < ‖f z₂‖ := by
          rw [hf_ext z₂ (le_of_not_ge h2), annularTwist_norm hR]; exact not_le.1 h2
        linarith [heq ▸ hm1]
      · exfalso
        have hm2 : ‖f z₂‖ ≤ R := by
          rw [hf_cb z₂ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)]
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hΦ_bij.mapsTo (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)
        have hm1 : R < ‖f z₁‖ := by
          rw [hf_ext z₁ (le_of_not_ge h1), annularTwist_norm hR]; exact not_le.1 h1
        linarith [heq.symm ▸ hm2]
      · exact hbij_ext.injOn (le_of_not_ge h1) (le_of_not_ge h2)
          ((hf_ext z₁ (le_of_not_ge h1)).symm.trans (heq.trans (hf_ext z₂ (le_of_not_ge h2))))
    · intro w
      by_cases hw : ‖w‖ ≤ R
      · obtain ⟨z, hz, hfz⟩ := hΦ_bij.surjOn (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
        exact ⟨z, (hf_cb z hz).trans hfz⟩
      · obtain ⟨z, hz, hfz⟩ := hbij_ext.surjOn (le_of_not_ge hw)
        exact ⟨z, (hf_ext z hz).trans hfz⟩
  have hf_supp : ∀ z : ℂ, 2 * R ≤ ‖z‖ → f z = z := fun z hz =>
    (hf_ext z (by linarith)).trans (annularTwist_eq_id_of_ge hz hR)
  refine ⟨homeoOfCompactlySupportedBijection f (by positivity) hf_cont hf_bij hf_supp,
    hf_cb, hf_ext, hf_supp⟩

end IGBlueprint.Lib.N27_4
