import IGBlueprint.Lib.RadialHolo
import IGBlueprint.DiskMean
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib

/-! The branch `logRatio D F (-T)` of `log (F z / z)` for `F = radialInv W T`
is a genuine holomorphic logarithm, normalized by `-T` at the center. -/

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {q g : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, Complex.exp (g z) = q z) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℂ g z := by
  have hq0 : q z ≠ 0 := by
    rw [← he z hz]
    exact Complex.exp_ne_zero _
  have hqa : DifferentiableAt ℂ q z := hq.differentiableAt (hU.mem_nhds hz)
  have hgc : ContinuousAt g z := hg.continuousAt (hU.mem_nhds hz)
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun w => Complex.log (q w / q z) := ⟨_, rfl⟩
  have hslit : q z / q z ∈ Complex.slitPlane := by
    rw [div_self hq0]
    exact Complex.one_mem_slitPlane
  have hhd : DifferentiableAt ℂ h z := by
    rw [hh]
    exact (hqa.div_const (q z)).clog hslit
  have hhc : ContinuousAt h z := hhd.continuousAt
  have hz0 : h z = 0 := by
    rw [hh]
    simp [div_self hq0]
  have key : ∀ᶠ w in 𝓝 z, g w = g z + h w := by
    filter_upwards [Metric.tendsto_nhds.1 hgc π Real.pi_pos,
      Metric.tendsto_nhds.1 hhc π Real.pi_pos, hU.mem_nhds hz] with w h1 h2 hw
    rw [dist_eq_norm] at h1
    rw [dist_eq_norm, hz0, sub_zero] at h2
    have hqw : q w ≠ 0 := by
      rw [← he w hw]
      exact Complex.exp_ne_zero _
    have hexp : Complex.exp (g w - g z) = Complex.exp (h w) := by
      rw [Complex.exp_sub, he w hw, he z hz, hh]
      dsimp only
      rw [Complex.exp_log (div_ne_zero hqw hq0)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have hn0 : n = 0 := by
      have him : (g w - g z - h w).im = n * (2 * π) := by
        rw [show g w - g z - h w = n * (2 * π * Complex.I) by rw [hn]; ring]
        simp
      have hb : |(g w - g z - h w).im| < 2 * π := by
        calc |(g w - g z - h w).im| ≤ ‖g w - g z - h w‖ := Complex.abs_im_le_norm _
          _ ≤ ‖g w - g z‖ + ‖h w‖ := norm_sub_le _ _
          _ < π + π := add_lt_add h1 h2
          _ = 2 * π := by ring
      rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hb
      have h3 : |(n : ℝ)| < 1 := by
        by_contra hc
        push_neg at hc
        nlinarith [Real.pi_pos]
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      have h6 : -1 < n := by exact_mod_cast h4
      have h7 : n < 1 := by exact_mod_cast h5
      omega
    rw [hn0] at hn
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    linear_combination hn
  exact ((differentiableAt_const (g z)).add hhd).congr_of_eventuallyEq key

theorem isSimplyConnected_D : IsSimplyConnected D := by
  haveI := contractibleSpace_ball (x := (0 : ℂ)) one_pos
  show SimplyConnectedSpace (Metric.ball (0 : ℂ) 1)
  infer_instance

/-- Step 1 of `backwardArc_flow`: `logRatio D F (-T)` is a holomorphic branch
of `log (F z / z)` with value `-T` at the center. -/
theorem logRatio_radialInv {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    DifferentiableOn ℂ (logRatio D (radialInv W T) (-(T : ℝ))) D ∧
    logRatio D (radialInv W T) (-(T : ℝ)) 0 = ((-(T : ℝ) : ℝ) : ℂ) ∧
    ∀ z ∈ D, Complex.exp (logRatio D (radialInv W T) (-(T : ℝ)) z) =
      (if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) := by
  obtain ⟨hqd, hq0⟩ := radialInv_quot hW
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := by
    show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    exact Metric.mem_ball_self one_pos
  obtain ⟨f, hfc, hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D hDo
    hqd.continuousOn (by
      rintro ⟨z, hz, h0⟩
      exact hq0 z hz h0)
  have hfe' : ∀ z ∈ D, Complex.exp (f z) =
      (if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) := fun z hz => hfe hz
  have hfd : DifferentiableOn ℂ f D := fun z hz =>
    (differentiableAt_of_exp_eq hDo hqd hfc hfe' hz).differentiableWithinAt
  have hf0 : Complex.exp (f 0) = Complex.exp ((-(T : ℝ) : ℝ) : ℂ) := by
    rw [hfe' 0 h0D, if_pos rfl, (radialInv_hasDerivAt_zero hW).deriv, Complex.ofReal_neg]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hf0
  have spec := Classical.epsilon_spec
    (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g D ∧ g 0 = ((-(T : ℝ) : ℝ) : ℂ) ∧
      ∀ x ∈ D, Complex.exp (g x) =
        (fun z => if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) x)
    ⟨fun z => f z - n * (2 * π * Complex.I), hfd.sub_const _, by
      show f 0 - n * (2 * π * Complex.I) = _
      rw [hn]
      ring, fun x hx => by
      show Complex.exp (f x - n * (2 * π * Complex.I)) = _
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      exact hfe' x hx⟩
  unfold logRatio logAt
  exact spec

/-! ### Step 2: `logRatio` is minus the time integral of `radQ` along the trajectory

Along a backward trajectory `y` (with `y T = z`), `y' = y · radQ (y c)`, so
`y 0 = z · exp (-∫₀ᵀ radQ (y c))`. The integral is continuous in `z`, so it
is (up to sign) the continuous logarithm normalized by `-T` at the center. Its
imaginary part is the angle change along the trajectory. -/

/-- Two continuous logarithms of the same function on `D` that agree at `0` agree. -/
theorem eq_of_exp_eq_on_D {g₁ g₂ : ℂ → ℂ} (h₁ : ContinuousOn g₁ D) (h₂ : ContinuousOn g₂ D)
    (he : ∀ z ∈ D, Complex.exp (g₁ z) = Complex.exp (g₂ z)) (h0 : g₁ 0 = g₂ 0) :
    ∀ z ∈ D, g₁ z = g₂ z := by
  have h0D : (0 : ℂ) ∈ D := by
    show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    exact Metric.mem_ball_self one_pos
  haveI : PreconnectedSpace D :=
    Subtype.preconnectedSpace (s := D) (convex_ball (0 : ℂ) 1).isPreconnected
  have hc1 : Continuous (D.restrict g₁) := continuousOn_iff_continuous_restrict.1 h₁
  have hc2 : Continuous (D.restrict g₂) := continuousOn_iff_continuous_restrict.1 h₂
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq hc1 hc2
    (funext fun a => Subtype.ext (he a a.2)) ⟨0, h0D⟩ h0
  intro z hz
  exact congrFun key ⟨z, hz⟩

variable {W : Angle} {T : ℝ≥0}

theorem cis_continuousOn (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ContinuousOn (fun u : ℝ => cis (-W u.toNNReal)) (Icc 0 (T : ℝ)) := by
  unfold cis
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn hW.neg).mul continuousOn_const)

theorem radQ_traj_continuousOn (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {y : ℝ → ℂ} (hy : SolOn W 0 T y) :
    ContinuousOn (fun u => radQ (y u * cis (-W u.toNNReal))) (Icc 0 (T : ℝ)) := by
  have hyc : ContinuousOn y (Icc 0 (T : ℝ)) := fun r hr => (hy r hr).2.continuousWithinAt
  have hc := cis_continuousOn hW
  have hne : ∀ u ∈ Icc (0 : ℝ) T, (1 : ℂ) - y u * cis (-W u.toNNReal) ≠ 0 := by
    intro u hu h
    have hD : y u ∈ Metric.ball (0 : ℂ) 1 := (hy u hu).1
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    rw [mem_ball_zero_iff] at hD
    linarith
  unfold radQ
  exact (continuousOn_const.add (hyc.mul hc)).div (continuousOn_const.sub (hyc.mul hc)) hne

/-- Integrated radial equation: `y 0 = y T · exp (-∫₀ᵀ radQ (y c))`. -/
theorem solOn_integral (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {y : ℝ → ℂ} (hy : SolOn W 0 T y) :
    y 0 = y T * Complex.exp (-∫ u in (0 : ℝ)..T, radQ (y u * cis (-W u.toNNReal))) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hg := radQ_traj_continuousOn hW hy
  obtain ⟨A, hAe⟩ : ∃ A : ℝ → ℂ, A = (fun u => radQ (y u * cis (-W u.toNNReal))) ∘
      fun u => (projIcc 0 (T : ℝ) hT u : ℝ) := ⟨_, rfl⟩
  have hA : Continuous A := by
    rw [hAe]
    exact hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun u => (projIcc 0 (T : ℝ) hT u).2)
  have hAu : ∀ u ∈ Icc (0 : ℝ) T, A u = radQ (y u * cis (-W u.toNNReal)) := by
    intro u hu
    rw [hAe, Function.comp_apply, projIcc_of_mem hT hu]
  obtain ⟨G, hGe⟩ : ∃ G : ℝ → ℂ, G = fun u => ∫ v in (0 : ℝ)..u, A v := ⟨_, rfl⟩
  have hGd : ∀ u, HasDerivAt G (A u) u := by
    intro u
    rw [hGe]
    exact (hA.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun u => (hGd u).continuousAt
  have hyc : ContinuousOn y (Icc 0 (T : ℝ)) := fun r hr => (hy r hr).2.continuousWithinAt
  have hEc : ContinuousOn (fun u => y u * Complex.exp (-G u)) (Icc 0 (T : ℝ)) :=
    hyc.mul (Complex.continuous_exp.comp hGc.neg).continuousOn
  have hE : ∀ u ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun u => y u * Complex.exp (-G u)) 0 (Ici u) u := by
    intro u hu
    have hu' := Ico_subset_Icc_self hu
    have h1 := (hy u hu').2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
    have h2 := ((hGd u).neg.cexp).hasDerivWithinAt (s := Ici u)
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    rw [hAu u hu']
    unfold radField
    ring
  have hconst := constant_of_has_deriv_right_zero hEc hE T ⟨hT, le_rfl⟩
  have hG0 : G 0 = 0 := by
    rw [hGe]
    simp
  have hGT : G T = ∫ u in (0 : ℝ)..T, radQ (y u * cis (-W u.toNNReal)) := by
    rw [hGe]
    show ∫ v in (0 : ℝ)..(T : ℝ), A v = _
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    exact hAu u hu
  simp only [hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, hGT]

open Classical in
/-- A backward trajectory ending at `z` (chosen when one exists). -/
def traj (W : Angle) (T : ℝ≥0) (z : ℂ) : ℝ → ℂ :=
  if h : ∃ y : ℝ → ℂ, y T = z ∧ SolOn W 0 T y then Classical.choose h else fun _ => 0

theorem traj_spec (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) : traj W T z T = z ∧ SolOn W 0 T (traj W T z) := by
  have h := backward_exists hW hz
  unfold traj
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The time integral of `radQ` along the trajectory ending at `z`. -/
def trajInt (W : Angle) (T : ℝ≥0) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, radQ (traj W T z u * cis (-W u.toNNReal))

theorem radQ_lipschitz (c : ℂ) (hc : ‖c‖ = 1) {ρ : ℝ} (hρ : ρ < 1) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) ρ) (hb : b ∈ closedBall (0 : ℂ) ρ) :
    ‖radQ (a * c) - radQ (b * c)‖ ≤ 2 / ((1 - ρ) * (1 - ρ)) * ‖a - b‖ := by
  rw [mem_closedBall_zero_iff] at ha hb
  have hpos : 0 < 1 - ρ := by linarith
  have hp : 1 - ρ ≤ ‖1 - a * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (a * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hq : 1 - ρ ≤ ‖1 - b * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (b * c)
    rw [norm_one, norm_mul, hc, mul_one] at this
    linarith
  have hp0 : (1 : ℂ) - a * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    linarith
  have hq0 : (1 : ℂ) - b * c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have key : radQ (a * c) - radQ (b * c) = 2 * c * (a - b) / ((1 - a * c) * (1 - b * c)) := by
    unfold radQ
    rw [div_sub_div _ _ hp0 hq0]
    congr 1
    ring
  rw [key]
  simp only [norm_div, norm_mul, hc, mul_one, Complex.norm_two]
  calc 2 * ‖a - b‖ / (‖1 - a * c‖ * ‖1 - b * c‖) ≤ 2 * ‖a - b‖ / ((1 - ρ) * (1 - ρ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hp hq hpos.le (norm_nonneg _))
    _ = 2 / ((1 - ρ) * (1 - ρ)) * ‖a - b‖ := by ring

/-- Trajectories depend Lipschitz-continuously on their endpoint. -/
theorem traj_dist (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {ρ : ℝ} (hρ : ρ < 1) {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ ≤ ρ) (h₂ : ‖z₂‖ ≤ ρ) :
    ∀ u ∈ Icc (0 : ℝ) T, ‖traj W T z₁ u - traj W T z₂ u‖ ≤
      ‖z₁ - z₂‖ * Real.exp ((Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))) : ℝ) * (T : ℝ)) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hD : ∀ {z : ℂ}, ‖z‖ ≤ ρ → z ∈ D := fun hz => by
    show _ ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨hT₁, hs₁⟩ := traj_spec hW (hD h₁)
  obtain ⟨hT₂, hs₂⟩ := traj_spec hW (hD h₂)
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hb : ∀ {z : ℂ}, traj W T z T = z → SolOn W 0 T (traj W T z) → ‖z‖ ≤ ρ →
      ∀ r ∈ Icc (0 : ℝ) T, traj W T z ((T : ℝ) - r) ∈ closedBall (0 : ℂ) ρ := by
    intro z hzT hs hz r hr
    have : ‖traj W T z ((T : ℝ) - r)‖ ≤ ‖traj W T z T‖ :=
      hs.norm_mono (hmaps hr) hTm (hmaps hr).2
    rw [hzT] at this
    exact mem_closedBall_zero_iff.2 (this.trans hz)
  have hico : ∀ r ∈ Ico (0 : ℝ) T, Icc 0 (T : ℝ) ∈ 𝓝[Ici r] r :=
    fun r hr => Icc_mem_nhdsGE_of_mem hr
  have key := dist_le_of_trajectories_ODE_of_mem (v := revField W T)
    (s := fun _ => closedBall (0 : ℂ) ρ) (fun r _ => revField_lipschitz W T r hρ)
    (fun r hr => (solOn_rev hs₁ r hr).continuousWithinAt)
    (fun r hr => (solOn_rev hs₁ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    (fun r hr => hb hT₁ hs₁ h₁ r (Ico_subset_Icc_self hr))
    (fun r hr => (solOn_rev hs₂ r hr).continuousWithinAt)
    (fun r hr => (solOn_rev hs₂ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    (fun r hr => hb hT₂ hs₂ h₂ r (Ico_subset_Icc_self hr))
    (δ := ‖z₁ - z₂‖) (by
      show dist (traj W T z₁ ((T : ℝ) - 0)) (traj W T z₂ ((T : ℝ) - 0)) ≤ _
      rw [sub_zero, hT₁, hT₂, dist_eq_norm])
  intro u hu
  have h := key ((T : ℝ) - u) (hmaps hu)
  simp only [sub_sub_cancel, sub_zero] at h
  rw [dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) (NNReal.coe_nonneg _)

theorem trajInt_continuousOn (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ContinuousOn (trajInt W T) D := by
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hn₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 (show z₀ ∈ Metric.ball (0 : ℂ) 1 from hz₀)
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = (‖z₀‖ + 1) / 2 := ⟨_, rfl⟩
  have hρ1 : ρ < 1 := by rw [hρe]; linarith
  have hρ0 : ‖z₀‖ < ρ := by rw [hρe]; linarith
  have hpos : 0 < 1 - ρ := by linarith
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = 2 / ((1 - ρ) * (1 - ρ)) *
      Real.exp ((Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))) : ℝ) * (T : ℝ)) * T := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMe]
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two (mul_self_nonneg _))
      (Real.exp_pos _).le) hT
  have hD : ∀ {z : ℂ}, ‖z‖ ≤ ρ → z ∈ D := fun hz => by
    show _ ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.2 (by linarith)
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ ρ → ∀ u ∈ Icc (0 : ℝ) T, traj W T z u ∈ closedBall (0 : ℂ) ρ := by
    intro z hz u hu
    obtain ⟨hzT, hs⟩ := traj_spec hW (hD hz)
    have : ‖traj W T z u‖ ≤ ‖traj W T z T‖ := hs.norm_mono hu ⟨hT, le_rfl⟩ hu.2
    rw [hzT] at this
    exact mem_closedBall_zero_iff.2 (this.trans hz)
  have bound : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖trajInt W T z - trajInt W T z₀‖ ≤ M * ‖z - z₀‖ := by
    intro z hz
    obtain ⟨_, hs⟩ := traj_spec hW (hD hz)
    obtain ⟨_, hs₀⟩ := traj_spec hW (hD hρ0.le)
    have hpt : ∀ u ∈ uIoc (0 : ℝ) T, ‖radQ (traj W T z u * cis (-W u.toNNReal)) -
        radQ (traj W T z₀ u * cis (-W u.toNNReal))‖ ≤ 2 / ((1 - ρ) * (1 - ρ)) *
          (‖z - z₀‖ * Real.exp ((Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))) : ℝ) * (T : ℝ))) := by
      intro u hu
      rw [uIoc_of_le hT] at hu
      have hu' : u ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hu
      exact (radQ_lipschitz _ (norm_cis _) hρ1 (hmem hz u hu') (hmem hρ0.le u hu')).trans
        (mul_le_mul_of_nonneg_left (traj_dist hW hρ1 hz hρ0.le u hu')
          (div_nonneg zero_le_two (mul_self_nonneg _)))
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [intervalIntegral.integral_sub ((radQ_traj_continuousOn hW hs).intervalIntegrable_of_Icc hT)
      ((radQ_traj_continuousOn hW hs₀).intervalIntegrable_of_Icc hT), sub_zero,
      abs_of_nonneg hT] at hint
    unfold trajInt
    rw [hMe]
    calc _ ≤ _ := hint
      _ = _ := by ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (ρ - ‖z₀‖) (ε / (M + 1)), lt_min (by linarith) (div_pos hε (by linarith)),
    fun {z} hz => ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hz1 : ‖z - z₀‖ < ρ - ‖z₀‖ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : ‖z - z₀‖ < ε / (M + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  have hzn : ‖z‖ ≤ ρ := by
    have := norm_sub_norm_le z z₀
    linarith
  calc ‖trajInt W T z - trajInt W T z₀‖ ≤ M * ‖z - z₀‖ := bound z hzn
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hz2.le hM
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

theorem trajInt_zero (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    trajInt W T 0 = ((T : ℝ) : ℂ) := by
  have h0D : (0 : ℂ) ∈ D := by
    show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1
    exact Metric.mem_ball_self one_pos
  obtain ⟨hT0, hs⟩ := traj_spec hW h0D
  have heq : EqOn (traj W T 0) (fun _ => (0 : ℂ)) (Icc 0 (T : ℝ)) :=
    diskSol_inj (diskSol_of_solOn hs) (diskSol_of_solOn (solOn_zero 0 T)) hT0
  have hc : ∫ u in (0 : ℝ)..T, radQ (traj W T 0 u * cis (-W u.toNNReal)) =
      ∫ _ in (0 : ℝ)..T, (1 : ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    show radQ (traj W T 0 u * cis (-W u.toNNReal)) = 1
    rw [heq hu]
    unfold radQ
    simp
  unfold trajInt
  rw [hc]
  simp

theorem exp_neg_trajInt (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) :
    Complex.exp (-trajInt W T z) =
      (if z = 0 then deriv (radialInv W T) 0 else radialInv W T z / z) := by
  by_cases h : z = 0
  · rw [if_pos h, h, trajInt_zero hW, (radialInv_hasDerivAt_zero hW).deriv]
  · rw [if_neg h]
    obtain ⟨hT1, hs⟩ := traj_spec hW hz
    have h1 := solOn_integral hW hs
    unfold trajInt
    rw [radialInv_eq_of_solOn hW hz hs hT1, h1, hT1, mul_div_right_comm, div_self h, one_mul]

/-- Step 2: on the disk, `logRatio D F (-T) = -trajInt`. -/
theorem logRatio_eq_neg_trajInt (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    ∀ z ∈ D, logRatio D (radialInv W T) (-(T : ℝ)) z = -trajInt W T z := by
  obtain ⟨hld, hl0, hle⟩ := logRatio_radialInv hW
  apply eq_of_exp_eq_on_D (g₂ := fun z => -trajInt W T z) hld.continuousOn
    (trajInt_continuousOn hW).neg
  · intro z hz
    show Complex.exp (logRatio D (radialInv W T) (-(T : ℝ)) z) = Complex.exp (-trajInt W T z)
    rw [hle z hz, exp_neg_trajInt hW hz]
  · show logRatio D (radialInv W T) (-(T : ℝ)) 0 = -trajInt W T 0
    rw [hl0, trajInt_zero hW, Complex.ofReal_neg]

/-- Step 2, for any backward solution ending at `z`. -/
theorem logRatio_eq_neg_integral (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {z : ℂ} (hz : z ∈ D) {y : ℝ → ℂ} (hy : SolOn W 0 T y) (hyT : y T = z) :
    logRatio D (radialInv W T) (-(T : ℝ)) z =
      -∫ u in (0 : ℝ)..T, radQ (y u * cis (-W u.toNNReal)) := by
  rw [logRatio_eq_neg_trajInt hW z hz]
  obtain ⟨hT1, hs⟩ := traj_spec hW hz
  have heq := diskSol_inj (diskSol_of_solOn hs) (diskSol_of_solOn hy) (hT1.trans hyT.symm)
  unfold trajInt
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le T.coe_nonneg] at hu
  show radQ (traj W T z u * cis (-W u.toNNReal)) = radQ (y u * cis (-W u.toNNReal))
  rw [heq hu]

end IGBlueprint.Lib
