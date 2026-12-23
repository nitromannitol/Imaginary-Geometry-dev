import IGBlueprint.Lib.N72_2FinFoP
import IGBlueprint.Lib.N31_1FinN2Ch
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N76_11
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N34_5FinFra
import IGBlueprint.Lib.N1_2Chart

/-!
# Node 72.2, FollowStep: the chart of the pole on the sphere

`chS_chart`: the chart is a chord chart of the disc from `1` to the pole. `chS_inverse`: its inverse on the closed disc.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.GFF (testIncl coe_testIncl)
open IGBlueprint.Lib.N31_1Fin (img img_bij psh pull_mean)

/-! ### The closed half-plane on the sphere -/

theorem pt_mem_cl {w : ℂ} (hw : 0 ≤ w.im) : pt w ∈ closure half := by
  have h1 : w ∈ closure {v : ℂ | 0 < v.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hw
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, h1, rfl⟩

theorem pole_mem_cl : pole ∈ closure half := by
  refine N15_3Acc.pole_mem_closure fun R => ⟨(|R| + 1 : ℝ) * Complex.I, ?_, ?_⟩
  · show 0 < (((|R| + 1 : ℝ) : ℂ) * Complex.I).im
    simp; positivity
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (lt_of_le_of_lt (le_abs_self R) (lt_add_one _)).trans_le (le_abs_self _)

theorem cl_disc {x : Sph} (hx : x ∈ closure disc) : ∃ v : ℂ, ‖v‖ ≤ 1 ∧ x = pt v := by
  rw [N76.closure_disc] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨v, by simpa using hv, rfl⟩

theorem mem_cl_disc {v : ℂ} (hv : ‖v‖ ≤ 1) : pt v ∈ closure disc := by
  rw [N76.closure_disc]; exact ⟨v, by simpa using hv, rfl⟩

/-! ### The push of tests -/

theorem confPush_val {U V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f U V) (ψ : Test U) {z : ℂ} (hz : z ∈ points U) :
    confPushTest hf ψ (f z) * ‖deriv f z‖ ^ 2 = ψ z := by
  have hinv : ∀ x ∈ points U, Function.invFunOn f (points U) (f x) = x := fun x hx => hf.2.injOn.leftInvOn_invFunOn hx
  change (V : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points U)) y‖ ^ 2 * ψ (Function.invFunOn f (points U) y)) (f z) * _ = _
  rw [indicator_of_mem (hf.2.mapsTo hz), hinv z hz]
  have hd : DifferentiableAt ℂ f z := (hf.1 z hz).differentiableAt (U.isOpen.mem_nhds hz)
  have hI : DifferentiableAt ℂ (Function.invFunOn f (points U)) (f z) := by
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv U.isOpen hf.1 hf.2.injOn hinv
    rw [hf.2.image_eq] at h
    exact (h _ (hf.2.mapsTo hz)).differentiableAt (V.isOpen.mem_nhds (hf.2.mapsTo hz))
  have h1 : deriv (Function.invFunOn f (points U)) (f z) * deriv f z = 1 := by
    have h2 : HasDerivAt (fun x => Function.invFunOn f (points U) (f x)) (deriv (Function.invFunOn f (points U)) (f z) * deriv f z) z :=
      hI.hasDerivAt.comp z hd.hasDerivAt
    have h3 : (fun x => Function.invFunOn f (points U) (f x)) =ᶠ[𝓝 z] fun x => x :=
      Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hz) hinv
    exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id z)
  have h : ‖deriv (Function.invFunOn f (points U)) (f z)‖ * ‖deriv f z‖ = 1 := by rw [← norm_mul, h1, norm_one]
  calc _ = (‖deriv (Function.invFunOn f (points U)) (f z)‖ * ‖deriv f z‖) ^ 2 * ψ z := by ring
    _ = ψ z := by rw [h]; ring

variable {o : Wop}

/-! ### The inverse of the chart -/

theorem deriv_f_ne (hz : 0 < o.z.im) {w : ℂ} (hw : 0 < w.im) : deriv o.f w ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen (fbij hz).1 (fbij hz).2.injOn hw

theorem diff_inv {v : ℂ} (hv : v ≠ o.poleImage) : DifferentiableAt ℂ o.inv v := by
  unfold Opening.inv
  exact ((differentiableAt_id.mul_const _).sub_const _).div (differentiableAt_id.sub_const _) (sub_ne_zero.2 hv)

theorem ne_pole (hz : 0 < o.z.im) {v : ℂ} (hv : v ∈ D) : v ≠ o.poleImage := fun h => by
  have h1 : ‖v‖ < 1 := by simpa [D] using hv
  rw [h, norm_pole hz] at h1
  exact lt_irrefl _ h1

theorem inv_injOn (hz : 0 < o.z.im) : InjOn o.inv {v | v ≠ o.poleImage} := fun u hu v hv h => by
  rw [← f_inv hz hu, ← f_inv hz hv, h]

theorem deriv_inv (hz : 0 < o.z.im) {v : ℂ} (hv : v ∈ D) : deriv o.inv v = (deriv o.f (o.inv v))⁻¹ := by
  have hH := (f_inv_D hz hv).2
  have h1 := (diff_inv (ne_pole hz hv)).hasDerivAt
  have hd : DifferentiableAt ℂ o.f (o.inv v) := ((fbij hz).1 _ hH).differentiableAt (hWin.isOpen.mem_nhds hH)
  have h2 : HasDerivAt (fun x => o.f (o.inv x)) (deriv o.f (o.inv v) * deriv o.inv v) v := hd.hasDerivAt.comp v h1
  have h3 : (fun x => o.f (o.inv x)) =ᶠ[𝓝 v] fun x => x := by
    filter_upwards [isOpen_ball.mem_nhds hv] with x hx using (f_inv_D hz hx).1
  have h4 : deriv o.f (o.inv v) * deriv o.inv v = 1 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id v)
  exact eq_inv_of_mul_eq_one_right h4

theorem inv_pt (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ o.poleImage) : 0 ≤ (o.inv v).im := by
  by_contra hc
  rw [not_le] at hc
  have h1 := f_inv hz hne
  have h2 : (0 : ℝ) < ‖o.inv v - star o.z‖ ^ 2 ∨ o.inv v = star o.z := by
    by_cases h : o.inv v = star o.z
    · exact Or.inr h
    · exact Or.inl (by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity)
  rcases h2 with h2 | h2
  · have h3 : ‖o.inv v - star o.z‖ < ‖o.inv v - o.z‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      apply Real.sqrt_lt_sqrt (by positivity)
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith
    have h4 : ‖v‖ = ‖o.inv v - o.z‖ / ‖o.inv v - star o.z‖ := by
      conv_lhs => rw [← h1]
      unfold Opening.f
      rw [norm_div, norm_mul, norm_pole hz, one_mul]
    have h5 : 0 < ‖o.inv v - star o.z‖ := by
      by_contra h6
      have : ‖o.inv v - star o.z‖ = 0 := le_antisymm (not_lt.1 h6) (norm_nonneg _)
      rw [this] at h2; norm_num at h2
    have : 1 < ‖v‖ := by rw [h4, one_lt_div h5]; exact h3
    linarith
  · have h3 : v = 0 := by
      rw [← h1, h2]; unfold Opening.f; rw [sub_self, div_zero]
    have h4 := (f_inv_D hz (show v ∈ D by rw [h3]; simp [D])).2
    exact absurd hc (not_lt.2 (le_of_lt h4))

/-! ### The chart on the sphere -/

theorem chS_inj (hz : 0 < o.z.im) : InjOn (chS o) (closure half) := by
  have h1 : ∀ x ∈ closure half, x = pole ∨ ∃ w : ℂ, 0 ≤ w.im ∧ x = pt w := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe w => exact Or.inr ⟨w, N27_4Fin.closure_half_im' hx, rfl⟩
  intro x hx y hy h
  rcases h1 x hx with rfl | ⟨u, hu, rfl⟩ <;> rcases h1 y hy with rfl | ⟨w, hw, rfl⟩
  · rfl
  · rw [chS_pole, chS_pt] at h
    exact absurd (OnePoint.coe_injective h).symm (f_ne_pole hz hw)
  · rw [chS_pole, chS_pt] at h
    exact absurd (OnePoint.coe_injective h) (f_ne_pole hz hu)
  · rw [chS_pt, chS_pt] at h
    rw [← inv_f hz hu, ← inv_f hz hw, OnePoint.coe_injective h]

theorem chS_inverse (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ o.poleImage) :
    InverseOn (chS o) (closure half) (pt v) = pt (o.inv v) := by
  have h1 := N6_4Fin.inverseOn_eq (chS_inj hz) (pt_mem_cl (inv_pt hz hv hne))
  rwa [chS_pt, f_inv hz hne] at h1

theorem loc_inverse (hz : 0 < o.z.im) {v : ℂ} (hv : v ∈ D) : localCoord (InverseOn (chS o) (closure half)) v = o.inv v := by
  have h1 : ‖v‖ < 1 := by simpa [D] using hv
  show value (InverseOn (chS o) (closure half) (pt v)) = _
  rw [chS_inverse hz h1.le (ne_pole hz hv)]; rfl

theorem f_zero (hz : 0 < o.z.im) (hw : o.a.w = 0) : o.f 0 = 1 := by
  have h0 := z_ne hz
  have h1 : star o.z ≠ 0 := by simpa using h0
  unfold Opening.f Opening.poleImage
  rw [hw]
  have : cis 0 = 1 := by simp [cis]
  rw [this]
  field_simp
  ring

theorem chS_chart (hz : 0 < o.z.im) (hw : o.a.w = 0) {e : ℝ} (he : cis e = o.poleImage) : ChordChart (chS o) disc (pt 1) (cpt e) := by
  refine ⟨⟨⟨N1_2.isRegion_half, N34_5Fin.isRegion_disc', ⟨?_, (chS_inj hz).mono subset_closure, ?_⟩, (chS_cont hz).mono subset_closure, ?_⟩,
    chS_cont hz⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨o.f w, f_mem_D hz hw, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨pt (o.inv v), ⟨_, (f_inv_D hz hv).2, rfl⟩, by rw [chS_pt, (f_inv_D hz hv).1]⟩
  · rintro w ⟨u, hu, hu'⟩ -
    have : u = w := OnePoint.coe_injective hu'
    rw [← this]
    exact ((fbij hz).1 u hu).differentiableAt (hWin.isOpen.mem_nhds hu)
  · rw [chS_pt, f_zero hz hw]
  · rw [chS_pole, ← he]; rfl

end IGBlueprint.Lib.N72_2Fin.Fo
