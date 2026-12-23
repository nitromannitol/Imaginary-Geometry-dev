import IGBlueprint.Lib.N79_1RulPstCndFrm
import IGBlueprint.Lib.N44_2FinStg
import IGBlueprint.Lib.N29_8FinProj

/-!
# `CondStep`: one field, read in the disk

`γ` is the conformal map of the half-plane onto the part `V` of the window, `W` the window off the two lines and `B` its preimage. `pull_harm`: the mean
read by `γ` is harmonic on `B`. `cov_ext`: the exterior of the path is a clopen part of `B`, so it gives the same variance. `proj_one`: the factor of a
projection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric
open IGBlueprint.Lib.N25_1Fin (egau)
open IGBlueprint.Lib.N29_4Fin (Kf)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)
open InteractingSLE.Coupling (projFactor)

variable {γ : ℂ → ℂ} {U V W : Window}

/-- The preimage of a window. -/
def pre (γ : ℂ → ℂ) (W : Window) : Set ℂ := {w | w ∈ H ∧ γ w ∈ points W}

theorem pre_open (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (W : Window) : IsOpen (pre γ W) :=
  hγ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H W.isOpen

theorem pre_sub (γ : ℂ → ℂ) (W : Window) : pre γ W ⊆ H := fun _ hw => hw.1

theorem mul_int {B : Set ℂ} (hB : IsOpen B) {u : ℂ → ℝ} (hu : ContinuousOn u B) {φ : HTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ B) :
    Integrable fun z => u z * φ z := by
  have h : Continuous fun z => u z * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · exact ((hu z (hφ hz)).continuousAt (hB.mem_nhds (hφ hz))).mul φ.contDiff.continuous.continuousAt
    · have h2 : ∀ᶠ y in 𝓝 z, u y * φ y = 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
  exact h.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- **The mean, read by the conformal map.** -/
theorem pull_harm (hγ : IsConformalBijection γ (hWin : Set ℂ) (V : Set ℂ)) (hVU : V ≤ U) (hWU : W ≤ U) {b : ℂ → ℝ} (hb : Harmonic H b) {m : Fld U}
    (hm : HarmonicDist m (points W)) : HarmonicDist (pullAdd hWin γ b m) (pre γ W) ∧
      ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ pre γ W → pullAdd hWin γ b m φ = ∫ z, (hvalue m (γ z) + b z) * φ z := by
  obtain ⟨g, a1, a2⟩ := hm
  have hbc : ContinuousOn b H := fun z hz => (hb z hz).1.continuousAt.continuousWithinAt
  obtain ⟨r1, r2⟩ := up_rule hγ hVU hbc
  have hO := pre_open hγ W
  have b1 : Harmonic (pre γ W) (g ∘ γ) := fun z hz =>
    N4_1.harmonicAt_comp (a1 _ hz.2) (hγ.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz.1))
  have key : ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ pre γ W → pullAdd hWin γ b m φ = ∫ z, (g (γ z) + b z) * φ z := fun φ hφ => by
    have hs : tsupport (up hγ U φ : ℂ → ℝ) ⊆ points W := (up_supp hγ hVU φ).trans (by rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2)
    have c1 : ContinuousOn (fun z => g (γ z)) (pre γ W) := fun z hz => (b1 z hz).1.continuousAt.continuousWithinAt
    rw [r1, a2 _ hs, r2, ← integral_add (mul_int hO c1 hφ) (mul_int hO (hbc.mono (pre_sub γ W)) hφ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g (γ z) * φ z + b z * φ z = _
    ring
  refine ⟨⟨fun z => g (γ z) + b z, fun z hz => (b1 z hz).add (hb z hz.1), key⟩, fun φ hφ => (key φ hφ).trans ?_⟩
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (g (γ z) + b z) * φ z = (hvalue m (γ z) + b z) * φ z
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · rw [N26_2.hvalue_eq W.isOpen hWU a1 a2 (hφ hz).2]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

/-- A mean does not change if its values do not change near the support. -/
theorem mean_same (hWU : W ≤ U) {m m' : Fld U} (h : HarmonicDist m (points W)) (h' : HarmonicDist m' (points W)) {φ : Test U}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points W) (he : ∀ y ∈ tsupport (φ : ℂ → ℝ), hvalue m y = hvalue m' y) : m φ = m' φ := by
  obtain ⟨g, a1, a2⟩ := h
  obtain ⟨g', b1, b2⟩ := h'
  rw [a2 φ hφ, b2 φ hφ]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show g y * φ y = g' y * φ y
  by_cases hy : y ∈ tsupport (φ : ℂ → ℝ)
  · rw [← N26_2.hvalue_eq W.isOpen hWU a1 a2 (hφ hy), ← N26_2.hvalue_eq W.isOpen hWU b1 b2 (hφ hy), he y hy]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]

variable {X : HalfPath} {t : ℝ≥0}

/-- **The exterior is a clopen part of the preimage.** -/
theorem cov_ext (hX : X.valid) {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) (hsub : X.exterior t ⊆ B) (hoff : Disjoint B (X.track t)) {φ : HTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ X.exterior t) : greenCov B φ φ = greenCov (X.exterior t) φ φ := by
  have hE := N29_4Fin.ext_eq hX t
  have hO := N29_4Fin.isOpen_ext hX t
  have hcl : IsClosed (X.η '' Icc 0 t) := (isCompact_Icc.image hX.1).isClosed
  have hrest : IsOpen (B \ X.exterior t) := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hB z hz.1
    refine ⟨ε, hε, fun y hy => ⟨hb hy, fun hy' => hz.2 ?_⟩⟩
    rw [hE] at hy' ⊢
    exact N29_8Fin.ball_sub hcl (convex_ball z ε).isPreconnected (hb.trans hBH)
      (disjoint_left.2 fun v hv hv' => disjoint_left.1 hoff (hb hv') hv) hy hy' (Metric.mem_ball_self hε)
  have h0 : ∀ x ∈ B \ X.exterior t, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hsub).symm hO hrest disjoint_sdiff_right h0 h0

/-- **The factor of a projection.** -/
theorem proj_one {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) {m : HField} (hm : HarmonicDist m B) {O : Window} (hO : (O : Set ℂ) ⊆ H)
    (hOB : (O : Set ℂ) ⊆ B) (g : zsSub (O : Set ℂ)) (Ξ : HTest) :
    cis (m (lapTest O g)) * egau (greenCov B (lapTest O g + Ξ : HTest) (lapTest O g + Ξ : HTest) - greenCov B Ξ Ξ) = projFactor O g Ξ := by
  have h1 := N29_8Fin.cg_factor hB hBH hm hO hOB g Ξ
  have e : ∀ a s : ℝ, charGaussian a s = cis a * egau s := fun a s => by
    unfold charGaussian cis egau
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, e, map_add, cis_add'] at h1
  have hne : cis (m Ξ) * egau (greenCov B Ξ Ξ) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · unfold cis; exact Complex.exp_ne_zero _
    · unfold egau; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine mul_right_cancel₀ hne ?_
  rw [← h1]
  have h2 : egau (greenCov B (lapTest O g + Ξ : HTest) (lapTest O g + Ξ : HTest)) =
      egau (greenCov B (lapTest O g + Ξ : HTest) (lapTest O g + Ξ : HTest) - greenCov B Ξ Ξ) * egau (greenCov B Ξ Ξ) := by
    rw [← egau_add, sub_add_cancel]
  refine Eq.trans ?_ (congrArg (cis (m (lapTest O g)) * cis (m Ξ) * ·) h2.symm)
  ring

end IGBlueprint.Lib.N79_1RulPst
