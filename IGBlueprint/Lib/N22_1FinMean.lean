import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N22_1FinCut
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N30_2EnergyDistribution

/-!
# Node 22.1: the grounded mean as a field

`grd` is the distribution on `U` which off the trace is the grounded mean of node 22.1 and near the
trace is a given lift `M₀` of the plane mean, corrected by the Green potential of the source
(`grd_grounded`). If a test is a sum `χ + ξ + Lθ` with `θ` off the trace, `χ` in the window where
the plateau is one and `ξ` zero near the trace, then `grd` of the test is `M₀ χ + ∫ m ξ` up to the
Green norms of `ξ` and `χ + ξ` (`grd_close`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real ContDiff RealInnerProductSpace Distributions

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm IGBlueprint.Lib.N26_1Fin
  IGBlueprint.Lib.N30_2EnergyDistribution

/-- multiplication of tests by a smooth function -/
def mulCut (U : Window) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) : Test U →L[ℝ] Test U :=
  TestFunction.limitCLM ℝ
    (fun φ => ⟨fun z => φ z * ψ z, φ.contDiff.mul hψ, φ.hasCompactSupport.mul_right,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ hK).comp
      (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) hψ))
    fun K hK f => rfl

theorem mulCut_apply {U : Window} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (φ : Test U) (z : ℂ) :
    mulCut U hψ φ z = φ z * ψ z := rfl

theorem pl_smooth {K : Set ℂ} {U : Window} {ψ : ℂ → ℝ} {c : ℝ} (h : plateau K U ψ c) :
    ContDiff ℝ ∞ ψ := h.1

/-- the difference of the two means under the plateau -/
def dm (e : PlaneRay) (p : Seed) (s : ℝ) (m ψ : ℂ → ℝ) : ℂ → ℝ := ψ * (e.mean p s - m)

/-- `G` is the grounded mean with the plateau `ψ` and the lift `M₀` near the trace. -/
def IsGrd {U : Window} (e : PlaneRay) (p : Seed) (s : ℝ) (m : ℂ → ℝ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (M₀ : PlaneField) (G : Fld U) : Prop :=
  ∀ φ : Test U, G φ = (∫ z, m z * φ z) + (restrictField U M₀ (mulCut U hψ φ) -
    ∫ z, m z * mulCut U hψ φ z) + greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) φ

theorem cs_green {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) (φ ψ : Test U) :
    |greenCov (points A) φ ψ| ≤ √(greenCov (points A) φ φ) * √(greenCov (points A) ψ ψ) := by
  rw [greenCov_eq hU hAU, greenCov_eq hU hAU, greenCov_eq hU hAU, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

section Ray

variable {e : PlaneRay} {p : Seed} {U : Window} {m : ℂ → ℝ} {s : ℝ}
  (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m)
  (hb : Harmonic (e.outside s) (e.mean p s)) (hU : ZBAdmissible U)
  (hUne : (points U).Nonempty) {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1)
include hK hm hb hU hUne hψ

/-- **The grounded field exists.** -/
theorem exists_grd (M₀ : PlaneField) : ∃ G : Fld U, IsGrd e p s m (pl_smooth hψ) M₀ G := by
  obtain ⟨S, hS⟩ := exists_source hK hm hb hψ
  have hml : LocallyIntegrableOn m (points U) :=
    (show ContinuousOn m (points U) from fun z hz =>
      ((hm z hz).1.continuousAt).continuousWithinAt).locallyIntegrableOn U.isOpen.measurableSet
  let T₁ : Fld U := (restrictField U M₀ - regular U m).comp (mulCut U (pl_smooth hψ))
  let T₂ : Fld U := ambientCovDist hUne hU (sv_le hK) S
  refine ⟨regular U m + T₁ + T₂, fun φ => ?_⟩
  show regular U m φ + (restrictField U M₀ (mulCut U (pl_smooth hψ) φ) - regular U m (mulCut U (pl_smooth hψ) φ)) +
    ambientCovDist hUne hU (sv_le hK) S φ = _
  rw [N25_2.regular_apply hml, N25_2.regular_apply hml]
  congr 1
  refine (ambientCovDist_apply hUne hU (sv_le hK) S φ).trans ?_
  show greenCov (points U \ e.trace s) S φ = _
  rw [show (S : ℂ → ℝ) = e.sourceTerm p s m ψ from funext hS]

omit hK hU hUne in
/-- cutoffs of the difference are smooth -/
theorem cut_dm {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρK : tsupport ρ ⊆ e.outside s) :
    ContDiff ℝ ∞ fun z => ρ z * dm e p s m ψ z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport ρ
  · exact hρ.contDiffAt.mul (contDiffAt_prod hm hb hψ (hρK hz))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    rw [hw]; exact zero_mul _

omit hUne in
/-- Green's identity for the source. -/
theorem src_lap {S : Test U} (hS : ∀ z, S z = e.sourceTerm p s m ψ z) (θ : zsSub (U : Set ℂ))
    (hθ : tsupport θ.1 ⊆ e.outside s) :
    greenCov (points U \ e.trace s) S (cmTestOn θ) = -∫ z, dm e p s m ψ z * cmTestOn θ z := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  have hθA : θ.1 ∈ zeroSpace (sv U _ hK : Set ℂ) := ⟨θ.2.1, θ.2.2.1, fun z hz => ⟨θ.2.2.2 hz, hθ hz⟩⟩
  obtain ⟨ρ, hρ, hρc, hρA, W, hW, hKW, hρ1⟩ := exists_mult (K := tsupport θ.1) θ.2.2.1.isCompact
    (sv U _ hK).isOpen hθA.2.2
  let D : ℂ → ℝ := fun z => ρ z * dm e p s m ψ z
  have hD : D ∈ zeroSpace (sv U _ hK : Set ℂ) :=
    ⟨cut_dm hm hb hψ hρ.smooth (hρA.trans fun z hz => hz.2), hρc.mul_right,
      tsupport_mul_subset_left.trans hρA⟩
  let D' : zsSub (U : Set ℂ) := ⟨D, zs_mono (sv_le hK) hD⟩
  have h1 := greenCov_lap hU (sv_le hK) hθA (cmTestOn D')
  have h2 := greenCov_lap hU (sv_le hK) hD (cmTestOn θ)
  have h3 := greenCov_lap hU (sv_le hK) hθA S
  have h4 := greenCov_comm hU (sv_le hK) (cmTestOn θ) (cmTestOn D')
  have h5 := greenCov_comm hU (sv_le hK) (cmTestOn θ) S
  rw [← coe_cmTestOn θ] at h1 h3
  rw [show negLap D = cmTestOn D' from (coe_cmTestOn D').symm] at h2
  have e1 : ∫ z, θ.1 z * S z = -∫ z, θ.1 z * cmTestOn D' z := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show θ.1 z * S z = -(θ.1 z * cmTestOn D' z)
    by_cases hz : z ∈ tsupport θ.1
    · rw [hS, coe_cmTestOn]
      unfold PlaneRay.sourceTerm
      rw [indicator_of_mem (hθ hz)]
      have : D =ᶠ[𝓝 z] ψ * (e.mean p s - m) := by
        filter_upwards [hW.mem_nhds (hKW hz)] with w hw
        show ρ w * _ = _
        rw [hρ1 w hw, one_mul]; rfl
      rw [show negLap D'.1 z = negLap (ψ * (e.mean p s - m)) z from negLap_congr this]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; ring
  have e2 : ∫ z, D z * cmTestOn θ z = ∫ z, dm e p s m ψ z * cmTestOn θ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ρ z * _ * cmTestOn θ z = dm e p s m ψ z * cmTestOn θ z
    by_cases hz : z ∈ tsupport θ.1
    · rw [hρ1 z (hKW hz), one_mul]
    · have : cmTestOn θ z = 0 := by
        rw [coe_cmTestOn]
        exact image_eq_zero_of_notMem_tsupport fun h => hz (by
          rw [← coe_cmTestOn θ] at h
          exact tsupport_cmTest_subset θ.2 h)
      rw [this, mul_zero, mul_zero]
  refine h5.symm.trans (h3.trans ?_)
  rw [e1, ← h1]
  refine congrArg Neg.neg ?_
  exact h4.trans (h2.trans e2)

omit hψ hm hU hUne hK hb in
theorem repr_restrict {M₀ : PlaneField} (hM : Represents M₀ (e.outside s) (e.mean p s)) (φ : Test U)
    (hφ : tsupport φ ⊆ e.outside s) : restrictField U M₀ φ = ∫ z, e.mean p s z * φ z := by
  rw [N2_3R.restrictField_apply le_top]
  have e2 : ∀ z, asTest ⊤ φ z = φ z := fun z => N4_7.asTest_apply le_top φ z
  rw [hM _ (by rw [show (asTest ⊤ φ : ℂ → ℝ) = φ from funext e2]; exact hφ)]
  simp only [e2]

/-- **The grounded mean on a sum.** -/
theorem grd_dict {M₀ : PlaneField} (hM : Represents M₀ (e.outside s) (e.mean p s)) {G : Fld U}
    (hG : IsGrd e p s m (pl_smooth hψ) M₀ G) (χ ξ : Test U) (θ : zsSub (U : Set ℂ))
    (hθ : tsupport θ.1 ⊆ e.outside s) (hχ : ∀ z, χ z ≠ 0 → ψ z = 1)
    (hξ : tsupport ξ ⊆ e.outside s) :
    G (χ + ξ + cmTestOn θ) = restrictField U M₀ χ + (∫ z, m z * ξ z) +
      (∫ z, dm e p s m ψ z * ξ z) +
        greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) (χ + ξ : Test U) := by
  obtain ⟨S, hS⟩ := exists_source hK hm hb hψ
  have hSf : (S : ℂ → ℝ) = e.sourceTerm p s m ψ := funext hS
  have hcm : ∀ φ : Test U, ∀ z ∈ tsupport φ, ContinuousAt m z := fun φ z hz =>
    (hm z (φ.tsupport_subset hz)).1.continuousAt
  have him : ∀ φ : Test U, Integrable fun z => m z * φ z := fun φ => integrable_mul_test φ (hcm φ)
  have hθs : tsupport (cmTestOn θ) ⊆ e.outside s := (tsupport_cmTest_subset θ.2).trans hθ
  have hmul : ∀ φ : Test U, tsupport φ ⊆ e.outside s → tsupport (mulCut U (pl_smooth hψ) φ) ⊆ e.outside s :=
    fun φ h => tsupport_mul_subset_left.trans h
  have hcb : ∀ φ : Test U, tsupport φ ⊆ e.outside s → Integrable fun z => e.mean p s z * φ z :=
    fun φ h => integrable_mul_test φ fun z hz => (hb z (h hz)).1.continuousAt
  have hdm : ∀ φ : Test U, tsupport φ ⊆ e.outside s → restrictField U M₀ (mulCut U (pl_smooth hψ) φ) -
      ∫ z, m z * mulCut U (pl_smooth hψ) φ z = ∫ z, dm e p s m ψ z * φ z := fun φ h => by
    rw [repr_restrict hM _ (hmul φ h), ← integral_sub (hcb _ (hmul φ h)) (him _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show e.mean p s z * (φ z * ψ z) - m z * (φ z * ψ z) = ψ z * (e.mean p s z - m z) * φ z
    ring
  have hχψ : mulCut U (pl_smooth hψ) χ = χ := test_ext fun z => by
    rw [mulCut_apply]
    by_cases hz : χ z = 0
    · rw [hz, zero_mul]
    · rw [hχ z hz, mul_one]
  have hm0 : ∫ z, m z * cmTestOn θ z = 0 :=
    LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm (zsTest θ.2) θ.2.2.2
  have hadd : ∀ φ φ' : Test U, ∫ z, m z * (φ + φ') z = (∫ z, m z * φ z) + ∫ z, m z * φ' z :=
    fun φ φ' => by
      rw [← integral_add (him _) (him _)]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)
  have h1 := hdm ξ hξ
  have h2 := hdm (cmTestOn θ) hθs
  have h3 := src_lap hK hm hb hU hψ hS θ hθ
  rw [hG, map_add, map_add, map_add, map_add, hadd, hadd, hadd, hadd, hm0, hχψ, ← hSf]
  have h4 : greenCov (points U \ e.trace s) S (χ + ξ + cmTestOn θ : Test U) =
      greenCov (points U \ e.trace s) S (χ + ξ : Test U) +
        greenCov (points U \ e.trace s) S (cmTestOn θ) := by
    have a1 := greenCov_add_left hU (sv_le hK) (χ + ξ) (cmTestOn θ) S
    have a2 := greenCov_comm hU (sv_le hK) (χ + ξ + cmTestOn θ) S
    have a3 := greenCov_comm hU (sv_le hK) (χ + ξ) S
    have a4 := greenCov_comm hU (sv_le hK) (cmTestOn θ) S
    rw [a2, a3, a4] at a1
    exact a1
  rw [h4, h3]
  linarith

/-- **The error is controlled by the Green norms.** -/
theorem grd_close {M₀ : PlaneField} (hM : Represents M₀ (e.outside s) (e.mean p s)) {G : Fld U}
    (hG : IsGrd e p s m (pl_smooth hψ) M₀ G) (hKc : IsCompact (e.trace s)) {W : Set ℂ} (hW : IsOpen W)
    (hKW : e.trace s ⊆ W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ ξ : Test U) (θ : zsSub (U : Set ℂ)),
      tsupport θ.1 ⊆ e.outside s → (∀ z, χ z ≠ 0 → ψ z = 1) → (∀ z ∈ W, ξ z = 0) →
      |G (χ + ξ + cmTestOn θ) - (restrictField U M₀ χ + ∫ z, m z * ξ z)| ≤
        C * (√(greenCov (points U) ξ ξ) +
          √(greenCov (points U \ e.trace s) (χ + ξ : Test U) (χ + ξ : Test U))) := by
  obtain ⟨S, hS⟩ := exists_source hK hm hb hψ
  have hSf : (S : ℂ → ℝ) = e.sourceTerm p s m ψ := funext hS
  obtain ⟨ρ, hρ, hρc, hρW, W', hW', hKW', hρ1⟩ := exists_mult hKc hW hKW
  let D : ℂ → ℝ := fun z => (1 - ρ z) * dm e p s m ψ z
  have hsupp : tsupport (fun z => 1 - ρ z) ⊆ e.outside s := by
    refine (closure_minimal (fun z hz => ?_) hW'.isClosed_compl).trans (compl_subset_compl.2 hKW')
    intro hz'
    exact hz (by show 1 - ρ z = 0; rw [hρ1 z hz', sub_self])
  have hD : D ∈ zeroSpace (U : Set ℂ) := by
    refine ⟨cut_dm hm hb hψ hρ.one_sub.smooth hsupp, ?_, ?_⟩
    · refine HasCompactSupport.intro hψ.2.1 fun z hz => ?_
      show _ * (ψ z * _) = 0
      rw [image_eq_zero_of_notMem_tsupport hz]; ring
    · refine (closure_mono fun z hz => ?_).trans hψ.2.2.1
      intro h0
      exact hz (by show _ * (ψ z * _) = 0; rw [h0]; ring)
  let D' : zsSub (U : Set ℂ) := ⟨D, hD⟩
  refine ⟨√(greenCov (points U) (cmTestOn D') (cmTestOn D')) +
    √(greenCov (points U \ e.trace s) S S), by positivity, fun χ ξ θ hθ hχ hξ => ?_⟩
  have hξ' : tsupport ξ ⊆ e.outside s := by
    refine (closure_minimal (fun z hz => ?_) hW.isClosed_compl).trans (compl_subset_compl.2 hKW)
    exact fun h => hz (hξ z h)
  rw [grd_dict hK hm hb hU hUne hψ hM hG χ ξ θ hθ hχ hξ']
  have e1 : ∫ z, dm e p s m ψ z * ξ z = greenCov (points U) (cmTestOn D') ξ := by
    have h := greenCov_lap hU le_rfl hD ξ
    rw [show negLap D = cmTestOn D' from (coe_cmTestOn D').symm] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show dm e p s m ψ z * ξ z = (1 - ρ z) * dm e p s m ψ z * ξ z
    by_cases hz : z ∈ W
    · rw [hξ z hz, mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hρW h), sub_zero, one_mul]
  have h1 := cs_green hU le_rfl (cmTestOn D') ξ
  have h2 := cs_green hU (sv_le hK) S (χ + ξ)
  change |greenCov (points U \ e.trace s) S (χ + ξ : Test U)| ≤
    √(greenCov (points U \ e.trace s) S S) *
      √(greenCov (points U \ e.trace s) (χ + ξ : Test U) (χ + ξ : Test U)) at h2
  rw [← e1] at h1
  rw [← hSf]
  set a := √(greenCov (points U) (cmTestOn D') (cmTestOn D'))
  set b := √(greenCov (points U \ e.trace s) S S)
  set c := √(greenCov (points U) ξ ξ)
  set d := √(greenCov (points U \ e.trace s) (χ + ξ : Test U) (χ + ξ : Test U))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb' : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have h3 : ∀ x y u v : ℝ, x + y + u + v - (x + y) = u + v := fun x y u v => by ring
  rw [h3]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_nonneg ha hd, mul_nonneg hb' hc]

omit hUne in
/-- **The grounded mean off the trace, with any plateau.** -/
theorem grd_grounded (hbk : e.hasBanks p s) {M₀ : PlaneField}
    (hM : Represents M₀ (e.outside s) (e.mean p s)) {G : Fld U}
    (hG : IsGrd e p s m (pl_smooth hψ) M₀ G) : e.grounded p m s G := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  refine ⟨hbk, fun ψ' hψ' φ hφ => ?_⟩
  change plateau (e.trace s) U ψ' 1 at hψ'
  change tsupport φ ⊆ points U \ e.trace s at hφ
  change _ = against (m + dm e p s m ψ') φ + greenCov (points U \ e.trace s) _ φ
  have hφo : tsupport φ ⊆ e.outside s := fun z hz => (hφ hz).2
  obtain ⟨S, hS⟩ := exists_source hK hm hb hψ
  obtain ⟨S', hS'⟩ := exists_source hK hm hb hψ'
  have hSf : (S : ℂ → ℝ) = e.sourceTerm p s m ψ := funext hS
  have hSf' : (S' : ℂ → ℝ) = e.sourceTerm p s m ψ' := funext hS'
  -- the difference of the two cutoffs
  let E : ℂ → ℝ := fun z => dm e p s m ψ z + (-1) * dm e p s m ψ' z
  have hE0 : ∀ z ∈ e.trace s, E =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    obtain ⟨V, hV, hKV, h1⟩ := hψ.2.2.2
    obtain ⟨V', hV', hKV', h1'⟩ := hψ'.2.2.2
    filter_upwards [hV.mem_nhds (hKV hz), hV'.mem_nhds (hKV' hz)] with w hw hw'
    show ψ w * _ + (-1) * (ψ' w * _) = 0
    rw [h1 hw, h1' hw']; ring
  have hE : E ∈ zeroSpace (sv U _ hK : Set ℂ) := by
    refine ⟨?_, ?_, fun z hz => ⟨?_, fun hzK => notMem_tsupport_iff_eventuallyEq.2 (hE0 z hzK) hz⟩⟩
    · refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ e.trace s
      · exact contDiffAt_const.congr_of_eventuallyEq (hE0 z hz)
      · exact (contDiffAt_prod hm hb hψ hz).add (contDiffAt_const.mul (contDiffAt_prod hm hb hψ' hz))
    · refine HasCompactSupport.intro (hψ.2.1.isCompact.union hψ'.2.1.isCompact) fun z hz => ?_
      show ψ z * _ + (-1) * (ψ' z * _) = 0
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (Or.inl h),
        image_eq_zero_of_notMem_tsupport fun h => hz (Or.inr h)]
      ring
    · by_contra h
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hψ.2.2.1 h'),
        notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hψ'.2.2.1 h')] with w hw hw'
      show ψ w * _ + (-1) * (ψ' w * _) = 0
      rw [hw, hw']
      show (0 : ℝ) * _ + (-1) * (0 * _) = 0
      ring
  let E' : zsSub (U : Set ℂ) := ⟨E, zs_mono (sv_le hK) hE⟩
  have hSS : S' = S + cmTestOn E' := test_ext fun z => by
    show S' z = S z + cmTestOn E' z
    rw [hS, hS', coe_cmTestOn]
    unfold PlaneRay.sourceTerm
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have h1 := negLap_add_smul (f := dm e p s m ψ) (g := dm e p s m ψ')
        ((contDiffAt_prod hm hb hψ hz).of_le (by simp))
        ((contDiffAt_prod hm hb hψ' hz).of_le (by simp)) (-1)
      rw [show negLap E'.1 z = _ from h1]
      show -negLap (dm e p s m ψ') z = -negLap (dm e p s m ψ) z + _
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_add]
      rw [show negLap E'.1 z = negLap (fun _ => (0 : ℝ)) z from
        negLap_congr (hE0 z (not_not.1 hz))]
      exact (negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) z (mem_univ z))).symm
  have h1 : greenCov (points U \ e.trace s) S' φ = greenCov (points U \ e.trace s) S φ +
      ∫ z, E z * φ z := by
    rw [hSS]
    refine (greenCov_add_left hU (sv_le hK) S (cmTestOn E') φ).trans ?_
    congr 1
    rw [coe_cmTestOn]
    exact greenCov_lap hU (sv_le hK) hE φ
  have hcb : ∀ φ : Test U, tsupport φ ⊆ e.outside s → Integrable fun z => e.mean p s z * φ z :=
    fun φ h => integrable_mul_test φ fun z hz => (hb z (h hz)).1.continuousAt
  have him : ∀ φ : Test U, Integrable fun z => m z * φ z := fun φ => integrable_mul_test φ
    fun z hz => (hm z (φ.tsupport_subset hz)).1.continuousAt
  have hdi : ∀ {ψ : ℂ → ℝ}, plateau (e.trace s) U ψ 1 → Integrable fun z => dm e p s m ψ z * φ z :=
    fun h => integrable_mul_test φ fun z hz =>
      (contDiffAt_prod hm hb h (hφo hz)).continuousAt
  have hmul : tsupport (mulCut U (pl_smooth hψ) φ) ⊆ e.outside s :=
    tsupport_mul_subset_left.trans hφo
  have h2 : restrictField U M₀ (mulCut U (pl_smooth hψ) φ) -
      ∫ z, m z * mulCut U (pl_smooth hψ) φ z = ∫ z, dm e p s m ψ z * φ z := by
    rw [repr_restrict hM _ hmul, ← integral_sub (hcb _ hmul) (him _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show e.mean p s z * (φ z * ψ z) - m z * (φ z * ψ z) = ψ z * (e.mean p s z - m z) * φ z
    ring
  have h3 : ∫ z, E z * φ z = (∫ z, dm e p s m ψ z * φ z) - ∫ z, dm e p s m ψ' z * φ z := by
    rw [← integral_sub (hdi hψ) (hdi hψ')]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (_ + (-1) * _) * φ z = _
    ring
  have h4 : against (m + dm e p s m ψ') φ = (∫ z, m z * φ z) + ∫ z, dm e p s m ψ' z * φ z := by
    unfold against
    rw [← integral_add (him φ) (hdi hψ')]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m z + _) * φ z = _
    ring
  rw [hG, h2, h4, ← hSf, ← hSf', h1, h3]
  ring

end Ray

end IGBlueprint.Lib.N22_1Fin
