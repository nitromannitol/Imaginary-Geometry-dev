import MoT.S15O3C
import MoT.S15O3A
import MoT.S15O3B

/-!
# 15.O3, part D: the class is kept by conformal charts

`push_gag`: the push-forward of a test under a conformal map has a Gagliardo norm at most `C` times that of the test, `C` depending only on
the compact set which holds the support. `chg_neg` is clause 4 of 15.O3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S15O3

open InteractingSLE.Sobolev (gagSq l2Sq gagJ gagG gagKer)

variable {U V : Window} {f : ℂ → ℂ}

/-- **The push of a test is bounded in the norm of Gagliardo.** -/
theorem push_gag (hf : Conf f V U) {K : Set ℂ} (hK : K ⊆ points V) (hKc : IsCompact K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ≥0, ∀ (φ : Test V) (ψ : ℂ → ℝ), Continuous ψ → tsupport φ ⊆ K → (∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z) →
      (∀ y, ψ y ≠ 0 → y ∈ f '' K) → gag ε ψ ≤ C * gag ε φ := by
  obtain ⟨K', hK'c, hKK', hK'⟩ := exists_compact_between hKc V.isOpen hK
  set O := interior K'
  have hO : MeasurableSet O := isOpen_interior.measurableSet
  have hOK : O ⊆ K' := interior_subset
  have hOV : O ⊆ points V := hOK.trans hK'
  obtain ⟨M, hM, hMc, hM1⟩ := exists_mult hf hK hKc
  obtain ⟨m, hm⟩ := hM.continuous.bounded_above_of_compact_support hMc
  obtain ⟨L, hL⟩ := InteractingSLE.Sobolev.exists_lipschitz_of_contDiff hM hMc
  obtain ⟨c, hc, hcl⟩ := inv_lip hf hK' hK'c
  obtain ⟨D, hD⟩ := hK'c.exists_bound_of_continuousOn ((((hf.diff.deriv V.isOpen).continuousOn).mono hK').norm.pow 2)
  have hD' : ∀ z ∈ O, ‖deriv f z‖ ^ 2 ≤ D := fun z hz => (le_abs_self _).trans (hD z (hOK hz))
  have hfo : IsOpen (f '' O) := SmallGammaGeodesics.CC.isOpen_image_conf isOpen_interior (hf.diff.mono hOV) (hf.inj.mono hOV)
  obtain ⟨δ, hδ, hthick⟩ := (hKc.image_of_continuousOn (hf.diff.continuousOn.mono hK)).exists_thickening_subset_open hfo (image_mono hKK')
  have hm' : ∀ x, |M x| ≤ m := fun x => hm x
  set A₁ : ℝ≥0∞ := ENNReal.ofReal (m ^ 2)
  set A₂ : ℝ≥0∞ := ENNReal.ofReal (2 * m ^ 2) + ENNReal.ofReal (2 * max 1 (4 * m ^ 2)) * gagJ ε L
  set d : ℝ≥0∞ := ENNReal.ofReal D
  set e : ℝ≥0∞ := ENNReal.ofReal (c ^ (2 + 2 * ε))
  set J : ℝ≥0∞ := 4 * gagJ ε δ⁻¹
  have hJ : ∀ r, gagJ ε r ≠ ⊤ := fun r => (InteractingSLE.Sobolev.gagJ_lt_top hε hε1 r).ne
  have hfin : (1 + J) * (d * A₁) + d * d * e * A₂ ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (hJ _)⟩)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJ _)⟩)⟩
  refine ⟨((1 + J) * (d * A₁) + d * d * e * A₂).toNNReal, fun φ ψ hψ hφ hp hs => ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  set v : ℂ → ℝ := fun z => M z * φ z
  have hv : ∀ z ∈ points V, ψ (f z) = v z := fun z hz => by
    simp only [v]
    by_cases h : z ∈ K
    · rw [← hp z hz]; linear_combination (-ψ (f z)) * hM1 z h
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hφ h')
      have h1 := hp z hz
      rw [h0] at h1 ⊢
      rw [mul_zero]
      exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz)))
  have hv1 : l2Sq v ≤ A₁ * l2Sq φ := InteractingSLE.Sobolev.l2Sq_mul_le hm'
  have hv2 : gagSq ε v ≤ A₂ * gag ε φ := by
    refine (InteractingSLE.Sobolev.gagSq_mul_le φ.continuous hm' hL ε).trans ?_
    unfold gag
    calc _ ≤ ENNReal.ofReal (2 * m ^ 2) * gagSq ε φ + ENNReal.ofReal (2 * max 1 (4 * m ^ 2)) * gagJ ε L * l2Sq φ
          + (ENNReal.ofReal (2 * m ^ 2) * l2Sq φ + ENNReal.ofReal (2 * max 1 (4 * m ^ 2)) * gagJ ε L * gagSq ε φ) := le_self_add
      _ = _ := by simp only [A₂]; ring
  have h2 : l2Sq ψ ≤ d * l2Sq v := by
    have e1 : l2Sq ψ = ∫⁻ y in f '' O, ENNReal.ofReal (ψ y ^ 2) := by
      refine (setLIntegral_eq_of_support_subset fun y hy => ?_).symm
      refine image_mono hKK' (hs y fun h => hy ?_)
      simp [h]
    rw [e1]
    refine (lint_image hf hO hOV hD' _).trans ?_
    gcongr
    calc ∫⁻ z in O, ENNReal.ofReal (ψ (f z) ^ 2) = ∫⁻ z in O, ENNReal.ofReal (v z ^ 2) :=
          setLIntegral_congr_fun hO fun z hz => by simp only [hv z (hOV hz)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h3 : ∫⁻ x in f '' O, ∫⁻ y in f '' O, ENNReal.ofReal ((ψ x - ψ y) ^ 2 * gagKer ε (x - y)) ≤ d * d * e * gagSq ε v := by
    refine (lint_image hf hO hOV hD' _).trans ?_
    calc d * ∫⁻ a in O, ∫⁻ y in f '' O, ENNReal.ofReal ((ψ (f a) - ψ y) ^ 2 * gagKer ε (f a - y))
        ≤ d * ∫⁻ a in O, d * (e * ∫⁻ b, ENNReal.ofReal ((v a - v b) ^ 2 * gagKer ε (a - b))) := by
          gcongr d * ?_
          refine setLIntegral_mono' hO fun a ha => (lint_image hf hO hOV hD' _).trans ?_
          gcongr d * ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine le_trans (setLIntegral_mono' hO fun b hb => ?_) (setLIntegral_le_lintegral _ _)
          rw [hv a (hOV ha), hv b (hOV hb), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases eq_or_ne a b with rfl | hab
          · simp
          have hn : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
          have hl := hcl a (hOK ha) b (hOK hb)
          have hk : gagKer ε (f a - f b) ≤ c ^ (2 + 2 * ε) * gagKer ε (a - b) := by
            unfold gagKer
            have h1 : ‖f a - f b‖ ^ (-(2 + 2 * ε)) ≤ (c⁻¹ * ‖a - b‖) ^ (-(2 + 2 * ε)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hc).2 hl) (by linarith)
            rwa [Real.mul_rpow (by positivity) hn.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg] at h1
          calc (v a - v b) ^ 2 * gagKer ε (f a - f b) ≤ (v a - v b) ^ 2 * (c ^ (2 + 2 * ε) * gagKer ε (a - b)) := by gcongr
            _ = _ := by ring
      _ ≤ d * ∫⁻ a, d * (e * ∫⁻ b, ENNReal.ofReal ((v a - v b) ^ 2 * gagKer ε (a - b))) := by gcongr; exact Measure.restrict_le_self
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          unfold gagSq; ring
  have h4 := split_pairs (ε := ε) hψ hδ hfo.measurableSet hs hthick
  calc gag ε ψ ≤ l2Sq ψ + (J * l2Sq ψ + d * d * e * gagSq ε v) := by unfold gag; gcongr; exact h4.trans (by gcongr)
    _ = (1 + J) * l2Sq ψ + d * d * e * gagSq ε v := by ring
    _ ≤ (1 + J) * (d * (A₁ * gag ε φ)) + d * d * e * (A₂ * gag ε φ) := by
        gcongr
        exact h2.trans (by gcongr; exact hv1.trans (by gcongr; exact le_self_add))
    _ = _ := by ring

/-- **15.O3, clause 4.** -/
theorem chg_neg (γ : ℝ) (hf : Conf f V U) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {h : Fld U} (hh : NegSobolev s h) :
    NegSobolev s (chg γ V f h) := by
  intro K hK hKc
  obtain ⟨P, hPt, hP, -, hj⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := corr γ f) hf.diff hf.inj hf.maps (hf.corr_cont γ)
  have hPs : ∀ (φ : Test V), tsupport φ ⊆ K → ∀ y, P φ y ≠ 0 → y ∈ f '' K := by
    intro φ hφ y hy
    obtain ⟨z, hz, rfl⟩ := hPt φ (subset_tsupport _ hy)
    refine ⟨z, hφ (subset_tsupport _ ?_), rfl⟩
    rw [Function.mem_support, ← hj φ z hz]
    exact mul_ne_zero hy (pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz)))
  have hfK : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.diff.continuousOn.mono hK)
  obtain ⟨C₁, hC₁, h1⟩ := hh (f '' K) (image_subset_iff.2 fun z hz => hf.maps (hK hz)) hfK
  obtain ⟨C₂, hC₂, h2⟩ := neg_l2 (l2_cont (hf.corr_cont γ)) hs.le K hK hKc
  obtain ⟨A, hA⟩ := push_gag hf hK hKc hs hs1
  obtain ⟨B, hB⟩ := gag_le_sob hs hs1
  obtain ⟨E, hE⟩ := sob_le_gag hs hs1
  refine ⟨2 * (C₁ * (E * A * B)) + 2 * C₂, by positivity, fun φ hφ => ?_⟩
  have h0 : ∀ ψ : ℂ → ℝ, 0 ≤ IGBlueprint.sobolevSq s ψ := fun ψ => integral_nonneg fun ξ => by positivity
  have h3 := h1 (P φ) (closure_minimal (fun y hy => hPs φ hφ y hy) hfK.isClosed)
  have h4 : IGBlueprint.sobolevSq s (P φ) ≤ E * A * B * IGBlueprint.sobolevSq s φ := by
    have h5 := hE (P φ) (P φ).contDiff (P φ).hasCompactSupport
    have h6 := hA φ (P φ) (P φ).continuous hφ (hj φ) (hPs φ hφ)
    have h7 := hB φ φ.contDiff φ.hasCompactSupport
    refine (ENNReal.ofReal_le_ofReal_iff (by have := h0 φ; positivity)).1 (h5.trans ?_)
    calc (E : ℝ≥0∞) * gag s (P φ) ≤ E * (A * ENNReal.ofReal (B * IGBlueprint.sobolevSq s φ)) := by gcongr; exact h6.trans (by gcongr)
      _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal (p := E), ← ENNReal.ofReal_coe_nnreal (p := A), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have h8 := h2 φ hφ
  rw [Lib.N25_2.regular_apply (l2_cont (hf.corr_cont γ)).loc] at h8
  show (pullAdd V f (corr γ f) h φ) ^ 2 ≤ _
  rw [hP]
  set a := h (P φ)
  set b := ∫ z, corr γ f z * φ z
  have h9 : a ^ 2 ≤ C₁ * (E * A * B * IGBlueprint.sobolevSq s φ) := h3.trans (by gcongr)
  nlinarith [sq_nonneg (a - b)]

end MoT.S15O3
