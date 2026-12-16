import IGBlueprint.Lib.N4_7
import IGBlueprint.S02Field
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Sobolev.CondMean
import InteractingSLE.Spec.Sec4.Special3Thin

/-!
# Node 4.7, second conjunct: the paired field is locally `H^{-s}` for every `s > 0`

IG.tex 1566-1567: the field of the coupling is a zero-boundary GFF plus a bounded harmonic mean,
hence locally in `H^{-s}` for every `s > 0`. Leo's `IsOptionalHullCoupling.lintegral_negSobolevSq_lt_top`
(Aux. lemma 11, (SR1)) gives `E ‖ζ h‖²_{H^{-s}} < ∞` for each cutoff `ζ`; Leo's duality bound
`sq_apply_mulTest_le` turns finiteness of `‖ζ T‖_{H^{-s}}` into the package's bound `NegSob`, after
`sobolevSq_le_sobIG` compares the two Fourier normalizations. A countable family of cutoffs and the
monotonicity in `s` give the bound for all `s > 0` at once; the law of the pair is that of node 2.3.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff Real

namespace IGBlueprint.Lib.N4_7Reg

open IGBlueprint IGBlueprint.Lib.N4_7 InteractingSLE.Sobolev LQGMetric FourierTransform

theorem integrable_weight {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {s : ℝ}
    (hs : 0 ≤ s) :
    Integrable (fun η : ℂ => (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ η, ‖𝓕 (cplx ψ) η‖ ≤ M := by
    rw [fourier_cplx_eq hψ hψc]
    obtain ⟨C, -, hC⟩ := (𝓕 (schwartzCplx hψ hψc) : SchwartzMap ℂ ℂ).decay 0 0
    exact ⟨C, fun η => by simpa using hC η⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * s)
  have hc := continuous_fourier_cplx hψ hψc
  refine ((integrable_one_add_pow_mul_norm_fourier hψ hψc m).const_mul M).mono'
    (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hs).mul
      (hc.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun η => ?_)
  have hF0 := norm_nonneg (𝓕 (cplx ψ) η)
  have hw : (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖η‖) ^ m := by
    calc (1 + ‖η‖ ^ 2) ^ s ≤ ((1 + ‖η‖) ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg η]) hs
      _ = (1 + ‖η‖) ^ (2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (1 + ‖η‖) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) hm
      _ = (1 + ‖η‖) ^ m := Real.rpow_natCast _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2
      ≤ (1 + ‖η‖) ^ m * (M * ‖𝓕 (cplx ψ) η‖) := by
        rw [sq ‖𝓕 (cplx ψ) η‖]
        exact mul_le_mul hw (mul_le_mul_of_nonneg_right (hM η) hF0) (by positivity)
          (by positivity)
    _ = M * ((1 + ‖η‖) ^ m * ‖𝓕 (cplx ψ) η‖) := by ring

/-- The reverse comparison to `sobIG_le`: `(2π)² ‖ψ‖²_{H^s} ≤ sobIG s ψ`. -/
theorem sobolevSq_le_sobIG {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {s : ℝ}
    (hs : 0 ≤ s) :
    ENNReal.ofReal ((2 * π) ^ 2) * sobolevSq s ψ ≤ ENNReal.ofReal (sobIG s ψ) := by
  have hc := continuous_fourier_cplx hψ hψc
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h4 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
  let G : ℂ → ℝ := fun η => (1 + ‖(2 * π) • η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2
  have hGc : Continuous G :=
    ((continuous_const.add ((continuous_const_smul _).norm.pow 2)).rpow_const
      fun _ => Or.inr hs).mul (hc.norm.pow 2)
  have hG : Integrable G := by
    refine ((integrable_weight hψ hψc hs).const_mul ((4 * π ^ 2) ^ s)).mono'
      hGc.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    have hw : (1 + ‖(2 * π) • η‖ ^ 2) ^ s ≤ (4 * π ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ]
      nlinarith [Real.pi_gt_three, sq_nonneg ‖η‖]
    have hG0 : 0 ≤ G η := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hG0]
    calc G η ≤ (4 * π ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  have e1 : sobIG s ψ = ∫ ξ : ℂ, G ((2 * π)⁻¹ • ξ) := by
    unfold sobIG
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [G, inner_eq_fourier, smul_inv_smul₀ hπ.ne']
  have hint : Integrable (fun ξ : ℂ => G ((2 * π)⁻¹ • ξ)) := hG.comp_smul (inv_ne_zero hπ.ne')
  have hm : Measurable fun ξ : ℂ => ENNReal.ofReal (G ((2 * π)⁻¹ • ξ)) :=
    ENNReal.measurable_ofReal.comp (hGc.comp (continuous_const_smul _)).measurable
  rw [e1, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ξ => by simp only [G, Pi.zero_apply]; positivity),
    lintegral_eq_mul_lintegral_smul _ hm hπ]
  gcongr
  unfold sobolevSq
  refine lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
  simp only [inv_smul_smul₀ hπ.ne', G, sobWeight]
  have h1 : (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖(2 * π) • η‖ ^ 2) ^ s := by
    apply Real.rpow_le_rpow (by positivity) _ hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖η‖)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Finite `‖ζₙ T‖_{H^{-s}}` for cutoffs `ζₙ = 1` on an exhaustion gives the package's local bound. -/
theorem negSob_of_cutoffs {U : Window} {s : ℝ} (hs : 0 < s) {T : Fld U} {ζ : ℕ → Test U}
    (hζ : ∀ n, EqOn (ζ n) 1 (exhaustK U n)) (hT : ∀ n, negSobolevSq s T (ζ n) < ⊤) :
    NegSob s T := by
  intro K hKU hK
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U hK hKU
  set N := negSobolevSq s T (ζ n) with hNdef
  have hN : N ≠ ⊤ := (hT n).ne
  have hπ2 : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  refine ⟨4 * N.toReal * ((2 * π) ^ 2)⁻¹ + 1, by positivity, fun φ hφ => ?_⟩
  have e : T φ = T (mulTest (ζ n) φ.contDiff) := by
    congr 1
    refine TestFunction.ext fun x => ?_
    rw [mulTest_apply]
    by_cases hx : x ∈ tsupport φ
    · rw [hζ n (hn (hφ hx)), Pi.one_apply, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have h1 := sq_apply_mulTest_le T (ζ n) φ.contDiff φ.hasCompactSupport s
  have h2 := sobolevSq_le_sobIG φ.contDiff φ.hasCompactSupport hs.le
  have hI0 : 0 ≤ sobIG s φ := integral_nonneg fun ξ => by positivity
  set S := sobolevSq s ⇑φ with hSdef
  have hS : S ≠ ⊤ := by
    intro h
    have hne : ENNReal.ofReal ((2 * π) ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hπ2
    rw [h, ENNReal.mul_top hne] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  have h2' : (2 * π) ^ 2 * S.toReal ≤ sobIG s φ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ2.le, ENNReal.toReal_ofReal hI0] at this
  rw [← hNdef] at h1
  rw [← e, ← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 : T φ ^ 2 ≤ 4 * N.toReal * S.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hS' : S.toReal ≤ ((2 * π) ^ 2)⁻¹ * sobIG s φ := (le_inv_mul_iff₀ hπ2).2 h2'
  have hN0 : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  calc T φ ^ 2 ≤ 4 * N.toReal * S.toReal := h3
    _ ≤ 4 * N.toReal * (((2 * π) ^ 2)⁻¹ * sobIG s φ) := by gcongr
    _ ≤ (4 * N.toReal * ((2 * π) ^ 2)⁻¹ + 1) * sobIG s φ := by nlinarith

theorem negSobolevSq_anti {U : Window} (T : Fld U) (ζ : Test U) {ε s : ℝ} (h : ε ≤ s) :
    negSobolevSq s T ζ ≤ negSobolevSq ε T ζ := by
  unfold negSobolevSq sobWeight
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by nlinarith [norm_nonneg ξ]) (by linarith)) (fourierSq_nonneg T ζ ξ)

theorem negSob_all {U : Window} {ζ : ℕ → Test U} (hζ : ∀ n, EqOn (ζ n) 1 (exhaustK U n))
    {T : Fld U} (hT : ∀ m n : ℕ, negSobolevSq (1 / ((m : ℝ) + 1)) T (ζ n) < ⊤) :
    ∀ s : ℝ, 0 < s → NegSob s T := by
  intro s hs
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hs
  exact negSob_of_cutoffs hs hζ fun n => (negSobolevSq_anti T (ζ n) hm.le).trans_lt (hT m n)

theorem exists_cutoffs (U : Window) : ∃ ζ : ℕ → Test U, ∀ n, EqOn (ζ n) 1 (exhaustK U n) := by
  choose ζ _ hζ using fun n => exists_cutoff_testOn (exhaustK U n).isCompact (exhaustK_subset U n)
  exact ⟨ζ, hζ⟩

/-- **Conjunct 2 from a coupled law**: if a coupled law exists, the field of the paired law is
locally `H^{-s}` for every `s > 0`, almost surely. -/
theorem ae_negSob {k : ℝ} {w : Word} (hμ : ∃ μ, IsCoupledLaw k w μ) :
    ∀ᵐ p ∂paired k w, ∀ s : ℝ, 0 < s → NegSob s p.2 := by
  obtain ⟨ζ, hζ⟩ := exists_cutoffs hWin
  set S : Set HField := {T | ∀ m n : ℕ, negSobolevSq (1 / ((m : ℝ) + 1)) T (ζ n) < ⊤} with hSdef
  have hSm : MeasurableSet S := by
    have : S = ⋂ m : ℕ, ⋂ n : ℕ, {T : HField | negSobolevSq (1 / ((m : ℝ) + 1)) T (ζ n) < ⊤} := by
      ext T; simp [hSdef]
    rw [this]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun n =>
      measurableSet_lt (measurable_negSobolevSq _ (ζ n)) measurable_const
  have hspec : IsCoupledLaw k w (coupled k w) := Classical.epsilon_spec hμ
  obtain ⟨e, X, h, ⟨-, ⟨F, B, hP, hC, -⟩, hgen⟩, hlaw⟩ := hspec
  haveI := hP
  have hh : Measurable h := hC.2.1
  have hae : ∀ᵐ o ∂e.law, h o ∈ S :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n =>
      ae_lt_top ((measurable_negSobolevSq _ (ζ n)).comp hh)
        (hC.lintegral_negSobolevSq_lt_top (by positivity) (ζ n)).ne
  have hS2 : MeasurableSet {p : Curve × HField | p.2 ∈ S} := measurable_snd hSm
  have hS2' : MeasurableSet {a : Stage × HField | a.2 ∈ S} := measurable_snd hSm
  have hcoup : ∀ᵐ a ∂coupled k w, a.2 ∈ S := by
    rw [← hlaw.2, ae_map_iff hlaw.1 hS2']
    exact hae
  have hgood : ∀ᵐ a ∂coupled k w, a.1 ∈ PathMeasurable.good := by
    rw [← hlaw.2, ae_map_iff hlaw.1 (measurable_fst PathMeasurable.measurableSet_good)]
    filter_upwards [hgen] with o ho
    exact PathMeasurable.good_of_generated ho.2
  have hg : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
    refine ⟨fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2),
      (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
    filter_upwards [hgood] with a ha
    rw [PathMeasurable.path_eq_raw ha]
  have hpair : ∀ᵐ p ∂paired k w, p.2 ∈ S := by
    unfold paired
    rw [ae_map_iff hg hS2]
    exact hcoup
  filter_upwards [hpair] with p hp
  exact negSob_all hζ hp

/-- **Conjunct 2 of node 4.7** (in the unfolded form `NegSob`), with the coupled law of node 2.3. -/
theorem conj2 : ∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
    ∀ᵐ p ∂paired k w, ∀ s : ℝ, 0 < s → NegSob s p.2 :=
  fun k hk w hw => ae_negSob (n2_3.1 k hk.1 w hw.1).1.exists

end IGBlueprint.Lib.N4_7Reg
