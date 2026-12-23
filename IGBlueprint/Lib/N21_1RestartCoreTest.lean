import IGBlueprint.Lib.N21_1PartsEnd
import IGBlueprint.Lib.N21_1DiskMeanSew
import IGBlueprint.Lib.N21_1DiskWindowSew
import IGBlueprint.Lib.N4_6FieldRandom

/-!
# Node 21.1, Fact 7: the test pushed to the old disk

For a time `s` and a test `φ` in the new disk, `exists_sewTest` gives the test `Ψ` in the old disk
which computes the frozen transport by `r.inv s`. It is supported in the active component.

* `rechart_split`: the recharted field is the transport of `u - M s` plus the harmonic mean of the
  word at the cut. All logarithms have disappeared.
* `termCov_sew`: the variance left after the lifetime, tested against `Ψ`, is the variance left after
  the lifetime of the restarted path, tested against `φ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartCore

open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RadSew IGBlueprint.Lib.N4_6FieldCompose
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

theorem fld_ext {h k : DiskField} (e : ∀ φ : DiskTest, h φ = k φ) : h = k := ContinuousLinearMap.ext e

theorem exists_sewTest {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (φ : DiskTest) :
    ∃ Ψ : DiskTest, tsupport (Ψ : ℂ → ℝ) ⊆ r.dom s ∧
      (∀ b : ℂ → ℝ, ContinuousOn b D → ∀ u : DiskField,
        pullAdd dWin (r.inv s) b u φ = u Ψ + ∫ z, b z * φ z) ∧
      (∀ a : ℂ → ℝ, ∫ y, a y * Ψ y = ∫ z, a (r.inv s z) * φ z) ∧
      greenCov (r.dom s) Ψ Ψ = greenCov D φ φ := by
  have hW := contW hc s
  have hbij : BijOn (r.inv s) D (r.dom s) := RadGen.bijOn_radialInv hW
  have hd : DifferentiableOn ℂ (r.inv s) (points dWin) := by
    rw [points_diskWin]; exact radialInv_differentiableOn hW
  have hi : InjOn (r.inv s) (points dWin) := by rw [points_diskWin]; exact hbij.injOn
  have hsub : r.dom s ⊆ D := fun _ h => radialDomain_subset_D h
  have hm : MapsTo (r.inv s) (points dWin) (points dWin) := by
    rw [points_diskWin]; exact fun z hz => hsub (hbij.mapsTo hz)
  have hne (z : ℂ) (hz : z ∈ points dWin) : deriv (r.inv s) z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hd hi hz
  have himg : r.inv s '' points dWin = r.dom s := by rw [points_diskWin]; exact hbij.image_eq
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := pullAdd_rule hd hi hm (b := fun _ => 0) continuousOn_const
  have hsupp : tsupport (P φ : ℂ → ℝ) ⊆ r.dom s := himg ▸ hPs φ
  -- a function with the Jacobian rule on the image and zero outside is the pushed test
  have huniq (f : ℂ → ℝ) (h₁ : ∀ y ∉ r.dom s, f y = 0)
      (h₂ : ∀ z ∈ points dWin, f (r.inv s z) * ‖deriv (r.inv s) z‖ ^ 2 = φ z) :
      f = (P φ : ℂ → ℝ) := by
    funext y
    by_cases hy : y ∈ r.inv s '' points dWin
    · obtain ⟨z, hz, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (hne z hz)))
        ((h₂ z hz).trans (hPj φ z hz).symm)
    · rw [himg] at hy
      rw [h₁ y hy, image_eq_zero_of_notMem_tsupport fun h => hy (hsupp h)]
  refine ⟨P φ, hsupp, fun b hb u => ?_, fun a => hPi a φ, ?_⟩
  · obtain ⟨Q, hQs, hQe, -, hQj⟩ := pullAdd_rule hd hi hm (b := b) (by rw [points_diskWin]; exact hb)
    have hQs' : tsupport (Q φ : ℂ → ℝ) ⊆ r.dom s := himg ▸ hQs φ
    have e : Q φ = P φ := DFunLike.coe_injective
      (huniq _ (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hQs' h)) (hQj φ))
    rw [hQe, e]
  · let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain hW⟩
    have hg : IsConformalBijection (r.inv s) dWin U := 
      ⟨hd, by rw [show (U : Set ℂ) = r.inv s '' points dWin from himg.symm]; exact hi.bijOn_image⟩
    have hinv : ∀ z ∈ points dWin, Function.invFunOn (r.inv s) (points dWin) (r.inv s z) = z :=
      fun z hz => hi.leftInvOn_invFunOn hz
    have e : (confPushTest hg φ : ℂ → ℝ) = (P φ : ℂ → ℝ) := by
      refine huniq _ (fun y hy => ?_) fun z hz => ?_
      · change (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (r.inv s) (points dWin)) y‖ ^ 2 *
          φ (Function.invFunOn (r.inv s) (points dWin) y)) y = 0
        exact indicator_of_notMem hy _
      · change (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (r.inv s) (points dWin)) y‖ ^ 2 *
          φ (Function.invFunOn (r.inv s) (points dWin) y)) (r.inv s z) * _ = _
        have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv dWin.isOpen hd hi hinv ⟨z, hz, rfl⟩
        rw [hinv z hz] at h
        rw [indicator_of_mem (show r.inv s z ∈ (U : Set ℂ) from
          (himg ▸ mem_image_of_mem _ hz : r.inv s z ∈ r.dom s)),
          h.deriv, hinv z hz, norm_inv]
        field_simp [norm_ne_zero_iff.2 (hne z hz)]
    have h := zeroGFFTestCov_conformal hg φ φ
    rw [e] at h
    change greenCov (r.dom s) (P φ) (P φ) = greenCov (points dWin) φ φ at h
    rwa [points_diskWin] at h

/-- The recharted field without logarithms. -/
theorem rechart_split {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ) (s : ℝ≥0)
    {m : DiskField} (hm : Represents m (r.dom s) (r.survivorMean a q b C s)) (u : DiskField) :
    r.rechart (a.strength q) (chi q) b s u =
      pullAdd dWin (r.inv s) (fun _ => 0) (u - m) + regular dWin ((r.atCut a s).harmonic q C) := by
  have hW := contW hc s
  let β (z : ℂ) : ℝ := a.strength q * (logRatio D (r.inv s) (-(s : ℝ)) z).im -
    chi q * (logDeriv D (r.inv s) (-(s : ℝ)) z).im + b * (logRatio D (r.inv s) (-(s : ℝ)) z).re
  have h₁ : ContinuousOn (logRatio D (r.inv s) (-(s : ℝ))) D := (logRatio_radialInv hW).1.continuousOn
  have h₂ : ContinuousOn (logDeriv D (r.inv s) (-(s : ℝ))) D :=
    (radialInv_logDeriv_spec hW).1.continuousOn
  have hβ : ContinuousOn β D :=
    ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h₁)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h₂))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h₁))
  have hH : ContinuousOn ((r.atCut a s).harmonic q C) D :=
    (IGBlueprint.Lib.N21_1.harmonic_harmonic _ q C).continuousOn
  refine fld_ext fun φ => ?_
  obtain ⟨Ψ, hs, he, hi, -⟩ := exists_sewTest hc s φ
  have hsum : (pullAdd dWin (r.inv s) (fun _ => 0) (u - m) +
      regular dWin ((r.atCut a s).harmonic q C)) φ =
      pullAdd dWin (r.inv s) (fun _ => 0) (u - m) φ +
        regular dWin ((r.atCut a s).harmonic q C) φ := rfl
  have hu : (u - m) Ψ = u Ψ - m Ψ := rfl
  have hI₁ : Integrable fun z => β z * φ z :=
    integrable_mul_test (U := dWin) (by rw [points_diskWin]; exact hβ) φ
  have hI₂ : Integrable fun z => (r.atCut a s).harmonic q C z * φ z :=
    integrable_mul_test (U := dWin) (by rw [points_diskWin]; exact hH) φ
  have hM : m Ψ = (∫ z, (r.atCut a s).harmonic q C z * φ z) - ∫ z, β z * φ z := by
    rw [hm Ψ hs, hi, ← integral_sub hI₂ hI₁]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ D
    · have h := radial_rechart_mean hc a q b C s hz
      change r.survivorMean a q b C s (r.inv s z) * φ z =
        (r.atCut a s).harmonic q C z * φ z - β z * φ z
      rw [← h]
      ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (points_diskWin ▸ φ.tsupport_subset h)
      simp only [h0, mul_zero, sub_zero]
  change pullAdd dWin (r.inv s) β u φ = _
  rw [hsum, he β hβ, he _ continuousOn_const, hu, hM,
    IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic _ q C)]
  simp only [zero_mul, integral_zero]
  ring

/-- The Poisson factors after `s`, tested against the pushed test. -/
theorem against_poisson_sew {r : Radial} (hc : Continuous r.W) (s v : ℝ≥0) {φ Ψ : DiskTest}
    (hi : ∀ a : ℂ → ℝ, ∫ y, a y * Ψ y = ∫ z, a (r.inv s z) * φ z) :
    against (r.poisson (s + v)) Ψ = against ((r.rest s).poisson v) φ := by
  have hW := contW hc s
  rw [against, against, hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ D
  · have h : r.g s (r.inv s z) = z := (RadGen.invOn_radial hW).1 hz
    change r.poisson (s + v) (r.inv s z) * φ z = _
    rw [radial_poisson_sew (show r.inv s z ∈ r.dom s from (RadGen.bijOn_radialInv hW).mapsTo hz), h]
  · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hz (points_diskWin ▸ φ.tsupport_subset h)
    simp only [h0, mul_zero]

/-- The square of the tested Poisson factor is integrable up to the lifetime. -/
theorem integrableOn_poisson_sq {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent N r) (φ : DiskTest) :
    IntegrableOn (fun u : ℝ => against (r.poisson u.toNNReal) φ * against (r.poisson u.toNNReal) φ)
      ({u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0) := by
  have hm := measurable_diskIntegrand_section N (fun _ : Unit => r) φ ()
  have hb := diskIntegrand_bound N (fun _ : Unit => r) (fun _ => hc) φ ()
  have hI : Integrable (fun u => diskIntegrand N (fun _ : Unit => r) φ () u ^ 2)
      (volume.restrict (Ioi 0)) := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hs : MeasurableSet ({u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0) :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).inter measurableSet_Ioi
  refine (IntegrableOn.mono_set hI inter_subset_right).congr_fun (fun u hu => ?_) hs
  have h := diskIntegrand_eq (X := fun _ : Unit => r) (ω := ()) hc.1 hg hu.1 φ
  simp only [h, sq]

/-- The terminal variance of the pushed test is the terminal variance of the restarted path. -/
theorem termCov_sew {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hg : radialValidityEvent N r) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < r.life) {φ Ψ : DiskTest} (hsupp : tsupport (Ψ : ℂ → ℝ) ⊆ r.dom s)
    (hi : ∀ a : ℂ → ℝ, ∫ y, a y * Ψ y = ∫ z, a (r.inv s z) * φ z)
    (hG : greenCov (r.dom s) Ψ Ψ = greenCov D φ φ) :
    termCov r Ψ = termCov (r.rest s) φ := by
  let f (u : ℝ) := against (r.poisson u.toNNReal) Ψ * against (r.poisson u.toNNReal) Ψ
  let E : Set ℝ := {u : ℝ | ENNReal.ofReal u < r.life} ∩ Ioi 0
  let E' : Set ℝ := {u : ℝ | ENNReal.ofReal u < (r.rest s).life} ∩ Ioi 0
  have hf : IntegrableOn f E := integrableOn_poisson_sq hc hg Ψ
  have hE' : MeasurableSet E' :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).inter measurableSet_Ioi
  have hs0 : (0 : ℝ) ≤ s := s.2
  let sh : ℝ → ℝ := fun v => (s : ℝ) + v
  have hsh : MeasurableEmbedding sh := measurableEmbedding_addLeft (s : ℝ)
  have hmem (v : ℝ) (hv : 0 < v) : ENNReal.ofReal ((s : ℝ) + v) < r.life ↔
      ENNReal.ofReal v < (r.rest s).life := by
    change _ ↔ ENNReal.ofReal v < r.life - (s : ℝ≥0∞)
    rw [lt_tsub_iff_left, ENNReal.ofReal_add hs0 hv.le, ENNReal.ofReal_coe_nnreal]
  have hsplit : E = Ioc 0 (s : ℝ) ∪ sh '' E' := by
    ext u
    constructor
    · rintro ⟨hu, hu0⟩
      by_cases h : u ≤ s
      · exact Or.inl ⟨hu0, h⟩
      · have hv : 0 < u - s := sub_pos.2 (not_le.1 h)
        refine Or.inr ⟨u - s, ⟨(hmem _ hv).1 ?_, hv⟩, add_sub_cancel _ _⟩
        rwa [add_sub_cancel]
    · rintro (⟨h0, h1⟩ | ⟨v, ⟨hv, hv0⟩, rfl⟩)
      · refine ⟨lt_of_le_of_lt ?_ hs, h0⟩
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h1
      · exact ⟨(hmem v hv0).2 hv, add_pos_of_nonneg_of_pos hs0 hv0⟩
  have hdis : Disjoint (Ioc 0 (s : ℝ)) (sh '' E') := by
    refine Set.disjoint_left.2 ?_
    rintro _ h ⟨v, ⟨-, hv0⟩, rfl⟩
    exact absurd h.2 (not_le.2 (lt_add_of_pos_right _ hv0))
  have h₁ : ∫ u in Ioc 0 (s : ℝ), f u = greenCov D Ψ Ψ - greenCov D φ φ := by
    rw [← hG, radial_survivor_variance hc.1 s Ψ hsupp, intervalIntegral.integral_of_le hs0]
    exact integral_congr_ae (ae_of_all _ fun u => (sq _).symm)
  have h₂ : ∫ u in sh '' E', f u = ∫ v in E', against ((r.rest s).poisson v.toNNReal) φ *
      against ((r.rest s).poisson v.toNNReal) φ := by
    have hmp : MeasurePreserving sh volume volume := measurePreserving_add_left volume (s : ℝ)
    rw [hmp.setIntegral_image_emb hsh]
    refine setIntegral_congr_fun hE' fun v hv => ?_
    have e : ((s : ℝ) + v).toNNReal = s + v.toNNReal := by
      rw [Real.toNNReal_add hs0 (le_of_lt hv.2), Real.toNNReal_coe]
    simp only [f, sh, e, against_poisson_sew hc.1 s _ hi]
  have hu : ∫ u in E, f u = (∫ u in Ioc 0 (s : ℝ), f u) + ∫ u in sh '' E', f u := by
    rw [hsplit]
    exact setIntegral_union hdis (hsh.measurableSet_image.2 hE')
      (hf.mono_set (hsplit ▸ subset_union_left)) (hf.mono_set (hsplit ▸ subset_union_right))
  change greenCov D Ψ Ψ - ∫ u in E, f u = greenCov D φ φ - ∫ v in E', _
  rw [hu, h₁, h₂]
  ring

end IGBlueprint.Lib.N21_1RestartCore
