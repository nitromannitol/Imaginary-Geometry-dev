import IGBlueprint.Lib.PrintedP5A4Split
import IGBlueprint.Lib.N25_2Plane

/-!
# IG IV, Theorem 1.7: gluing two means

* `measurable_readSigma`: a measurable variable which is a.e. a function of `F` is measurable for what is known
  from `F`.
* `out_zero_random`: a centred field vanishes on a test which is zero on its (random) window.
* `mean_moved`: two centred fields, one for a random set inside a fixed window `V` and one for `V` itself, differ by
  a variable which the σ-field knows. So the second one has a mean on `V` with the covariance of the random set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem measurable_readSigma {Ω H E : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace E]
    {P : Measure Ω} {F : Ω → H} {X : Ω → E} (hX : Measurable X) {φ : H → E} (hφ : Measurable φ)
    (h : X =ᵐ[P] fun ω => φ (F ω)) : Measurable[readSigma P F] X := by
  intro B hB
  refine MeasurableSpace.measurableSet_generateFrom ⟨hX hB, F ⁻¹' (φ ⁻¹' B), ⟨_, hφ hB, rfl⟩, ?_⟩
  filter_upwards [h] with ω hω
  show X ω ∈ B ↔ F ω ∈ φ ⁻¹' B
  rw [mem_preimage, hω]

/-- **A centred field vanishes on a test which is zero on its window.** -/
theorem out_zero_random {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U : Window} (hU : ZBAdmissible U) {V : Ω → Window}
    {Z : Ω → Fld U} (hZ : Measurable Z)
    (hc : ∀ φ : Test U, P[fun ω => cis (Z ω φ) | G] =ᵐ[P]
      fun ω => charGaussian 0 (greenCov (points (V ω)) φ φ))
    (ψ : Test U) (h : ∀ᵐ ω ∂P, V ω ≤ U ∧ ∀ z ∈ points (V ω), ψ z = 0) : ∀ᵐ ω ∂P, Z ω ψ = 0 := by
  have h1 : Measurable fun ω => Z ω ψ := (LQGMetric.measurable_distOn_apply _).comp hZ
  have : IsProbabilityMeasure (P.map fun ω => Z ω ψ) :=
    (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
  have law : P.map (fun ω => Z ω ψ) = Measure.dirac 0 := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h3 : ∫ ω, cis (Z ω (t • ψ)) ∂P = 1 := by
      rw [← integral_condExp hG, integral_congr_ae (hc (t • ψ))]
      have e : (fun ω => charGaussian 0 (greenCov (points (V ω)) (t • ψ : Test U) (t • ψ : Test U)))
          =ᵐ[P] fun _ => (1 : ℂ) := by
        filter_upwards [h] with ω hω
        have h2 : ∀ z ∈ points (V ω), (t • ψ : Test U) z = 0 := fun z hz => by
          show t * ψ z = 0
          rw [hω.2 z hz, mul_zero]
        rw [greenCov_out hU hω.1 _ h2]
        simp [charGaussian]
      rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
    have h4 : (fun ω => cis (Z ω (t • ψ))) = fun ω => Complex.exp ((t : ℂ) * (Z ω ψ : ℂ) * Complex.I) := by
      funext ω
      unfold cis
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
    have h5 : charFun (Measure.dirac (0 : ℝ)) t = 1 := by
      rw [charFun_dirac]
      simp
    rw [h5, charFun_apply_real, integral_map h1.aemeasurable (by fun_prop), ← h3, h4]
  have := congrArg (fun μ : Measure ℝ => μ {0}ᶜ) law
  simp only [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl, mem_compl_iff,
    mem_singleton_iff, not_true_eq_false, not_false_eq_true, indicator_of_notMem] at this
  rw [Measure.map_apply h1 (measurableSet_singleton (0 : ℝ)).compl] at this
  exact ae_iff.2 this

theorem restrictField_apply' {U V : Window} (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    restrictField V h φ = h (asTest U φ) := N4_7.restrictField_apply hVU h φ

/-- **The second centred field has a mean for the random set.** -/
theorem mean_moved {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U V : Window} (hU : ZBAdmissible U) (hVU : V ≤ U)
    {Z ZD M MD pM pD : Ω → Fld U} {A : Ω → Window} (hZ : Measurable Z) (_hZD : Measurable ZD)
    (hrel : ∀ᵐ ω ∂P, ZD ω = Z ω + (M ω - MD ω))
    (hc : ∀ φ : Test U, P[fun ω => cis (Z ω φ) | G] =ᵐ[P]
      fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ))
    (hA : ∀ᵐ ω ∂P, A ω ≤ V)
    (hpM : ∀ᵐ ω ∂P, ∃ c : ℝ, pM ω = shift (M ω) c) (hpD : ∀ᵐ ω ∂P, ∃ c : ℝ, pD ω = shift (MD ω) c)
    (hpMm : Measurable[G] pM) (hpDm : Measurable[G] pD)
    (ψ : Test U) (hψ1 : mass ψ = 1) (hψ : ∀ z ∈ points V, ψ z = 0) (z1 : ∀ᵐ ω ∂P, ZD ω ψ = 0) :
    ∃ N : Ω → Fld V, Measurable[G] N ∧
      (∀ᵐ ω ∂P, ∀ φ : Test V, N ω φ = (M ω - MD ω) (asTest U φ)) ∧ ∀ φ : Test V,
      P[fun ω => cis (restrictField V (ZD ω) φ) | G] =ᵐ[P]
        fun ω => cis (N ω φ) * charGaussian 0 (greenCov (points (A ω)) (asTest U φ) (asTest U φ)) := by
  set N' : Ω → Fld U := fun ω => shift (pM ω - pD ω) (-((pM ω - pD ω) ψ)) with hN'
  have hsub : Measurable[G] fun ω => pM ω - pD ω := by
    refine (@LQGMetric.measurable_distOn_iff _ _ G _).2 fun φ => ?_
    exact ((LQGMetric.measurable_distOn_apply φ).comp hpMm).sub ((LQGMetric.measurable_distOn_apply φ).comp hpDm)
  have hN'm : Measurable[G] N' :=
    N25_2.measurable_shiftMap.comp (hsub.prodMk ((LQGMetric.measurable_distOn_apply ψ).comp hsub).neg)
  have z0 : ∀ᵐ ω ∂P, Z ω ψ = 0 := by
    refine out_zero_random hG hU hZ hc ψ ?_
    filter_upwards [hA] with ω hω
    exact ⟨hω.trans hVU, fun z hz => hψ z (hω hz)⟩
  have same : ∀ᵐ ω ∂P, ∀ χ : Test U, N' ω χ = (M ω - MD ω) χ := by
    filter_upwards [hrel, z0, z1, hpM, hpD] with ω hr h0 h1 hM hD
    intro χ
    obtain ⟨c, hc⟩ := hM
    obtain ⟨d, hd⟩ := hD
    have e0 : (M ω - MD ω) ψ = 0 := by
      have := congrArg (fun f : Fld U => f ψ) hr
      simp only [_root_.add_apply, h0, h1, zero_add] at this
      exact this.symm
    have eM : ∀ χ : Test U, pM ω χ = M ω χ + c * mass χ := fun χ => by rw [hc, N25_2Pin.shift_apply]
    have eD : ∀ χ : Test U, pD ω χ = MD ω χ + d * mass χ := fun χ => by rw [hd, N25_2Pin.shift_apply]
    have e1 : (pM ω - pD ω) ψ = c - d := by
      rw [_root_.sub_apply, eM, eD, hψ1]
      rw [_root_.sub_apply] at e0
      linear_combination e0
    simp only [hN']
    rw [N25_2Pin.shift_apply, e1, _root_.sub_apply, eM, eD, _root_.sub_apply]
    ring
  refine ⟨fun ω => restrictField V (N' ω), (N25_2.measurable_restrictField hVU).comp hN'm, ?_, fun φ => ?_⟩
  · filter_upwards [same] with ω h φ
    rw [restrictField_apply' hVU]
    exact h _
  set φ' : Test U := asTest U φ with hφ'
  have split : ∀ᵐ ω ∂P, cis (restrictField V (ZD ω) φ) = cis (N' ω φ') * cis (Z ω φ') := by
    filter_upwards [hrel, same] with ω hr h2
    have e3 : ZD ω φ' = N' ω φ' + Z ω φ' := by
      rw [h2, hr, _root_.add_apply, add_comm]
    rw [restrictField_apply' hVU, ← hφ', e3]
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hf : StronglyMeasurable[G] fun ω => cis (N' ω φ') :=
    (hcis.measurable.comp ((LQGMetric.measurable_distOn_apply φ').comp hN'm)).stronglyMeasurable
  have hgm : Measurable fun ω => cis (Z ω φ') :=
    hcis.measurable.comp ((LQGMetric.measurable_distOn_apply φ').comp hZ)
  have hnorm : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I x
  have hg : Integrable (fun ω => cis (Z ω φ')) P :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun ω => (hnorm _).le)
  have hfg : Integrable (fun ω => cis (N' ω φ') * cis (Z ω φ')) P := by
    refine Integrable.of_bound ((hf.mono hG).aestronglyMeasurable.mul hgm.aestronglyMeasurable) 1
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, hnorm, hnorm, one_mul]
  have pull := condExp_bilin_of_stronglyMeasurable_left (μ := P) (m := G) (ContinuousLinearMap.mul ℝ ℂ) hf
    (g := fun ω => cis (Z ω φ')) hfg hg
  refine (condExp_congr_ae split).trans (pull.trans ?_)
  filter_upwards [hc φ'] with ω hω
  show cis (N' ω φ') * (P[fun ω => cis (Z ω φ') | G]) ω = _
  rw [hω, restrictField_apply' hVU]

end IGBlueprint.PrintedP5
