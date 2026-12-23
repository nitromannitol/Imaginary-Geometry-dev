import IGBlueprint.Lib.N80_5FinGrfVal
import IGBlueprint.Lib.N80_5FinGrfTxt
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-!
# Node 80.5: the mean in the exterior, made history by history

`mean_of_char`: if for every single test in the exterior the conditional characteristic function is the Gaussian one with the
value `groundVal` less a fixed field, there is a field `N` for all tests at once which is grounded in the exterior.
Countably many tests on countably many windows determine the conditional law of the field; `extend_mean` makes `N`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 N21_3 N22_1 N25_2 N30_2EnergyDistribution
open LQGMetric InteractingSLE.GFF
open scoped Real ENNReal

/-- A plateau chosen from the hull alone. -/
def platOf (U : Window) (K : Set ℂ) : ℂ → ℝ := Classical.epsilon fun ψ => plateau K U ψ 1

theorem platOf_spec {U : Window} {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) : plateau K U (platOf U K) 1 := by
  refine Classical.epsilon_spec (p := fun ψ => plateau K U ψ 1) ?_
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK U.isOpen hKU
  obtain ⟨χ, -, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) hL hLU
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset, interior L, isOpen_interior, hKL,
    fun z hz => hχ1 (interior_subset hz)⟩

/-- The value of the mean at a test, from the time and the ray. -/
def valE (p : Seed) (U : Window) (m : ℂ → ℝ) (B : Fld U) (φ : Test U) (q : ℝ × PlaneRay) : ℝ :=
  groundVal q.2 p U m q.1 (platOf U (q.2.exterior q.1)ᶜ) φ - B φ

/-- The limit of the characteristic functions. -/
def charE (p : Seed) (U : Window) (m : ℂ → ℝ) (B : Fld U) (φ : Test U) (q : ℝ × PlaneRay) : ℂ :=
  charGaussian (valE p U m B φ q) (greenCov (points U \ q.2.trace q.1) φ φ)

theorem charE_stop (p : Seed) (U : Window) (m : ℂ → ℝ) (B : Fld U) (φ : Test U) (e : PlaneRay) (t : ℝ) :
    charE p U m B φ (t, e) = charE p U m B φ (t, e.absolute t) := by
  have h1 : (e.absolute t).exterior t = e.exterior t := by rw [exterior_absolute, min_self]
  have h2 : (e.absolute t).trace t = e.trace t := by rw [trace_absolute, min_self]
  have h3 : (e.absolute t).extMean p t = e.extMean p t := extMean_absolute le_rfl p
  unfold charE valE groundVal srcE
  simp only [h1, h2, h3]

/-- The Gaussian characteristic function on the generators of a smaller window gives it on all its tests. -/
theorem char_of_comb {U D W : Window} (hU : ZBAdmissible U) (hDU : D ≤ U) (hWD : W ≤ D) (κ : Measure (Fld U))
    [IsProbabilityMeasure κ] (G : Fld D)
    (h : ∀ c : CoordJ, (∫ T, cis (T (testIncl W U (comb W c))) ∂κ) =
      charGaussian (G (testIncl W D (comb W c))) (greenCov (points D) (comb W c) (comb W c))) (φ : Test W) :
    (∫ T, cis (T (testIncl W U φ)) ∂κ) = charGaussian (G (testIncl W D φ)) (greenCov (points D) φ φ) := by
  obtain ⟨ξ, hξ, -, hξC⟩ := exists_ambient_zb_law hU hDU
  have hr : Measurable (fun T : Fld U => (restrictDist W T : Fld W)) := measurable_restrictDist W
  have hr2 : Measurable (fun T : Fld U => (restrictDist W T : Fld W) + restrictDist W G) :=
    (N25_2.measurable_add_fld _).comp hr
  have hcm : ∀ φ : Test W, Measurable fun T : Fld W => cis (T φ) := fun φ =>
    N22_1Fin.continuous_cis.measurable.comp (measurable_distOn_apply φ)
  have hWU : W ≤ U := hWD.trans hDU
  have hval : ∀ φ : Test W, (∫ T, cis ((restrictDist W T : Fld W) φ + (restrictDist W G : Fld W) φ) ∂ξ) =
      charGaussian (G (testIncl W D φ)) (greenCov (points D) φ φ) := fun φ => by
    have e1 : ∀ T : Fld U, cis ((restrictDist W T : Fld W) φ + (restrictDist W G : Fld W) φ) =
        cis (T (testIncl D U (testIncl W D φ))) * cis (G (testIncl W D φ)) := fun T => by
      have e2 : testIncl W U φ = testIncl D U (testIncl W D φ) := by
        apply DFunLike.coe_injective
        rw [coe_testIncl hWU, coe_testIncl hDU, coe_testIncl hWD]
      rw [restrictDist_apply, restrictDist_apply, e2]
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e1]
    rw [integral_mul_const, hξC, coe_testIncl hDU, coe_testIncl hWD, N27_3K1.charG_eq (G _), N27_3K1.charG_eq 0]
  have hlaw : κ.map (fun T : Fld U => (restrictDist W T : Fld W)) =
      ξ.map (fun T : Fld U => (restrictDist W T : Fld W) + restrictDist W G) := by
    have : IsProbabilityMeasure (κ.map (fun T : Fld U => (restrictDist W T : Fld W))) :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ξ.map (fun T : Fld U => (restrictDist W T : Fld W) + restrictDist W G)) :=
      (Measure.isProbabilityMeasure_map_iff hr2.aemeasurable).2 inferInstance
    refine fld_measure_eq_of_comb_char fun c => ?_
    rw [integral_map hr.aemeasurable (hcm _).aestronglyMeasurable, integral_map hr2.aemeasurable (hcm _).aestronglyMeasurable]
    exact (h c).trans (hval (comb W c)).symm
  have h1 := congrArg (fun μ : Measure (Fld W) => ∫ T, cis (T φ) ∂μ) hlaw
  beta_reduce at h1
  rw [integral_map hr.aemeasurable (hcm _).aestronglyMeasurable, integral_map hr2.aemeasurable (hcm _).aestronglyMeasurable] at h1
  exact h1.trans (hval φ)

theorem mean_of_char {U : Window} (hU : ZBAdmissible U) (hUne : (points U).Nonempty) (J : Measure (ExitPair U))
    [IsProbabilityMeasure J] {τ : PlaneRay → ℝ} (hrec : AEMeasurable (stopRead τ) J) (p : Seed) {m b : ℂ → ℝ}
    (hm : Harmonic (points U) m)
    (hgeo : ∀ᵐ y ∂J, y.1.geometricTo (τ y.1) ∧ (y.1.exterior (τ y.1))ᶜ ⊆ points U)
    (hchar : ∀ φ : Test U, ∀ᵐ y ∂J, tsupport φ ⊆ y.1.exterior (τ y.1) →
      condExp (readSigma J (stopRead τ)) J (fun y => cis (y.2 φ)) y = charE p U m (regular U b) φ (τ y.1, y.1)) :
    ∃ N : ExitPair U → Fld U, (∀ᵐ y ∂J, groundedE y.1 p m (τ y.1) (N y + regular U b)) ∧
      GreenGivenE J (readSigma J (stopRead τ)) Prod.snd N (fun y => points U \ y.1.trace (τ y.1))
        (fun y => y.1.exterior (τ y.1)) := by
  have hS : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have hne : Nonempty (Fld U) := ⟨0⟩
  set B : Fld U := regular U b with hB
  set R := hrec.mk (stopRead τ) with hR
  have hRm : Measurable R := hrec.measurable_mk
  have hσ : readSigma J (stopRead τ) = readSigma J R := N21_1Pair.disk_readSigma_congr hrec.ae_eq_mk
  set κ : ExitPair U → Measure (Fld U) := fun y => condDistrib (Prod.snd : ExitPair U → Fld U) R J (R y) with hκ
  obtain ⟨W, hW⟩ := exists_windows
  set tst : ℕ → CoordJ → Test U := fun n c => testIncl (W n) U (comb (W n) c) with htst
  have h1 : ∀ᵐ y ∂J, ∀ n c, tsupport (tst n c) ⊆ y.1.exterior (τ y.1) →
      (∫ T, cis (T (tst n c)) ∂κ y) = charE p U m B (tst n c) (τ y.1, y.1) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun c => ?_
    have h2 := N21_2.condExp_readSigma_condDistrib (P := J) hRm (F := (Prod.snd : ExitPair U → Fld U)) measurable_snd.aemeasurable
      (f := fun T : Fld U => cis (T (tst n c)))
      (N22_1Fin.continuous_cis.measurable.comp (measurable_distOn_apply (tst n c)))
      (fun T => (Complex.norm_exp_ofReal_mul_I (T (tst n c))).le)
    rw [← hσ] at h2
    filter_upwards [h2, hchar (tst n c)] with y h3 h4 h5
    exact h3.symm.trans (h4 h5)
  have hex : ∀ᵐ y ∂J, ∃ N : Fld U, ∀ φ : Test U, tsupport φ ⊆ points U ∩ y.1.exterior (τ y.1) →
      N φ = valE p U m B φ (τ y.1, y.1) := by
    filter_upwards [h1, hgeo] with y h2 ⟨hg, hsub⟩
    set D : Window := extPart y.1 (τ y.1) hg U with hD
    have hDU : D ≤ U := fun z hz => hz.1
    have hpl := platOf_spec (fill_compact hg) hsub
    obtain ⟨G, hG⟩ := exists_ground_field hg p hU hUne hm hpl
    set G' : Fld D := G - restrictDist D B with hG'
    have hval : ∀ φ : Test D, G' φ = valE p U m B (testIncl D U φ) (τ y.1, y.1) := fun φ => by
      show G φ - (restrictDist D B : Fld D) φ = _
      rw [hG, restrictDist_apply]
      unfold valE
      rw [coe_testIncl hDU]
    have hzero : ∀ (φ : Test D), ∀ z ∉ points U ∩ y.1.exterior (τ y.1), φ z = 0 := fun φ z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    have hall : ∀ φ : Test D, (∫ T, cis (T (testIncl D U φ)) ∂κ y) = charGaussian (G' φ) (greenCov (points D) φ φ) := by
      intro φ
      obtain ⟨n, hn1, hn2⟩ := hW (tsupport φ) (points D) φ.hasCompactSupport D.isOpen φ.tsupport_subset
      have hWD : W n ≤ D := hn2
      set φ' : Test (W n) := onV φ hn1 with hφ'
      have e1 : testIncl (W n) D φ' = φ := by
        apply DFunLike.coe_injective; rw [coe_testIncl hWD]; rfl
      have e2 : testIncl (W n) U φ' = testIncl D U φ := by
        apply DFunLike.coe_injective; rw [coe_testIncl (hWD.trans hDU), coe_testIncl hDU]; rfl
      have h3 := char_of_comb hU hDU hWD (κ y) G' (fun c => ?_) φ'
      · rw [e1, e2] at h3; exact h3
      · have e3 : testIncl D U (testIncl (W n) D (comb (W n) c)) = tst n c := by
          apply DFunLike.coe_injective
          rw [coe_testIncl hDU, coe_testIncl hWD, coe_testIncl (hWD.trans hDU)]
        have hc : (tst n c : ℂ → ℝ) = testIncl (W n) D (comb (W n) c) := by rw [← e3, coe_testIncl hDU]
        have h4 : tsupport (tst n c) ⊆ y.1.exterior (τ y.1) := by
          rw [hc]
          exact (testIncl (W n) D (comb (W n) c)).tsupport_subset.trans fun z hz => hz.2
        refine (h2 n c h4).trans ?_
        unfold charE
        rw [hval, e3]
        congr 1
        show greenCov (points U \ y.1.trace (τ y.1)) (tst n c) (tst n c) = _
        rw [hc, green_fill hg U (hzero _) (hzero _), coe_testIncl hWD]
        rfl
    obtain ⟨N, hN⟩ := extend_mean hU hDU (κ y) G' hall
    refine ⟨N, fun φ hφ => ?_⟩
    have e4 : testIncl D U (onV φ (V := D) hφ) = φ := by
      apply DFunLike.coe_injective; rw [coe_testIncl hDU]; rfl
    have h5 := hN (onV φ (V := D) hφ)
    rw [hval, e4] at h5
    exact h5
  classical
  refine ⟨fun y => if h : ∃ N : Fld U, ∀ φ : Test U, tsupport φ ⊆ points U ∩ y.1.exterior (τ y.1) →
      N φ = valE p U m B φ (τ y.1, y.1) then h.choose else 0, ?_, fun φ => ?_⟩
  · filter_upwards [hex, hgeo] with y h2 ⟨hg, hsub⟩
    intro ψ hψ φ hφ
    rw [dif_pos h2, _root_.add_apply, h2.choose_spec φ hφ]
    show groundVal _ _ _ _ _ _ _ - B φ + B φ = _
    rw [sub_add_cancel]
    exact groundVal_indep hg p hU hm (platOf_spec (fill_compact hg) hsub) hψ φ hφ
  · filter_upwards [hex, hchar φ] with y h2 h3 h4
    rw [h3 h4, dif_pos h2, h2.choose_spec φ (subset_inter φ.tsupport_subset h4)]
    rfl

end IGBlueprint.Lib.N80_5FinGrf

end
