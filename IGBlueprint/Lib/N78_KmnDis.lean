import IGBlueprint.Lib.N78_KmnTxt
import IGBlueprint.Lib.N78_KmnVal
import IGBlueprint.Lib.N79_1CmnHarZer
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N4_5ZV
import IGBlueprint.Lib.N30_2FinProp
import InteractingSLE.Spec.Sobolev.CondMean
import Mathlib.Probability.Martingale.Convergence

/-!
# Node 78.1, sub-part E0: the conditional mean of the field given a curve

* `distMean μ`: the means of the conditional law of the field given the curve, as one distribution.
* `condExp_eq`, `distMean_eq`: it is the conditional mean on every test.
* `harmonic_distMean`: if the curve is known at the end of an increasing sequence of sigma fields, and the conditional
  means at its members are harmonic on open sets which contain the complement of the curve, then `distMean` is
  harmonic off the curve. On the event that the support of a test misses the curve the means of the Laplacian vanish
  at each member, so at the end (Levy), so given the curve (tower property).
* `offMean_of_harmonic`: a harmonic `distMean` gives `OffMean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmn

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 LQGMetric N37_4Fin
open IGBlueprint.Lib.N4_5K (offTr)

/-- The mean of a test under the conditional law. -/
def testMean (μ : Measure (Curve × HField)) [IsFiniteMeasure μ] (φ : HTest) (c : Curve) : ℝ :=
  ∫ u, u φ ∂μ.condKernel c

/-- The means of all tests as one distribution. -/
def distMean (μ : Measure (Curve × HField)) [IsFiniteMeasure μ] (c : Curve) : HField :=
  pairJInv hWin fun j => testMean μ (comb hWin j) c

variable {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ]

theorem measurable_testMean (φ : HTest) : Measurable (testMean μ φ) :=
  ((measurable_distOn_apply φ).stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable

theorem measurable_distMean : Measurable (distMean μ) :=
  (measurable_pairJInv hWin).comp (measurable_pi_iff.2 fun j => measurable_testMean (comb hWin j))

/-- The mean of a test under the conditional law is the conditional expectation given the curve. -/
theorem condExp_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Curve}
    {h : Ω → HField} (hZ : Measurable Z) (hh : Measurable h) (hP : P.map (fun ω => (Z ω, h ω)) = μ) (φ : HTest)
    (hi : Integrable (fun ω => h ω φ) P) :
    P[fun ω => h ω φ | MeasurableSpace.comap Z inferInstance] =ᵐ[P] testMean μ φ ∘ Z := by
  have he := condExp_ae_eq_integral_condDistrib (μ := P) (X := Z) (Y := h) (f := fun u : HField => u φ)
    hZ hh.aemeasurable (measurable_distOn_apply φ).stronglyMeasurable hi
  have hk (ν ν' : Measure (Curve × HField)) [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (e : ν = ν') :
      ν.condKernel = ν'.condKernel := by subst ν; rfl
  have e : condDistrib h Z P = μ.condKernel := by
    rw [condDistrib]
    exact hk _ _ hP
  rw [e] at he
  exact he

section Field

variable {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) (hμ : μ.map Prod.snd = gffLaw hWin m)

include hm hμ

omit [IsProbabilityMeasure μ] in
theorem integrable_test (φ : HTest) : Integrable (fun x : Curve × HField => x.2 φ) μ := by
  have hG := N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (N79_1CmnHar.loc_harmonic hm)
  have h := (N79_1CmnHar.memLp_apply N37_3.hWin_adm hm φ).integrable one_le_two
  rw [← hμ] at h
  exact h.comp_measurable measurable_snd

theorem distMean_eq (φ : HTest) : ∀ᵐ c ∂μ.map Prod.fst, distMean μ c φ = testMean μ φ c := by
  obtain ⟨M, -, hM, -⟩ := InteractingSLE.Sobolev.exists_condMean_version (P := μ) (h := Prod.snd) measurable_snd
    (𝓕 := MeasurableSpace.comap (Prod.fst : Curve × HField → Curve) inferInstance) measurable_fst.comap_le
    (integrable_test hm hμ) (ε := 1 / 2) (by norm_num) (by norm_num) fun ζ => by
      have h := N79_1CmnHar.sr1 N37_3.hWin_adm hm ζ
      rw [← hμ, lintegral_map (InteractingSLE.Sobolev.measurable_negSobolevSq _ ζ) measurable_snd] at h
      exact h
  have key : ∀ ψ : HTest, ∀ᵐ x ∂μ, M x ψ = testMean μ ψ x.1 := fun ψ => by
    filter_upwards [hM ψ, condExp_eq (P := μ) measurable_fst measurable_snd Measure.map_id ψ
      (integrable_test hm hμ ψ)] with x a b
    exact a.trans b
  refine (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
    ((measurable_distOn_apply φ).comp measurable_distMean) (measurable_testMean φ))).2 ?_
  filter_upwards [ae_all_iff.2 fun j => key (comb hWin j), key φ] with x a b
  have e : distMean μ x.1 = M x := by
    unfold distMean
    rw [← pairJInv_pairJ (U := hWin) (M x)]
    congr 1
    funext j
    exact (a j).symm
  show distMean μ x.1 φ = testMean μ φ x.1
  rw [e, b]

/-- **A harmonic mean gives `OffMean`.** -/
theorem offMean_of_harmonic (hh : ∀ᵐ c ∂μ.map Prod.fst, HarmonicDist (distMean μ c) (offTr c)) :
    ∃ M : Curve → ℂ → ℝ, OffMean μ M := by
  obtain ⟨v, hv, h⟩ := exists_value
  refine ⟨fun c z => v (distMean μ c, z),
    hv.comp ((measurable_distMean.comp measurable_fst).prodMk measurable_snd), ?_, fun φ => ?_⟩
  · filter_upwards [hh] with c hc
    exact (h _ _ (offTr c).isOpen (N4_5K.offTr_sub c) hc).1
  · filter_upwards [hh, distMean_eq hm hμ φ] with c hc he hφ
    exact he.symm.trans ((h _ _ (offTr c).isOpen (N4_5K.offTr_sub c) hc).2 φ hφ)

/-- **The conditional mean given the curve is harmonic off the curve.** -/
theorem harmonic_distMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Curve}
    {h : Ω → HField} (hZ : Measurable Z) (hh : Measurable h) (hP : P.map (fun ω => (Z ω, h ω)) = μ)
    (ℱ : Filtration ℕ mΩ) (hZℱ : Measurable[⨆ n, ℱ n] Z) {M : ℕ → Ω → HField} {A : ℕ → Ω → Set ℂ}
    (hM : ∀ n (φ : HTest), P[fun ω => h ω φ | ℱ n] =ᵐ[P] fun ω => M n ω φ)
    (hA : ∀ n, ∀ᵐ ω ∂P, IsOpen (A n ω) ∧ (offTr (Z ω) : Set ℂ) ⊆ A n ω ∧ HarmonicDist (M n ω) (A n ω)) :
    ∀ᵐ c ∂μ.map Prod.fst, HarmonicDist (distMean μ c) (offTr c) := by
  have hZh : Measurable fun ω => (Z ω, h ω) := hZ.prodMk hh
  have hlaw : μ.map Prod.fst = P.map Z := by
    rw [← hP, Measure.map_map measurable_fst hZh]
    rfl
  have hle : ⨆ n, ℱ n ≤ mΩ := iSup_le fun n => ℱ.le n
  have hZle : MeasurableSpace.comap Z inferInstance ≤ ⨆ n, ℱ n := hZℱ.comap_le
  have key : ∀ q, ∀ᵐ c ∂μ.map Prod.fst, tsupport (lgen hWin q : ℂ → ℝ) ⊆ (offTr c : Set ℂ) →
      distMean μ c (lapT hWin (lgen hWin q)) = 0 := fun q => by
    set K := tsupport (lgen hWin q : ℂ → ℝ) with hK
    set ψ := lapT hWin (lgen hWin q) with hψ
    set f : Ω → ℝ := fun ω => h ω ψ with hf
    have hi : Integrable f P := by
      have h1 := integrable_test hm hμ ψ
      rw [← hP] at h1
      exact h1.comp_measurable hZh
    set D : Set Curve := {c | K ⊆ (offTr c : Set ℂ)} with hD
    have hDm : MeasurableSet D := N4_5ZV.measurableSet_compact_subset_offTr (lgen hWin q).hasCompactSupport.isCompact
    have h1 : ∀ᵐ ω ∂P, ω ∈ Z ⁻¹' D → (P[f | ⨆ n, ℱ n]) ω = 0 := by
      filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := ℱ) f, ae_all_iff.2 fun n => hM n ψ, ae_all_iff.2 hA]
        with ω a b c hω
      refine tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ?_)
      rw [b n]
      have h0 : tsupport (lgen hWin q : ℂ → ℝ) ⊆ (offTr (Z ω) : Set ℂ) := hω
      rw [hψ, lapT_eq]
      exact (N30_2Fin.HD.lap (c n).1 (c n).2.2 (zsT (lgen hWin q)) (h0.trans (c n).2.1)).symm
    have h2 : P[(Z ⁻¹' D).indicator f | ⨆ n, ℱ n] =ᵐ[P] 0 := by
      filter_upwards [condExp_indicator (m := ⨆ n, ℱ n) hi (hZℱ hDm), h1] with ω a b
      rw [a]
      by_cases hω : ω ∈ Z ⁻¹' D
      · rw [indicator_of_mem hω, b hω]; rfl
      · rw [indicator_of_notMem hω]; rfl
    have h3 : P[(Z ⁻¹' D).indicator f | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
      refine (condExp_condExp_of_le hZle hle).symm.trans ((condExp_congr_ae h2).trans ?_)
      rw [condExp_zero]
    rw [hlaw]
    have h4 : ∀ᵐ c ∂P.map Z, distMean μ c ψ = testMean μ ψ c := hlaw ▸ distMean_eq hm hμ ψ
    have h5 : ∀ᵐ c ∂P.map Z, c ∈ D → testMean μ ψ c = 0 := by
      refine (ae_map_iff hZ.aemeasurable (hDm.himp (measurableSet_eq_fun (measurable_testMean ψ) measurable_const))).2 ?_
      filter_upwards [condExp_eq hZ hh hP ψ hi, h3,
        condExp_indicator (m := MeasurableSpace.comap Z inferInstance) hi ⟨D, hDm, rfl⟩] with ω a b c hω
      rw [c, indicator_of_mem (show ω ∈ Z ⁻¹' D from hω), a] at b
      exact b
    filter_upwards [h4, h5] with c a b hc
    rw [a, b hc]
  filter_upwards [ae_all_iff.2 key] with c hc
  exact harmonic_of_gen (A := offTr c) (N4_5K.offTr_sub c) _ hc

end Field

end IGBlueprint.Lib.N78_Kmn
