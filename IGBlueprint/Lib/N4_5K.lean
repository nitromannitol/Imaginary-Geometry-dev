import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.S02Field
import IGBlueprint.Lib.N25_2CM
import InteractingSLE.Spec.Restart.ChartGauss
import InteractingSLE.GFF.Markov

/-!
# Node 4.5, (C2K): the conditional field given the chord

The kernel of (C2) is the conditional kernel of the joint law `paired k w` of the chord and the field.
The field space is standard Borel (LQGMetric's `standardBorelSpace_distOn`). We identify the
kernel through characteristic functionals, following Leo's `ae_isGFFWithBoundaryData_of_condExp`
(Restart/ChartGauss) with the fixed domain `H` replaced by `H \ trace`:

* `gCF U m Φ = exp(i ∫ m Φ − ½ ‖Φ‖²_{H⁻¹(U)})`: the Gaussian characteristic value.
* `exists_gLaw`: for an open `U ⊆ H` and a locally integrable `m`, a probability law on fields with
  characteristic functional `gCF U m`, under which `offProc U m` is a zero-boundary GFF on `U`. This is
  the Markov map of Proposition 3.1 (`GFF.exists_markovMap_of_subset_H`) applied to `zbLaw hWin`,
  shifted by `m`.
* `given_condKernel`: `Given (paired k w) Prod.fst Prod.snd (paired k w).condKernel`.
* `ae_char`: from the unconditional characteristic identity `CharGiven`, for almost every chord the
  kernel has the characteristic values `gCF` at the countably many rational combinations of the
  generating tests.
* **`C2K_of`**: `CharGiven` and the pointwise pocket means give
  `Conditional (paired k w) Prod.fst Prod.snd (FieldAt k w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric (IsZBGFFProcess)
open IGBlueprint.Lib.N4_5J

namespace IGBlueprint.Lib.N4_5K

/-! ### The domain off the trace -/

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace := by
  have e : c.trace = range c.rep := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      show c.rep ⟨t, ht⟩ = c.run t
      unfold Curve.run
      rw [dite_eq_left_of_eq_true (eq_true ht)]
    · rintro ⟨u, rfl⟩
      refine ⟨u, u.2, ?_⟩
      show c.run u = c.rep u
      unfold Curve.run
      rw [dite_eq_left_of_eq_true (eq_true u.2)]
  have h : IsClosed c.trace := by
    rw [e]
    exact (isCompact_range c.rep.continuous).isClosed
  exact h.preimage OnePoint.continuous_coe

/-- The upper half plane minus the trace of the chord, as an open set. -/
def offTr (c : Curve) : TopologicalSpace.Opens ℂ :=
  ⟨H \ c.finiteTrace, QuantumZipper.isOpen_H.sdiff (isClosed_finiteTrace c)⟩

theorem coe_offTr (c : Curve) : (offTr c : Set ℂ) = H \ c.finiteTrace := rfl

theorem offTr_sub (c : Curve) : (offTr c : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset

/-! ### The Gaussian law off the trace -/

/-- The Gaussian characteristic value with mean `m` and the covariance of the zero-boundary GFF
on `U`. -/
def gCF (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (Φ : HTest) : ℂ :=
  Complex.exp (Complex.I * ((∫ z, m z * Φ z : ℝ) : ℂ) -
    (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov U Φ Φ : ℝ) : ℂ))

theorem norm_gCF (U : TopologicalSpace.Opens ℂ) (m : ℂ → ℝ) (Φ : HTest) :
    ‖gCF U m Φ‖ = ‖gCF U 0 Φ‖ := by
  simp only [gCF, Complex.norm_exp]
  congr 1
  simp

/-- **The Gaussian law on fields with mean `m` and the covariance of the zero-boundary GFF on
`U`.** -/
theorem exists_gLaw {U : TopologicalSpace.Opens ℂ} (hU : (U : Set ℂ) ⊆ QuantumZipper.H)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) :
    ∃ ν : Measure HField, IsProbabilityMeasure ν ∧
      (∀ Φ : HTest, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ν = gCF U m Φ) ∧
      IsZBGFFProcess U (offProc U m) ν := by
  have hUH : U ≤ hWin := hU
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap_of_subset_H
    (D := InteractingSLE.upperHalfPlaneOpens) hUH subset_rfl
  have hZ := InteractingSLE.Coupling.isZeroBoundaryGFF_zbLaw
    (D := InteractingSLE.upperHalfPlaneOpens) subset_rfl
  have hd := hG (P := InteractingSLE.Coupling.zbLaw InteractingSLE.upperHalfPlaneOpens) (h := id) hZ
  set P := InteractingSLE.Coupling.zbLaw InteractingSLE.upperHalfPlaneOpens
  set T : HField → HField := fun u => G u + regular hWin m with hT
  have hTm : Measurable T :=
    LQGMetric.measurable_distOn_iff.2 fun φ =>
      (LQGMetric.measurable_distOn_apply φ |>.comp hGm).add_const _
  have hTa : ∀ (u : HField) (Φ : HTest), T u Φ = G u Φ + ∫ z, m z * Φ z := fun u Φ => by
    show G u Φ + regular hWin m Φ = _
    rw [N25_2.regular_apply hm]
  refine ⟨P.map T, inferInstance, fun Φ => ?_, ?_⟩
  · rw [integral_map hTm.aemeasurable (InteractingSLE.GFF.measurable_exp_I_mul
      (LQGMetric.measurable_distOn_apply Φ)).aestronglyMeasurable]
    have hGa : HasGaussianLaw (fun u => G u Φ) P :=
      hd.isZBGFFExtOn.gaussian.hasGaussianLaw_eval Φ
    have hcov : cov[fun u => G u Φ, fun u => G u Φ; P] =
        QuantumZipper.zeroGFFTestCov U Φ Φ := hd.isZBGFFExtOn.covariance_eq' Φ Φ
    have e : ∀ u : HField, Complex.exp (Complex.I * (T u Φ : ℂ)) =
        Complex.exp (Complex.I * (G u Φ : ℂ)) *
          Complex.exp (Complex.I * ((∫ z, m z * Φ z : ℝ) : ℂ)) := fun u => by
      rw [← Complex.exp_add, hTa]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_mul_const, InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw hGa
      (hd.isZBGFFExtOn.centered Φ), ← covariance_self hGa.aemeasurable, hcov, gCF,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · refine InteractingSLE.Restart.isZBGFFProcess_map hTm (fun ψ =>
      (LQGMetric.measurable_distOn_apply _).sub_const _) ?_
    have e : (fun (ψ : Test U) (u : HField) => offProc U m ψ (T u)) =
        fun ψ u => G u (InteractingSLE.GFF.testIncl U hWin ψ) := by
      funext ψ u
      rw [offProc, hTa, InteractingSLE.GFF.coe_testIncl hUH]
      ring
    rw [e]
    refine ⟨fun ψ => (LQGMetric.measurable_distOn_apply _).comp hGm,
      hd.isZBGFFExtOn.gaussian.comp_right (InteractingSLE.GFF.testIncl U hWin),
      fun ψ => hd.isZBGFFExtOn.centered _, fun ψ ψ' => ?_⟩
    change cov[fun u => G (id u) (InteractingSLE.GFF.testIncl U hWin ψ),
      fun u => G (id u) (InteractingSLE.GFF.testIncl U hWin ψ'); P] = _
    rw [hd.isZBGFFExtOn.covariance_eq', InteractingSLE.GFF.coe_testIncl hUH,
      InteractingSLE.GFF.coe_testIncl hUH]

theorem norm_gCF_le {U : TopologicalSpace.Opens ℂ} (hU : (U : Set ℂ) ⊆ QuantumZipper.H)
    (m : ℂ → ℝ) (Φ : HTest) : ‖gCF U m Φ‖ ≤ 1 := by
  rw [norm_gCF]
  obtain ⟨ν, hν, hcf, -⟩ := exists_gLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  rw [show gCF U 0 Φ = gCF U (fun _ => 0) Φ from rfl, ← hcf Φ]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun u =>
    (Complex.norm_exp_I_mul_ofReal _).le)).trans ?_
  simp

/-! ### The conditional kernel -/

variable {k : ℝ} {w : Word}

theorem aem_pair (hk : 0 < k) (hw : w.ordered) :
    AEMeasurable (fun a : Stage × HField => (a.1.path, a.2)) (coupled k w) := by
  obtain ⟨e, X, h, ⟨-, -, hae⟩, hXh, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).1.exists
  refine ⟨fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2),
    (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
  have hg : ∀ᵐ a ∂coupled k w, a.1 ∈ PathMeasurable.good := by
    rw [← hlaw]
    refine (ae_map_iff hXh (PathMeasurable.measurableSet_good.preimage measurable_fst)).2 ?_
    filter_upwards [hae] with ω hω
    exact PathMeasurable.good_of_generated hω.2
  filter_upwards [hg] with a ha
  rw [PathMeasurable.path_eq_raw ha]

theorem isProb_paired (hk : ordinary k) (hw : w.ready) : IsProbabilityMeasure (paired k w) := by
  have := N2_3KK.isProbabilityMeasure_coupled hk.1 hw.1
  exact (Measure.isProbabilityMeasure_map_iff (aem_pair hk.1 hw.1)).2 this

theorem given_condKernel [IsFiniteMeasure (paired k w)] :
    Given (paired k w) Prod.fst Prod.snd (paired k w).condKernel := by
  set ρ := paired k w
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
    ρ.condKernel.measurable.aemeasurable, Eventually.of_forall fun _ => inferInstance,
    fun A B hA hB => ?_⟩
  have e1 : ρ {ω | ω.1 ∈ A ∧ ω.2 ∈ B} = (ρ.fst ⊗ₘ ρ.condKernel) (A ×ˢ B) := by
    rw [ρ.disintegrate ρ.condKernel]
    rfl
  rw [e1, Measure.compProd_apply_prod hA hB, Measure.fst,
    setLIntegral_map hA (ρ.condKernel.measurable_coe hB) measurable_fst]

/-- **The characteristic identity of the field given the chord**: on every event of the chord,
the field has the characteristic value of the Gaussian law with mean `M c` and the covariance of
the zero-boundary GFF on `H \ trace`. -/
def CharGiven (k : ℝ) (w : Word) (M : Curve → ℂ → ℝ) : Prop :=
  (∀ Φ : HTest, AEStronglyMeasurable (fun c => gCF (offTr c) (M c) Φ)
    ((paired k w).map Prod.fst)) ∧
  ∀ (Φ : HTest) (A : Set Curve), MeasurableSet A →
    ∫ ω in Prod.fst ⁻¹' A, Complex.exp (Complex.I * (ω.2 Φ : ℂ)) ∂paired k w =
      ∫ ω in Prod.fst ⁻¹' A, gCF (offTr ω.1) (M ω.1) Φ ∂paired k w

theorem measurable_cexp (Φ : HTest) :
    Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) :=
  InteractingSLE.GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply Φ)

/-- **The kernel has the Gaussian characteristic value at a test, for almost every chord.** -/
theorem ae_char [IsFiniteMeasure (paired k w)] {M : Curve → ℂ → ℝ} (hC : CharGiven k w M)
    (Φ : HTest) :
    (fun c => ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired k w).condKernel c)
      =ᵐ[(paired k w).map Prod.fst] fun c => gCF (offTr c) (M c) Φ := by
  set ρ := paired k w
  have hnorm : ∀ u : HField, ‖Complex.exp (Complex.I * (u Φ : ℂ))‖ ≤ 1 := fun u =>
    (Complex.norm_exp_I_mul_ofReal _).le
  have hFm : Measurable fun c => ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ρ.condKernel c :=
    ((measurable_cexp Φ).stronglyMeasurable.integral_kernel (κ := ρ.condKernel)).measurable
  have hFb : ∀ c, ‖∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ρ.condKernel c‖ ≤ 1 := fun c =>
    (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hnorm)).trans (by simp)
  have hgm : Measurable fun p : Curve × HField => Complex.exp (Complex.I * (p.2 Φ : ℂ)) :=
    (measurable_cexp Φ).comp measurable_snd
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun A _ _ => ?_) (fun A _ _ => ?_)
    fun A hA _ => ?_
  · exact (Integrable.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall hFb)).integrableOn
  · exact (Integrable.of_bound (hC.1 Φ) 1 (Eventually.of_forall fun c =>
      norm_gCF_le (offTr_sub c) _ Φ)).integrableOn
  calc ∫ c in A, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ρ.condKernel c ∂(ρ.map Prod.fst)
      = ∫ p in A ×ˢ univ, Complex.exp (Complex.I * (p.2 Φ : ℂ)) ∂(ρ.fst ⊗ₘ ρ.condKernel) := by
        rw [Measure.setIntegral_compProd hA MeasurableSet.univ]
        · simp only [Measure.restrict_univ]
          rfl
        · exact (Integrable.of_bound hgm.aestronglyMeasurable 1
            (Eventually.of_forall fun p => hnorm p.2)).integrableOn
    _ = ∫ ω in Prod.fst ⁻¹' A, Complex.exp (Complex.I * (ω.2 Φ : ℂ)) ∂ρ := by
        rw [ρ.disintegrate ρ.condKernel, Set.prod_univ]
    _ = ∫ ω in Prod.fst ⁻¹' A, gCF (offTr ω.1) (M ω.1) Φ ∂ρ := hC.2 Φ A hA
    _ = ∫ c in A, gCF (offTr c) (M c) Φ ∂(ρ.map Prod.fst) := by
        rw [setIntegral_map hA (hC.1 Φ) measurable_fst.aemeasurable]

/-- **(C2K) from the characteristic identity and the pointwise pocket means.** -/
theorem C2K_of (hk : ordinary k) (hw : w.ready) {M : Curve → ℂ → ℝ} (hC : CharGiven k w M)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (FieldAt k w) := by
  have := isProb_paired hk hw
  refine ⟨(paired k w).condKernel, given_condKernel, ?_⟩
  have hall := ae_all_iff.2 fun j : InteractingSLE.Restart.RatComb =>
    ae_char hC (InteractingSLE.Restart.ratComb hWin j)
  filter_upwards [hall, hM] with c hc hMc
  obtain ⟨ν, hνP, hcf, hz⟩ := exists_gLaw (offTr_sub c) hMc.1
  have he : (paired k w).condKernel c = ν := by
    refine InteractingSLE.Restart.ext_of_integral_cexp_ratComb fun j => ?_
    rw [hc j, hcf]
  refine ⟨offTr c, M c, coe_offTr c, ?_, hMc.2⟩
  rw [he]
  exact hz

end IGBlueprint.Lib.N4_5K
