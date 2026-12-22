import IGBlueprint.Lib.N30_3FinPre
import IGBlueprint.Lib.N30_2EnergyTestFamily

/-!
# Node 30.3: a Green pairing is known from the generating tests

`greenDist : GreenDist`. The Riesz vector `rv W ψ` lies in the Dirichlet space of `W`, whose elements are square
integrable on every finite square `K` with a bound by the energy (`N30_2GreenLocalL2`). So for tests `χ` supported in `K`
the Green pairing of `ψ` and `χ` is `∫ v χ` over `K` with a fixed square integrable `v`; the tests need not be supported in
`W`. This is continuous in `χ` on each space of tests with a fixed compact support, where the generating tests are dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace Distributions ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  QuantumZipper QuantumZipper.K3 LQGMetric.MarkovNorm LQGMetric.MarkovExt
open IGBlueprint.Lib.N30_2PlanarSquare IGBlueprint.Lib.N30_2LocalEnergySpace IGBlueprint.Lib.N30_2EnergyLocalRep
  IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt IGBlueprint.Lib.N30_2EnergyTestFamily

/-- A test on a window as a test on the plane. -/
def gdTop {U : Window} (φ : Test U) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

/-- The pairing of a Riesz vector with a vector of the Dirichlet space is an integral over a square. -/
theorem inner_rv_square {W : Window} (hW : ZBAdmissible W) {a c l : ℝ} (hl : 0 < l) (η : Test W)
    (hη : tsupport (η : ℂ → ℝ) ⊆ meshSquare a c l) (hη1 : ∫ z, η z = 1) (χ : TestC)
    (hχ : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (u : gradClosure (W : Set ℂ) (zeroSpace W)) :
    ⟪rv W χ, cmIso hgm.1 W u⟫ = ∫ z in meshSquare a c l, localSquareL2 W a c l u z * χ z := by
  have hm : MemLp (fun z => χ z) 2 (volume.restrict (meshSquare a c l)) :=
    (χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport).restrict _
  have h1 : ∀ v : Lp ℝ 2 (volume.restrict (meshSquare a c l)),
      ⟪hm.toLp _, v⟫ = ∫ z in meshSquare a c l, v z * χ z := fun v => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial]
  rw [← h1]
  refine (denseRange_gradLin W).induction_on (p := fun u => ⟪rv W χ, cmIso hgm.1 W u⟫ =
    ⟪hm.toLp _, localSquareL2 W a c l u⟫) u ?_ fun f => ?_
  · exact isClosed_eq (continuous_const.inner (cmIso hgm.1 W).continuous)
      (continuous_const.inner (localSquareL2 W a c l).continuous)
  · rw [localSquareL2_gradLin hW hl η hη hη1 f, h1, cmIso_gradLin]
    have h2 : ⟪rv W χ, cmLin hgm.1 W f⟫ = ∫ x, χ x * f.1 x := inner_rv_gd hW χ f
    rw [h2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meshSquare a c l) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχ h), zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [(test_memLp_square f a c l).coeFn_toLp] with z hz
    rw [show testSquareLin W a c l f z = f.1 z from hz, mul_comm]

/-- **The Green pairing is continuous** on the tests with a fixed compact support, which need not lie in the domain. -/
theorem continuous_green {U W : Window} (hW : ZBAdmissible W) (ψ : Test U) {C : Compacts ℂ} (hC : (C : Set ℂ) ⊆ U) :
    Continuous fun φ : 𝓓^{⊤}_{C}(ℂ, ℝ) => greenCov (points W) ψ (TestFunction.ofSupportedIn hC φ : Test U) := by
  have h0 : ∀ χ : Test U, greenCov (points W) ψ χ = ⟪rv W (gdTop χ), rv W (gdTop ψ)⟫ := fun χ => by
    rw [real_inner_comm]
    exact (inner_rv_rv hW (gdTop ψ) (gdTop χ)).symm
  simp only [h0]
  by_cases hne : (W : Set ℂ).Nonempty
  swap
  · have h1 : ∀ φ : 𝓓^{⊤}_{C}(ℂ, ℝ), rv W (gdTop (TestFunction.ofSupportedIn hC φ : Test U)) = rv W 0 := fun φ =>
      rv_congr hW fun x hx => (hne ⟨x, hx⟩).elim
    simp only [h1]
    exact continuous_const
  obtain ⟨η, hη1⟩ := exists_unit_anchor hne
  obtain ⟨a, c, l, hl, hbig⟩ := N30_2GridSelection.exists_containing_square (η.hasCompactSupport.isCompact.union C.isCompact)
  have hη : tsupport (η : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => hbig (Or.inl hz)
  have hCK : (C : Set ℂ) ⊆ meshSquare a c l := fun z hz => hbig (Or.inr hz)
  obtain ⟨u, hu⟩ := rv_mem W (gdTop ψ)
  have hu' : cmIso hgm.1 W u = rv W (gdTop ψ) := hu
  have : IsFiniteMeasure (volume.restrict (meshSquare a c l)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (N30_2SubsquareL2.meshSquare_measure_ne_top _ _ _)⟩
  have hi : Integrable (fun z => localSquareL2 W a c l u z) (volume.restrict (meshSquare a c l)) :=
    (Lp.memLp (localSquareL2 W a c l u)).integrable one_le_two
  let incl : 𝓓^{⊤}_{C}(ℂ, ℝ) →L[ℝ] BoundedContinuousFunction ℂ ℝ :=
    ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
  have he : (fun φ : 𝓓^{⊤}_{C}(ℂ, ℝ) => ⟪rv W (gdTop (TestFunction.ofSupportedIn hC φ : Test U)), rv W (gdTop ψ)⟫) =
      integralPairingBCF hi ∘ incl := by
    funext φ
    rw [← hu', inner_rv_square hW hl η hη hη1 _ (φ.tsupport_subset.trans hCK)]
    rfl
  rw [he]
  exact (integralPairingBCF hi).continuous.comp incl.continuous

/-- **A Green pairing is known from the generating tests.** -/
theorem greenDist : GreenDist := by
  intro U W hW ψ T h φ
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  let f : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun z hz => image_eq_zero_of_notMem_tsupport fun h' => hz (hn h')⟩
  have hf : TestFunction.ofSupportedIn (exhaustK_subset U n) f = φ := by ext z; rfl
  have hc : Continuous fun g : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) => T (TestFunction.ofSupportedIn (exhaustK_subset U n) g) :=
    T.continuous.comp (TestFunction.ofSupportedInCLM ℝ (exhaustK_subset U n)).continuous
  have hEq := (denseRange_denseSeqK U n).equalizer (continuous_green hW ψ (exhaustK_subset U n)) hc
    (funext fun k => h (n, k))
  simpa only [hf] using congrFun hEq f

end IGBlueprint.Lib.N30_3Fin
