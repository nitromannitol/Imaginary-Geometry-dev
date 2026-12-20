import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N22_1SeamDensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Common tested conditional characteristics identify the full kernel
under equivalent collar observation intensities. The laws can have
infinite mass and arbitrary distributional means. -/
theorem shared_conditional_chars {U : Window} {Y : Type} [MeasurableSpace Y]
    {μ ν : Measure Y} (hEq : Equivalent μ ν)
    (K L : Kernel Y (Fld U)) [IsMarkovKernel K] [IsMarkovKernel L]
    (g : CoordJ→Y→ℂ)
    (hK : ∀ c : CoordJ,∀ᵐ y∂μ,(∫ T,cis (T (comb U c))∂K y)=g c y)
    (hL : ∀ c : CoordJ,∀ᵐ y∂ν,(∫ T,cis (T (comb U c))∂L y)=g c y) :
    K=ᵐ[ν] L := by
  filter_upwards [ae_all_iff.2 (fun c=>hEq.2.ae_le (hK c)),ae_all_iff.2 hL] with y hy hz
  apply fld_measure_eq_of_comb_char
  intro c
  exact (hy c).trans (hz c).symm

/-- A shared conditional Gaussian characteristic functional forces the
entire change of measure to be the density of the collar marginal. -/
theorem density_of_common_chars {U : Window} {Y : Type} [MeasurableSpace Y]
    {W P : Measure (Fld U)} {H : Fld U→Y} (hH : Measurable H)
    (K L : Kernel Y (Fld U)) [IsMarkovKernel K] [IsMarkovKernel L]
    (hW : Given W H id K) (hP : Given P H id L)
    [SigmaFinite (W.map H)] [SigmaFinite (P.map H)] (hEq : Equivalent (W.map H) (P.map H))
    (g : CoordJ→Y→ℂ)
    (hK : ∀ c : CoordJ,∀ᵐ y∂W.map H,(∫ T,cis (T (comb U c))∂K y)=g c y)
    (hL : ∀ c : CoordJ,∀ᵐ y∂P.map H,(∫ T,cis (T (comb U c))∂L y)=g c y) :
    P=W.withDensity (fun T=>(P.map H).rnDeriv (W.map H) (H T)) := by
  have he := shared_conditional_chars hEq K L g hK hL
  exact density_of_shared_collar hH K hW (N20_0.given_kernel_congr hP he.symm) hEq.2

end IGBlueprint.Lib.N22_1
