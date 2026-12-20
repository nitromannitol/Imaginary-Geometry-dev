import IGBlueprint.Lib.N30_2EnergyTesting
import IGBlueprint.Lib.N30_2SubsquareL2
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! A compact-test representative of a completed energy vector agrees
almost everywhere with its local L² representative on interior
squares. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2EnergyLocalRep

open N30_2LocalEnergySpace N30_2PlanarSquare N30_2MultiplierRiesz N30_2EnergyTesting N30_2SubsquareL2 N30_2GridSelection N30_2BoundaryHilbertSchmidt

/-- The open interior of a mesh square. -/
def openSquare (a c l : ℝ) : Set ℂ :=
  Complex.equivRealProdCLM ⁻¹' (Ioo a (a+l) ×ˢ Ioo c (c+l))

/-- Interior square is open. -/
theorem isOpen_openSquare (a c l : ℝ) : IsOpen (openSquare a c l) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage Complex.equivRealProdCLM.continuous

/-- Interior square lies in the half-open mesh square. -/
theorem openSquare_subset_mesh (a c l : ℝ) : openSquare a c l ⊆ meshSquare a c l := by
  intro z hz
  exact ⟨Ioo_subset_Ioc_self hz.1,Ioo_subset_Ioc_self hz.2⟩

/-- Every compact set fits strictly inside a finite square, allowing
compact tests with support arbitrarily close to original holes. -/
theorem exists_interior_square {K : Set ℂ} (hK : IsCompact K) :
    ∃ a c l : ℝ, 0 < l ∧ K ⊆ openSquare a c l := by
  obtain ⟨a,c,l,hl,h⟩ := exists_containing_square hK
  refine ⟨a-1,c-1,l+2,by linarith,fun z hz => ?_⟩
  have hz' := h hz
  change (a < z.re ∧ z.re ≤ a+l) ∧ c < z.im ∧ z.im ≤ c+l at hz'
  change (a-1 < z.re ∧ z.re < a-1+(l+2)) ∧ c-1 < z.im ∧ z.im < c-1+(l+2)
  exact ⟨⟨by linarith [hz'.1.1],by linarith [hz'.1.2]⟩,by linarith [hz'.2.1],by linarith [hz'.2.2]⟩

/-- The compact test pairing written as an ordinary integral of the
completed local L² function in a containing square. -/
theorem inner_testVector_integral_square {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
    (hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (hχone : ∫ z, χ z = 1)
    (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (v : gradClosure U (zeroSpace U)) :
    ⟪testVector φ,v⟫ = ∫ z in meshSquare a c l, localSquareL2 U a c l v z * φ z := by
  rw [inner_testVector_square hUne hU hl χ hχK hχone φ hφK,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_memLp_square (asEnergyTest φ) a c l).coeFn_toLp] with z hz
  rw [show testSquareLin U a c l (asEnergyTest φ) z = φ z from hz]
  simp only [RCLike.inner_apply,conj_trivial]

/-- A function continuous on the ambient open domain can be multiplied
by any compactly supported test there in the ordinary Lebesgue integral. -/
theorem integrable_mul_test {U : TopologicalSpace.Opens ℂ} {q : ℂ → ℝ}
    (hq : ContinuousOn q U) (φ : TestOn U) : Integrable (fun z => q z * φ z) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport φ)
    (ContinuousOn.integrableOn_compact φ.hasCompactSupport.isCompact
      ((hq.mono φ.tsupport_subset).mul φ.continuous.continuousOn)) ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

/-- The actual local square representation equals any continuous
compact-test representative almost everywhere on the part of the
interior square in the domain. -/
theorem localSquare_ae_of_rep {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
    (hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (hχone : ∫ z, χ z = 1)
    {v : gradClosure U (zeroSpace U)} {q : ℂ → ℝ} (hq : ContinuousOn q U) (hr : EnergyRep v q) :
    ∀ᵐ z ∂volume, z ∈ (U : Set ℂ) ∩ openSquare a c l → localSquareL2 U a c l v z = q z := by
  let K := meshSquare a c l
  let O := (U : Set ℂ) ∩ openSquare a c l
  let V := localSquareL2 U a c l v
  have hO : IsOpen O := U.isOpen.inter (isOpen_openSquare _ _ _)
  have hOK : O ⊆ K := fun z hz => openSquare_subset_mesh _ _ _ hz.2
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (meshSquare_measure_ne_top _ _ _)⟩
  have hV : IntegrableOn (fun z => V z) K := (Lp.memLp V).integrable one_le_two
  have hloc : LocallyIntegrableOn (fun z => V z-q z) O :=
    (hV.locallyIntegrableOn.mono_set hOK).sub (hq.locallyIntegrableOn U.isOpen.measurableSet |>.mono_set inter_subset_left)
  have hz := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hgK hgO => by
    let φ : TestOn U := ⟨g,hg,hgK,hgO.trans inter_subset_left⟩
    have hgK' : tsupport g ⊆ K := hgO.trans hOK
    have hInt := inner_testVector_integral_square hUne hU hl χ hχK hχone φ hgK' v
    have heq : (∫ z in K, V z*g z) = ∫ z, q z*g z := hInt.symm.trans (hr φ)
    have hgMem : MemLp g 2 (volume.restrict K) := test_memLp_square (asEnergyTest φ) a c l
    have hvg : Integrable (fun z => V z*g z) := IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((Lp.memLp V).integrable_mul hgMem) (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hgK' hs)),mul_zero])
    have hqg : Integrable (fun z => q z*g z) := integrable_mul_test hq φ
    have hgV : Integrable (fun z => g z*V z) := by simpa only [mul_comm] using hvg
    have hgq : Integrable (fun z => g z*q z) := by simpa only [mul_comm] using hqg
    simp_rw [smul_eq_mul,mul_sub]
    rw [integral_sub hgV hgq]
    have heq' : ∫ z, V z*g z = ∫ z, q z*g z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (f := fun z => V z*g z)
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hgK' hs)),mul_zero])]
      exact heq
    rw [show (fun z => g z*V z) = (fun z => V z*g z) from funext (fun z => mul_comm _ _),
      show (fun z => g z*q z) = (fun z => q z*g z) from funext (fun z => mul_comm _ _), heq',sub_self])
  exact hz.mono fun z hz hzO => sub_eq_zero.1 (hz hzO)

end IGBlueprint.Lib.N30_2EnergyLocalRep
