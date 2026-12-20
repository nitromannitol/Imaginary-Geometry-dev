import IGBlueprint.Lib.N24_4Annulus
import QuantumZipper.Proofs.GFF.K3.DualExistence

/-! A test supported on the annulus sees only the gradient error against
a compact function that has vanished by the inner radius. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real

theorem annulus_error {U : Set ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ z ∉ U)
    {f g : ℂ → ℝ} (hf : f ∈ zeroSpace U) (hg : g ∈ zeroSpace univ)
    (hg' : ∀ z, a ≤ ‖z‖ → g z = 0)
    {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) (hp : ∀ z, 0 ≤ w z)
    (hs : Function.support w ⊆ ann 0 a b) :
    |∫ z, f z ∂(volume.withDensity fun z => ENNReal.ofReal (w z))| ≤
      (Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) *
        ‖gradFeat univ f - gradFeat univ g‖ := by
  let V := ground_space univ
  have hf' : f ∈ zeroSpace univ := ⟨hf.1,hf.2.1,subset_univ _⟩
  have hn := V.smul_mem (-1) g hg
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul,sub_eq_add_neg]
  have hfg : f - g ∈ zeroSpace univ := hsub.symm ▸ V.add_mem f hf' _ hn
  have he : gradFeat univ (f-g) = gradFeat univ f - gradFeat univ g := by
    rw [hsub,gradFeat_add V hf' hn,gradFeat_smul V (-1) hg,neg_one_smul,sub_eq_add_neg]
  have hzero : ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ (f-g) z = 0 := by
    intro r hr
    obtain ⟨z,hz₁,hz₂⟩ := hz r hr
    have hfz : f z = 0 := not_not.mp fun h =>
      hz₂ (hf.2.2 (subset_tsupport f (show z ∈ Function.support f from h)))
    exact ⟨z,hz₁,by rw [Pi.sub_apply,hfz,hg' z (hz₁.symm ▸ hr.1),sub_zero]⟩
  have h := annulus_integral ha hb hfg hzero (compact_mem hw hk) hs
  rw [he] at h
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  suffices (fun z => (ENNReal.ofReal (w z)).toReal • f z) = (fun z => (f-g) z * w z) by
    rw [this]
    exact h
  funext z
  rw [ENNReal.toReal_ofReal (hp z),smul_eq_mul,Pi.sub_apply]
  by_cases h : w z = 0
  · simp [h]
  have ha' := (hs (show z ∈ Function.support w from h)).1
  rw [sub_zero] at ha'
  rw [hg' z ha',sub_zero,mul_comm]

theorem admissible_bound {U : Set ℂ} {ν : Measure ℂ} (hν : IsGoodMeas ν)
    {C : ℝ} (hb : ∀ f ∈ zeroSpace U, |∫ z, f z ∂ν| ≤ C * ‖gradFeat univ f‖) :
    IsAdmissibleDual univ (zeroSpace U) ν := by
  obtain ⟨hν,K,hK,hKν⟩ := hν
  refine ⟨hν,⟨K,hK,by simp,hKν⟩,lt_of_le_of_lt (b := ENNReal.ofReal (C^2)) ?_
    ENNReal.ofReal_lt_top⟩
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ((div_le_iff₀ hf.2).2 ?_)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hb f hf.1) 2
  rw [sq_abs,mul_pow,norm_gradFeat_sq ((ground_space U).smooth _ hf.1)
    ((ground_space U).energy _ hf.1)] at hh
  exact hh

end IGBlueprint.Lib.N24_4
