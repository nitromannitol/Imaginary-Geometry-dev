import IGBlueprint.Lib.N4_1RestartMeans
import IGBlueprint.Lib.N2_2Act4

/-! At a protected point the actual coupling mean is the restarted word
mean at its centered forward image, with the Loewner winding term. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal Real
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N15_1M
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word}
  {X : Ω → Stage}

theorem protected_restart_uExt (ω : Ω) (t : ℝ≥0)
    (hw : ((X ω).reword w t).ordered)
    (hL : ∀ i, drvL w X i t ω ≤ drvW X t ω)
    (hR : ∀ i, drvW X t ω ≤ drvR w X i t ω)
    {z : ℂ} (hz : z ∈ H) :
    uExt q w X ω t z = ((X ω).reword w t).mean q z := by
  let l := fun i => drvL w X i t ω - drvW X t ω
  let r := fun i => drvR w X i t ω - drvW X t ω
  obtain ⟨u,-,hu⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData q w.ρL w.ρR l r
  have h1 := hu _ (uExt_spec q w X ω t)
  have h2 := hu _ (Impl.isBoundedHarmonicExtension_forceExt q (Ito.weightWord w.ρL w.ρR) l r)
  rw [h1 hz,← h2 hz,mean_expansion _ q hw hz]
  change lam q * (-1 + 2 * Impl.jumpExt 0 z -
      (∑ i, w.ρL i * (1 - Impl.jumpExt (min 0 (l i)) z)) +
      (∑ i, w.ρR i * Impl.jumpExt (max 0 (r i)) z)) = _
  have hl : ∀ i, l i ≤ 0 := fun i => sub_nonpos.2 (hL i)
  have hr : ∀ i, 0 ≤ r i := fun i => sub_nonneg.2 (hR i)
  simp only [Impl.jumpExt_eq,fun i => min_eq_right (hl i),
    fun i => max_eq_right (hr i),ofReal_zero,sub_zero,sub_sub_cancel]
  have hleft : (∑ i, ((X ω).reword w t).ρL i *
      (arg (z-((X ω).reword w t).xL i)/π)) =
      (∑ i,w.ρL i * (arg (z-(l i:ℂ))/π)) := by
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact congrArg (fun x : ℝ => x/π) (restart_left_sum (X ω) w t z)
  have hright : (∑ i, ((X ω).reword w t).ρR i *
      (1-arg (z-((X ω).reword w t).xR i)/π)) =
      (∑ i,w.ρR i * (1-arg (z-(r i:ℂ))/π)) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    simp_rw [show ∀ x : ℝ, 1-x/π = (π-x)/π from fun x => by field_simp]
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact congrArg (fun x : ℝ => x/π) (restart_right_sum (X ω) w t z)
  rw [hleft,hright]
  ring

theorem protected_restart_mean (ω : Ω) (t : ℝ≥0)
    (hw : ((X ω).reword w t).ordered)
    (hL : ∀ i, drvL w X i t ω ≤ drvW X t ω)
    (hR : ∀ i, drvW X t ω ≤ drvR w X i t ω)
    {z : ℂ} (hz : fwdMap (fun s : ℝ => drvW X s.toNNReal ω) t z ∈ H) :
    couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) t (uExt q w X ω t) z =
      ((X ω).reword w t).mean q (fwdMap (fun s : ℝ => drvW X s.toNNReal ω) t z) -
        chi q * (logDerivFwd (fun s : ℝ => drvW X s.toNNReal ω) t z).im := by
  unfold couplingMean
  rw [protected_restart_uExt ω t hw hL hR hz]

end IGBlueprint.Lib.N4_1
