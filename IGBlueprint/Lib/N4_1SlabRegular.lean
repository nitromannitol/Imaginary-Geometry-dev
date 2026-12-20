import IGBlueprint.Lib.N4_1SlabChange

/-! Continuity of the Brownian drift on a compact reflected slab.
Only the remote term needs an extra continuity hypothesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem force_regular (i : ι) :
    ContinuousOn (fun u => driverCorrection (p.f u) (p.w u) (p.v u i)) (Icc 0 (T : ℝ)) := by
  have hv := (p.ac i).continuousOn
  rw [uIcc_of_le T.coe_nonneg] at hv
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun u : Icc (0 : ℝ) T × ℂ => ((u.1 : ℝ),u.2))
      (univ ×ˢ p.O) (Icc 0 (T : ℝ) ×ˢ p.O) := fun u h => ⟨u.1.property,h.2⟩
  refine continuous_correction (X := Icc (0 : ℝ) T) (f := fun u : Icc (0 : ℝ) T => p.f u)
    (w := fun u : Icc (0 : ℝ) T => (p.w u : ℂ))
    (v := fun u : Icc (0 : ℝ) T => (p.v u i : ℂ)) p.opened p.convex
    (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp p.cont))
    (Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hv))
    (fun u => p.driver_mem _ u.property) (fun u => p.interior _ (p.forces i u.property))
    (fun u => p.hol _ u.property) (fun u => p.inj _ u.property) ?_
    (p.first.comp hc.continuousOn hm) (p.second.comp hc.continuousOn hm)
  intro u
  rw [p.slope _ u.property]
  exact Complex.ofReal_ne_zero.mpr (p.positive _ u.property).ne'

theorem correction_cont [Fintype ι] (q : ℝ) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc 0 (T : ℝ))) :
    ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)) := by
  have hw := continuousOn_id.prodMk (Complex.continuous_ofReal.comp_continuousOn p.cont)
  have hm : MapsTo (fun t => (t,(p.w t : ℂ))) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ) ×ˢ p.O) :=
    fun t ht => ⟨ht,p.driver_mem t ht⟩
  have ha (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : deriv (p.f t) (p.w t) ≠ 0 := by
    rw [p.slope _ ht]
    exact Complex.ofReal_ne_zero.mpr (p.positive _ ht).ne'
  have hs : ContinuousOn (fun t => ∑ i, (b i : ℂ) *
      driverCorrection (p.f t) (p.w t) (p.v t i)) (Icc 0 (T : ℝ)) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (p.force_regular i)
  exact (Complex.continuous_re.comp_continuousOn
    ((((continuousOn_const.mul (p.second.comp hw hm)).div (p.first.comp hw hm) ha).sub hs).add
      (Complex.continuous_ofReal.comp_continuousOn hR))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
