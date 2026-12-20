import IGBlueprint.Lib.N4_1AmbientCutIntegrand
import IGBlueprint.Lib.N4_1AmbientIntegralCut
import IGBlueprint.Lib.N4_1AmbientCoefficientClip

/-! A localized actual discrepancy integral agrees with its full bounded
clip on a restricted measure. The final grid cell is controlled by
cutting both coefficients at the protection time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P ν : Measure Ω}
    [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {ρ : Ω → ℝ≥0}

theorem ambient_protected_clip_transfer (hν : ν≤P)
    (hρ : IsStoppingTime F (fun ω => (ρ ω:WithTop ℝ≥0)))
    (hX : IsSqMart F P X (clockA (fun ω => (ρ ω:ℝ≥0∞))))
    {g h : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand F g K)
    (hgm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ))))
    (he : ∀ᵐ ω ∂ν, ∀ᵐ u ∂volume.restrict (Ioi 0),
      (if u≤(ρ ω:ℝ) then g ω u else 0)=h ω u)
    {J : Ω → ℝ} (hJ : TendstoInMeasure ν (predSum X h) atTop J) :
    TendstoInMeasure ν (predSum X g) atTop J := by
  let q (ω : Ω) (u : ℝ) := if u≤(ρ ω:ℝ) then g ω u else 0
  have hq := ambient_isIntegrand_stop_cut hρ hg hgm
  obtain ⟨A,hA,hAL,hAp⟩ := hX.exists_limit_predSum hρ.measurable' hg
  obtain ⟨B,hB,hBL,hBp⟩ := hX.exists_limit_predSum hρ.measurable' hq
  have hAB := ambient_integral_congr_below hX hρ.measurable' hg hq hAp hBp (ae_of_all _ fun ω => by
    apply ae_restrict_of_forall_mem ((measurableSet_below _ _).inter measurableSet_Ioi)
    intro u hu
    have hh := (ENNReal.ofReal_lt_iff_lt_toReal hu.2.le ENNReal.coe_ne_top).1 hu.1
    exact (if_pos hh.le).symm)
  have hJ' : TendstoInMeasure ν (predSum X q) atTop J := by
    refine hJ.congr_left fun n => ?_
    filter_upwards [he] with ω hω
    exact (ambient_predSum_congr_ae_time (g:=q) (h:=h) ω hω n).symm
  have hB' := ambient_tendstoInMeasure_of_le hν hBp
  have hBJ := tendstoInMeasure_ae_unique hB' hJ'
  have hAB' : A =ᵐ[ν] B := (Measure.absolutelyContinuous_of_le hν).ae_le hAB
  exact (ambient_tendstoInMeasure_of_le hν hAp).congr_right (hAB'.trans hBJ)

end IGBlueprint.Lib.N4_1
