import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N2_2Act5

/-! The actual protected Poisson factor at a spatial point is an
admissible adapted block-average integrand. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Green N2_2Adapt QuantumZipper InteractingSLE
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem protected_theta_measurable_clamp_of_stop
    (hstop : IsStoppingTime (filt F P) (fun ω => (σ ω : WithTop ℝ≥0)))
    (hGm : MeasurableSet[filt F P 0] G)
    (hC : SignedCoupling q w P F X B h) (z : ℂ) (t : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (filt F P t)) _
      (fun p => thetaZ P X σ G z p.2 (min p.1 (t:ℝ))) := by
  refine @measurable_uncurry_of_rightCont Ω (filt F P t) (fun u ω => thetaZ P X σ G z ω (min u (t:ℝ)))
    (fun u => ?_) (fun ω u => ?_)
  · let s := min u (t:ℝ)
    have hs : s ≤ (t:ℝ) := min_le_right _ _
    have hpk : Measurable[filt F P t] (fun ω => pkW (drvW X) (drvζ X) (goodSet P X) s (z,ω)) := (measurable_pkW_le (contOn_goodSet hC) (adaptedBefore_drv hC)
      (measurableSet_goodSet hC) hs).comp (by
        letI : MeasurableSpace Ω := filt F P t
        exact measurable_const.prodMk measurable_id)
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs
    have hcut : MeasurableSet[filt F P t] {ω | ENNReal.ofReal s < (σ ω : ℝ≥0∞)} := by
      have hm := (hstop.measurableSet_gt s.toNNReal)
      have hmeq : {ω | ENNReal.ofReal s < (σ ω : ℝ≥0∞)} =
          {ω | (s.toNNReal : WithTop ℝ≥0) < (σ ω : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_setOf_eq,WithTop.coe_lt_coe,ENNReal.ofReal,ENNReal.coe_lt_coe]
      rw [hmeq]
      exact (filt F P).mono hst _ hm
    exact Measurable.ite (((filt F P).mono (zero_le : (0:ℝ≥0) ≤ t) _ hGm).inter hcut)
      hpk measurable_const
  · have hrc (s : ℝ) : ContinuousWithinAt (fun v => thetaZ P X σ G z ω v) (Ici s) s := by
      by_cases hs : ω ∈ G ∧ ENNReal.ofReal s < (σ ω : ℝ≥0∞)
      · have hev : ∀ᶠ v in 𝓝[Ici s] s, ω ∈ G ∧ ENNReal.ofReal v < (σ ω : ℝ≥0∞) :=
          nhdsWithin_le_nhds ((ENNReal.continuous_ofReal.continuousAt.eventually_lt
            (continuousAt_const (y := (σ ω : ℝ≥0∞))) hs.2).mono fun v hv => ⟨hs.1,hv⟩)
        refine (rightCont_pkW (contOn_goodSet hC) (z,ω) s).congr_of_eventuallyEq
          (hev.mono fun v hv => by simp [thetaZ,hv]) (by simp [thetaZ,hs])
      · have h0 (v : ℝ) (hv : s ≤ v) : thetaZ P X σ G z ω v = 0 := by
          unfold thetaZ
          rw [if_neg fun h => hs ⟨h.1,(ENNReal.ofReal_le_ofReal hv).trans_lt h.2⟩]
        exact continuousWithinAt_const.congr (fun v hv => h0 v hv) (h0 s le_rfl)
    rcases lt_or_ge u (t:ℝ) with hu | hu
    · have hev : ∀ᶠ v in 𝓝[Ici u] u, v < (t:ℝ) :=
        nhdsWithin_le_nhds (eventually_lt_nhds hu)
      exact (hrc u).congr_of_eventuallyEq
        (hev.mono fun v hv => by simp only [min_eq_left hv.le]) (by simp only [min_eq_left hu.le])
    · exact (continuousWithinAt_const (b := thetaZ P X σ G z ω (t:ℝ))).congr
        (fun v hv => by simp only [min_eq_right (hu.trans hv)]) (by simp only [min_eq_right hu])

theorem protected_theta_measurable_clamp (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (z : ℂ) (t : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (filt F P t)) _
      (fun p => thetaZ P X σ G z p.2 (min p.1 (t:ℝ))) :=
  protected_theta_measurable_clamp_of_stop hp.stop hp.meas hC z t

theorem protected_theta_isIntegrand (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) {z : ℂ} (hz : z ∈ tsupport ψ) :
    IsIntegrand (filt F P) (thetaZ P X σ G z) ((2/δ)^2*(N.toNNReal:ℝ)) := by
  apply isIntegrand_of_bounded_slab (T := N.toNNReal) (div_nonneg zero_le_two hp.pos.le)
    (hp.abs_thetaZ_le hz) ?_ (protected_theta_measurable_clamp hp hC z)
  intro ω u hu
  unfold thetaZ
  rw [if_neg]
  intro h
  have hσN : σ ω ≤ N.toNNReal := NNReal.le_toNNReal_of_coe_le (hp.good ω h.1).2.2.2.1
  exact not_lt_of_ge (show (σ ω:ℝ) ≤ u from (NNReal.coe_le_coe.2 hσN).trans hu.le)
    ((max_lt_of_ofReal_lt h.2).trans_le' (le_max_left u 0))

end IGBlueprint.Lib.N4_1
