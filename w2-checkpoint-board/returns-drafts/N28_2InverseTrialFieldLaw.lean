import IGBlueprint.Lib.N28_2TrialInteriorField
import IGBlueprint.Lib.N27_5ProperFieldMove
import IGBlueprint.Lib.N21_2PullRestrict

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N25_2 N21_2

/-- The exact inverse record read of the retained normalized cap
has the same null sets as the proper physical field on every
buffered interior source observation. The field is reconstructed
before the actual fixed source helper kernel is evaluated. -/
theorem inverse_trial_field_equiv {U A B V W D C : Window}
    {m m' g : ℂ→ℝ}
    (hU : Greenian U) (hm : Harmonic (points U) m)
    (hD : Greenian D) (hm' : Harmonic (points D) m')
    (hAC : A≤C) (hCD : C≤D) (hBU : B≤U)
    (hA : (points A).Nonempty) (hB : (points B).Nonempty)
    (hVA : insideCompactly V A) (hWB : insideCompactly W B)
    {f : ℂ→ℂ} (hf : IsConformalBijection f B A) (hf' : IsConformalBijection f W V)
    (hg : Harmonic (points B) g)
    (T : Fld C→Fld W) (hT : Measurable T)
    (hRead : ∀ h,T h=pullAdd W f g h) :
    Equivalent (((gffLaw D m').map (restrictField C)).map T)
      ((gffLaw U m).map (restrictField W)) := by
  have hVA' : V≤A := subset_closure.trans hVA.2
  have hVC := hVA'.trans hAC
  have hWB' : W≤B := subset_closure.trans hWB.2
  have hgC : ContinuousOn g (points W) := (continuousOn_of_harmonic hg).mono hWB'
  have hDer (z : ℂ) (hz : z∈points W) : deriv f z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hf'.1 hf'.2.injOn hz
  -- Reexpress the local bijective pull on the exact image restriction.
  have hEq' : T∘(restrictField C : Fld D→Fld C)=fun h=>
      distPullback hf' (restrictField V h)+regular W g := by
    funext h
    rw [Function.comp_apply,hRead]
    have hLocal (u : Fld C) : pullAdd W f g u=pullAdd W f g (restrictField V u) := by
      rw [←N21_2.pullAdd_id_restrict hVC,N4_6FieldCompose.pullAdd_comp differentiableOn_id
        (injOn_id _) hVC continuousOn_const hf'.1 hf'.2.injOn hf'.2.mapsTo hgC]
      simp [Function.id_comp]
    rw [hLocal,N5_4.restrict_restrict hVC hCD,
      N27_5ProperFieldMove.pullAdd_eq_bij hf' hDer
        (hgC.locallyIntegrableOn W.isOpen.measurableSet)]
  rw [Measure.map_map hT (measurable_restrictField hCD),hEq']
  exact trial_interior_field_equiv hU hm hD hm' (hAC.trans hCD) hBU hA hB hVA hWB hf hf' hg

end IGBlueprint.Lib.N28_2
