import IGBlueprint.Lib.N3_2ActualFree
import IGBlueprint.Lib.N15_1Same
import IGBlueprint.Lib.AeFactor
import InteractingSLE.Spec.Sec6.CondMeanStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Classical
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A full proper chord is reconstructed Borel-measurably from its
countable physical-time history, on a common code valid for every path. -/
theorem exists_full_history_curve_reader : ∃ G : (ℚ≥0→ℂ)→Curve,Measurable G ∧
    ∀ (R : ℝ≥0→ℂ) (hR : IsProperCurve R),G (Sec6.pathCoord R)=completedTrace R ⊤ := by
  let π : RawCurve→(ℚ≥0→ℂ) := fun p q=>value (p (N15_1.tauI (q:ℝ≥0)))
  let E : Set RawCurve := {p | p 1=pole ∧ ∀ q : ℚ≥0,p (N15_1.tauI (q:ℝ≥0))≠pole}
  have hπ : Measurable π := measurable_pi_iff.2 fun q=>N1_1.measurable_value.comp (ContinuousMap.measurable_eval _)
  have hEm : MeasurableSet E := by
    have h0 := (ContinuousMap.measurable_eval (1:unitInterval) (measurableSet_singleton pole))
    have h1 := MeasurableSet.iInter fun q : ℚ≥0=>(ContinuousMap.measurable_eval (N15_1.tauI (q:ℝ≥0)) (measurableSet_singleton pole)).compl
    convert h0.inter h1 using 1
    ext p; simp [E]
  have hτ : Continuous N15_1.tauI := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val) (fun r=>by linarith [r.2])
  have hinj : InjOn π E := by
    intro p hp q hq he
    have hrat (r : ℚ≥0) : p (N15_1.tauI (r:ℝ≥0))=q (N15_1.tauI (r:ℝ≥0)) := by
      have h := congrFun he r
      change value (p (N15_1.tauI (r:ℝ≥0)))=value (q (N15_1.tauI (r:ℝ≥0))) at h
      exact (N17_2Chart.pt_value (hp.2 r)).symm.trans ((congrArg pt h).trans (N17_2Chart.pt_value (hq.2 r)))
    let P : ℝ→Sph := fun r=>p (N15_1.tauI r.toNNReal)
    let Q : ℝ→Sph := fun r=>q (N15_1.tauI r.toNNReal)
    have hPc : Continuous P := p.continuous.comp (hτ.comp continuous_real_toNNReal)
    have hQc : Continuous Q := q.continuous.comp (hτ.comp continuous_real_toNNReal)
    have hall (r : ℝ) : P r=Q r := by
      have hd : DenseRange (fun a : ℚ=>(a:ℝ)) := Rat.denseRange_cast
      refine hd.induction_on (p:=fun r=>P r=Q r) r (isClosed_eq hPc hQc) ?_
      intro a
      by_cases ha : 0≤a
      · let b : ℚ≥0 := ⟨a,ha⟩
        have hcast : (a:ℝ).toNNReal=(b:ℝ≥0) := by
          apply Subtype.ext
          change ((a:ℝ).toNNReal:ℝ)=((b:ℝ≥0):ℝ)
          calc ((a:ℝ).toNNReal:ℝ) = (a:ℝ) := Real.coe_toNNReal _ (by exact_mod_cast ha)
            _ = ((b:ℝ≥0):ℝ) := rfl
        simpa [P,Q,hcast] using hrat b
      · have h0 : (a:ℝ).toNNReal=0 := Real.toNNReal_of_nonpos (by exact_mod_cast le_of_not_ge ha)
        simpa [P,Q,h0] using hrat 0
    ext t
    by_cases ht : (t:ℝ)<1
    · have hs : 0≤(t:ℝ)/(1-(t:ℝ)) := div_nonneg t.2.1 (by linarith)
      have heq : N15_1.tauI ((t:ℝ)/(1-(t:ℝ))).toNNReal=t := by
        apply Subtype.ext
        change (↑(((t:ℝ)/(1-(t:ℝ))).toNNReal):ℝ)/(1+↑(((t:ℝ)/(1-(t:ℝ))).toNNReal))=(t:ℝ)
        rw [Real.coe_toNNReal _ hs]
        field_simp [show 1-(t:ℝ)≠0 by linarith]
        ring
      simpa [P,Q,heq] using hall ((t:ℝ)/(1-(t:ℝ)))
    · have ht1 : t=1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
      rw [ht1,hp.1,hq.1]
  let ψ : (ℚ≥0→ℂ)→Curve := fun c=>Curve.ofRaw (Classical.epsilon (fun p : RawCurve=>p∈E ∧ π p=c))
  obtain ⟨G,hG,hGe⟩ := AeFactor.exists_factor (ψ:=ψ) hπ CurveBorel.continuous_ofRaw.measurable hEm (by
    intro p hp
    have h := Classical.epsilon_spec (p:=fun q : RawCurve=>q∈E ∧ π q=π p) ⟨p,hp,rfl⟩
    exact congrArg Curve.ofRaw (hinj hp h.1 h.2.symm))
  refine ⟨G,hG,?_⟩
  intro R hR
  let p := N15_1.chordRaw hR
  have h : p∈E := ⟨N15_1.chordRaw_one hR,fun q=>by rw [N15_1.chordRaw_tau hR]; exact OnePoint.coe_ne_infty _⟩
  have he : π p=Sec6.pathCoord R := by
    funext q
    change value (N15_1.chordRaw hR (N15_1.tauI (q:ℝ≥0)))=R q
    rw [N15_1.chordRaw_tau hR]; rfl
  rw [←he,←hGe p h]
  exact (completedTrace_eq_properChord hR).symm

end IGBlueprint.Lib.N3_2
