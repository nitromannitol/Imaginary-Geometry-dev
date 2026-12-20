import IGBlueprint.Lib.N3_2UnionMarks
import IGBlueprint.Lib.PathMeasurable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.Restart.RetAux79 InteractingSLE.Sec7.Lemma76F
open InteractingSLE.LocalSets InteractingSLE.Supp9B LQGMetric QuantumZipper
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The full holder's actual completed directed curve is measurable up to
null sets for the increasing retained histories, by recovering its entire
finite clock and then the canonical completed curve. -/
theorem completed_holder_measurable_retained {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x θ : ℝ} {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x θ P f L ζL)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤) (hProper : ∀ᵐ ω ∂P,IsProperCurve (L ω))
    (u₀ : ℂ→ℝ) (r : ℝ≥0) :
    Measurable[aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P]
      (fun ω=>completedTrace (L ω) ⊤) := by
  have ht (t : ℝ≥0) : Measurable[aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P] (fun ω=>L ω t) := by
    obtain ⟨n,hn⟩ := exists_nat_ge (t:ℝ)
    have htn : t≤(n:ℝ≥0) := by exact_mod_cast hn
    obtain ⟨Lc,hc,hm,_,_,ha,_,_⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ (capR n r)
    have hmeas : Measurable[(⨆ n : ℕ,retSigma76 P L R ζL ζR n r)] (fun ω=>Lc ω t) :=
      (measurable_capped_left_retSigma76 (η₂:=R) (ζ₂:=ζR) hc hm ha htn).mono (le_iSup (fun n : ℕ=>retSigma76 P L R ζL ζR n r) n) le_rfl
    apply WholeField.measurable_aeSigma_of_ae_eq' hmeas
    filter_upwards [ha,hTop] with ω hω htop
    rw [hω t,capTime_of_le]
    rw [htop,top_inf_eq]
    exact_mod_cast htn.trans (lt_capR_left n r).le
  let F : Ω→RawCurve := fun ω=>Classical.epsilon (fun p : RawCurve=>∀ t : unitInterval,p t=N5_2.ctFun (L ω) ⊤ t)
  have hF (t : unitInterval) : Measurable[aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P] (fun ω=>F ω t) := by
    have hct : Measurable[aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P] (fun ω=>N5_2.ctFun (L ω) ⊤ t) := by
      by_cases h : (t:ℝ)<1
      · have he : (fun ω=>N5_2.ctFun (L ω) ⊤ t)=(fun ω=>pt (L ω ((t:ℝ)/(1-(t:ℝ))).toNNReal)) := by
          funext ω; simp [N5_2.ctFun,h]
        rw [he]
        exact PathMeasurable.measurable_pt.comp (ht _)
      · have he : (fun ω=>N5_2.ctFun (L ω) ⊤ t)=(fun _ : Ω=>pole) := by
          funext ω; simp [N5_2.ctFun,h]
        rw [he]; exact measurable_const
    have ha : (fun ω=>F ω t)=ᵐ[P] fun ω=>N5_2.ctFun (L ω) ⊤ t := by
      filter_upwards [hProper] with ω hω
      exact N1_2.ofFun_spec (N5_2.continuousOn_ctFun ⟨hω.1.continuousOn,fun _=>N1_1.tendsto_pole_of_norm hω.2.2.2⟩) t
    have h := WholeField.measurable_aeSigma_of_ae_eq' hct ha
    exact h.mono (StagedEntrance.aeSigma_le_aeSigma (mΩ:=mΩ) (show aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P≤aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P from le_rfl)) le_rfl
  have hFm : Measurable[aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P] F := by
    letI : MeasurableSpace Ω := aeSigma (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) P
    exact ContinuousMap.measurable_iff_eval.2 hF
  exact CurveBorel.continuous_ofRaw.measurable.comp hFm

end IGBlueprint.Lib.N3_2
