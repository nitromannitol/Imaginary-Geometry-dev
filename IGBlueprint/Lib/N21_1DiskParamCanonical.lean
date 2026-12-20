import IGBlueprint.Lib.N21_1ParamLawGraph
import IGBlueprint.Lib.N21_1DiskJoint

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open LQGMetric

/-- Every ordered word can be realized on the Borel experiment space,
including the initially killed words. -/
theorem exists_radialExperiment_all {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∃ Q : ProbabilityMeasure RadialExperimentCode,ExperimentLaw q μ a Q := by
  obtain ⟨ν,hν⟩ := exists_radialLaw_all hq ha
  obtain ⟨e,F,X,B,hs,hLaw⟩ := hν
  letI : IsProbabilityMeasure e.law := hs.1
  obtain ⟨B',hm,hc,h0,hB',he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
  have hB := filteredBrownian_hull_version hs.2.2.1 hB' hm he
  have hsol : ∀ᵐ ω ∂e.law,(X ω).solves q μ a (B' · ω) := by
    filter_upwards [hs.2.2.2.2,he] with ω hw hEq
    rw [show (B' · ω)=(B · ω) from funext hEq]
    exact hw
  have hs' : RadialSDE q μ a e.law (IGBlueprint.Lib.RMk.hullFilt F e.law) X B' :=
    ⟨hs.1,hs.2.1,hB,fun t => (hs.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl,hsol⟩
  obtain ⟨Q,hQ,_⟩ := experimentLaw_of_SDE hs' hc
  exact ⟨Q,hQ⟩

/-- Exact canonical experiment SDE for the decoded path. -/
theorem ExperimentLaw.radialSDE {q μ : ℝ} {a : CircleWord} {Q : Measure RadialExperimentCode}
    [IsProbabilityMeasure Q] (h : ExperimentLaw q μ a Q) :
    RadialSDE q μ a Q experimentFiltration (decodeRadial ∘ Prod.snd) experimentBrownian := by
  refine ⟨inferInstance,measurable_decodeRadial.comp measurable_snd,h.filteredBrownian,adapted_experimentRadial,?_⟩
  exact (measure_eq_zero_iff_ae_notMem.1 h.1).mono fun p hp => codeSolves_iff.1 (not_not.1 hp)

/-- All ordered words admit the canonical jointly Gaussian field construction. -/
theorem exists_diskExperimentJoint {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∃ (Q : ProbabilityMeasure RadialExperimentCode) (J : DiskTest → RadialExperimentCode → ℝ),
      ExperimentLaw q (b/Real.sqrt q) a Q ∧
      (let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
       let τ := Radial.life ∘ X
       (Q : Measure RadialExperimentCode).map X=radial q (b/Real.sqrt q) a ∧
       (∀ φ,Measurable (J φ) ∧ MemLp (J φ) 2 Q ∧ TendstoInMeasure Q
          (predSum (stoppedProcess experimentBrownian τ) (diskIntegrand a.data.length X φ)) atTop (J φ)) ∧
       ((Q : Measure RadialExperimentCode).prod gam).map (diskGaussField a.data.length X τ J)=gffLaw dWin (fun _ => 0) ∧
       Coupling (diskGaussJoint a q C Q X τ J) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
       GFF (diskGaussJoint a q C Q X τ J) (fun p => a.absolute q b p.2)
         (a.harmonic q C+insertion (a.strength q) b)) := by
  obtain ⟨Q,hQ⟩ := exists_radialExperiment_all (μ := b/Real.sqrt q) hq ha
  let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
  have hs := hQ.radialSDE
  have hL : (Q : Measure RadialExperimentCode).map X=radial q (b/Real.sqrt q) a :=
    radialLaw_unique hq hQ.radialLaw (Classical.epsilon_spec (exists_radialLaw_all hq ha))
  have hτ : IsStoppingTime (filt experimentFiltration Q) (Radial.life ∘ X) :=
    fun t => Ito.le_usualAugmentation experimentFiltration Q t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hτm := IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1
  obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hq ha hs hL (fun p => decodeRadial_continuous p.2)
    (fun p => continuous_decodeAngle p.1) hτ
  exact ⟨Q,J,hQ,hL,hJ,hG,diskGaussJoint_coupling a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG,
    diskGaussJoint_absolute a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG⟩

end IGBlueprint.Lib.N21_1Pair
