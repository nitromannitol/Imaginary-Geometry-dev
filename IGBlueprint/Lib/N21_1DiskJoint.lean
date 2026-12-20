import IGBlueprint.Lib.N21_1DiskGaussGivenAll
import IGBlueprint.Lib.N21_1PairMarkovGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (PCode)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Radial}

/-- The joint radial field law constructed from the terminal stochastic
integral and independent Gaussian remainder, with the initial harmonic
mean restored. -/
def diskGaussJoint (a : CircleWord) (q C : ℝ) (P : Measure Ω) (X : Ω → Radial)
    (τ : Ω → ℝ≥0∞) (J : DiskTest → Ω → ℝ) : Measure DiskPair :=
  (P.prod gam).map fun p => (X p.1,diskGaussField a.data.length X τ J p+regular dWin (a.harmonic q C))

theorem measurable_diskGaussPair (a : CircleWord) (q C : ℝ) (hX : Measurable X)
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ)) :
    Measurable (fun p : Ω × (ℕ → ℝ) => (X p.1,diskGaussField a.data.length X τ J p+regular dWin (a.harmonic q C))) :=
  (hX.comp measurable_fst).prodMk ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp (measurable_diskGaussField hX hτ _ hJm))

/-- The constructed joint measure has exactly the required radial and
regular GFF marginals. -/
theorem diskGaussJoint_coupling [IsProbabilityMeasure P] (a : CircleWord) (q b C : ℝ) (hX : Measurable X)
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hL : P.map X=radial q (b/Real.sqrt q) a)
    (hG : (P.prod gam).map (diskGaussField a.data.length X τ J)=gffLaw dWin (fun _ => 0)) :
    Coupling (diskGaussJoint a q C P X τ J) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) := by
  unfold Coupling diskGaussJoint
  have hm := measurable_diskGaussPair a q C hX hτ hJm
  constructor
  · rw [Measure.map_map measurable_fst hm]
    change (P.prod gam).map (X ∘ Prod.fst)=_
    rw [← Measure.map_map hX measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,hL]
  · rw [Measure.map_map measurable_snd hm]
    change (P.prod gam).map ((fun h => h+regular dWin (a.harmonic q C)) ∘ diskGaussField a.data.length X τ J)=_
    rw [← Measure.map_map (IGBlueprint.Lib.N25_2.measurable_add_fld _) (measurable_diskGaussField hX hτ _ hJm),hG,
      diskGffLaw_eq_map_add (locallyIntegrable_diskHarmonic a q C)]

/-- The joint measure's absolute field has the exact prescribed
singular insertion and harmonic profile. -/
theorem diskGaussJoint_absolute [IsProbabilityMeasure P] (a : CircleWord) (q b C : ℝ) (hX : Measurable X)
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hL : P.map X=radial q (b/Real.sqrt q) a)
    (hG : (P.prod gam).map (diskGaussField a.data.length X τ J)=gffLaw dWin (fun _ => 0)) :
    GFF (diskGaussJoint a q C P X τ J) (fun p => a.absolute q b p.2) (a.harmonic q C+insertion (a.strength q) b) := by
  let ν := diskGaussJoint a q C P X τ J
  have hν := (diskGaussJoint_coupling a q b C hX hτ hJm hL hG).2
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (measurable_diskGaussPair a q C hX hτ hJm).aemeasurable).2 inferInstance
  have hm := locallyIntegrable_diskHarmonic a q C
  have h0 := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw diskWin_admissible hm
  have hreg : GFF ν Prod.snd (a.harmonic q C) := by
    refine (IGBlueprint.Lib.N25_2.gff_iff hm).2 ⟨inferInstance,measurable_snd,?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq h0 ((IGBlueprint.Lib.N25_2.measurable_sub_fld _).comp measurable_snd)
    rw [← Measure.map_map (IGBlueprint.Lib.N25_2.measurable_sub_fld _) measurable_snd]
    exact congrArg (Measure.map (fun h : DiskField => h-regular dWin (a.harmonic q C))) hν
  exact gff_absolute_of_regular hreg

/-- Each live ordered finite word has a genuine marginal coupling
obtained from the terminal stochastic integral, with all future
conditional-character inputs retained in the canonical experiment. -/
theorem exists_diskGaussJoint_live {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) :
    ∃ (P : Measure PCode) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)) (X : PCode → Radial)
      (J : DiskTest → PCode → ℝ),
      RadialSDE q (b/Real.sqrt q) a P F X codeNoise ∧
      P.map X=radial q (b/Real.sqrt q) a ∧ (∀ c,Continuous (X c).W ∧ ∀ i,Continuous ((X c).V i)) ∧
      (∀ φ,Measurable (J φ) ∧ MemLp (J φ) 2 P ∧ TendstoInMeasure P
        (predSum (stoppedProcess codeNoise (fun c => (X c).life)) (diskIntegrand a.data.length X φ)) atTop (J φ)) ∧
      ((P.prod gam).map (diskGaussField a.data.length X (fun c => (X c).life) J)=gffLaw dWin (fun _ => 0)) ∧
      (∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun c => (X c).life) J p (diskGen n)=
        diskGaussValues a.data.length X (fun c => (X c).life) J p n) ∧
      Coupling (diskGaussJoint a q C P X (fun c => (X c).life) J) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
      GFF (diskGaussJoint a q C P X (fun c => (X c).life) J) (fun p => a.absolute q b p.2)
        (a.harmonic q C+insertion (a.strength q) b) := by
  obtain ⟨P,hP,F,X,hs,hc,hL⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  letI : IsProbabilityMeasure P := hP
  have hτ : IsStoppingTime (filt F P) (fun c => (X c).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hτm := (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
  obtain ⟨J,hJ,hG,hEval⟩ := exists_diskGaussField hq ha hs hL hc continuous_codeNoise hτ
  exact ⟨P,F,X,J,hs,hL,hc,hJ,hG,hEval,diskGaussJoint_coupling a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG,
    diskGaussJoint_absolute a q b C hs.2.1 hτm (fun φ => (hJ φ).1) hL hG⟩

end IGBlueprint.Lib.N21_1Pair
