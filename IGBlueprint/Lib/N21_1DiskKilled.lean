import IGBlueprint.Lib.N21_1DiskMean
import IGBlueprint.Lib.N21_1PairKilled
import IGBlueprint.Lib.N25_2Markov
import QuantumZipper.Proofs.GFF.K3.GreenLower3

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric InteractingSLE.GFF

/-- The disk field insertion is locally integrable, including its
logarithmic singularity at the target. -/
theorem locallyIntegrable_diskInsertion (α b : ℝ) : LocallyIntegrableOn (insertion α b) (points dWin) := by
  have harg : LocallyIntegrableOn Complex.arg (points dWin) :=
    (locallyIntegrableOn_const Real.pi).mono Complex.measurable_arg.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs,abs_of_pos Real.pi_pos] using Complex.abs_arg_le_pi z)
  have hlog := QuantumZipper.K3.locallyIntegrable_log_norm.locallyIntegrableOn (points dWin)
  exact (harg.smul α).add (hlog.smul b)

theorem points_diskWin : points dWin=D := by simp [points,dWin,win,RadGen.isOpen_D.interior_eq]

theorem diskWin_admissible : ZBAdmissible dWin := by
  apply zbAdmissible_of_isBounded
  change Bornology.IsBounded (points dWin)
  rw [points_diskWin]
  exact Metric.isBounded_ball

theorem locallyIntegrable_diskHarmonic (a : CircleWord) (q C : ℝ) :
    LocallyIntegrableOn (a.harmonic q C) (points dWin) := by
  rw [points_diskWin]
  exact (IGBlueprint.Lib.N21_1.harmonic_harmonic a q C).continuousOn.locallyIntegrableOn RadGen.isOpen_D.measurableSet

/-- Adding the specified singular insertion gives the absolute field
with its exact mean on the whole disk. -/
theorem gff_absolute_of_regular {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DiskField}
    {a : CircleWord} {q b C : ℝ} (hG : GFF P h (a.harmonic q C)) :
    GFF P (fun ω => a.absolute q b (h ω)) (a.harmonic q C+insertion (a.strength q) b) := by
  have hm := locallyIntegrable_diskHarmonic a q C
  have hi := locallyIntegrable_diskInsertion (a.strength q) b
  have he : (fun z => insertion (a.strength q) b (z-0))=insertion (a.strength q) b := by simp
  simp only [CircleWord.absolute,addSing,he]
  refine ⟨hG.1,(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hG.2.1,?_⟩
  have heq : (fun (φ : DiskTest) ω => (h ω+regular dWin (insertion (a.strength q) b)) φ-
      ∫ z,(a.harmonic q C+insertion (a.strength q) b) z*φ z)=
      fun (φ : DiskTest) ω => h ω φ-∫ z,a.harmonic q C z*φ z := by
    funext φ ω
    have hmi : Integrable (fun z => a.harmonic q C z*φ z) := by
      simpa only [smul_eq_mul,mul_comm] using φ.integrable_smul hm
    have hii : Integrable (fun z => insertion (a.strength q) b z*φ z) := by
      simpa only [smul_eq_mul,mul_comm] using φ.integrable_smul hi
    rw [show (h ω+regular dWin (insertion (a.strength q) b)) φ=h ω φ+regular dWin (insertion (a.strength q) b) φ from rfl,
      IGBlueprint.Lib.N25_2.regular_apply hi]
    simp only [Pi.add_apply,add_mul,integral_add hmi hii]
    ring
  rw [heq]
  exact hG.2.2

/-- The joint law of a word killed at its initial cut has a fixed
radial coordinate and the actual regular disk Gaussian field. -/
def killedDiskFiber (a : CircleWord) (q C : ℝ) : Measure DiskPair :=
  (gffLaw dWin (a.harmonic q C)).map (fun h => (killedRadial a,h))

theorem killedDiskFiber_coupling {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : a.killed) :
    Coupling (killedDiskFiber a q C) (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) := by
  haveI := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible (locallyIntegrable_diskHarmonic a q C)
  unfold killedDiskFiber Coupling
  have hf : Measurable (fun h : DiskField => (killedRadial a,h)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_fst hf,Measure.map_map measurable_snd hf]
  constructor
  · rw [radial_eq_dirac_of_killed hq ha hk]
    simp [Function.comp_def,Measure.map_const]
  · exact Measure.map_id

theorem killedDiskFiber_absolute (a : CircleWord) (q b C : ℝ) :
    GFF (killedDiskFiber a q C) (fun x => a.absolute q b x.2) (a.harmonic q C+insertion (a.strength q) b) := by
  let ν := gffLaw dWin (a.harmonic q C)
  have hm := locallyIntegrable_diskHarmonic a q C
  have hG := IGBlueprint.Lib.N25_2.gff_gffLaw diskWin_admissible hm
  letI : IsProbabilityMeasure ν := hG.1
  have hf : Measurable (fun h : DiskField => (killedRadial a,h)) := measurable_const.prodMk measurable_id
  haveI : IsProbabilityMeasure (killedDiskFiber a q C) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hg' : GFF (killedDiskFiber a q C) Prod.snd (a.harmonic q C) := by
    refine (IGBlueprint.Lib.N25_2.gff_iff hm).2 ⟨inferInstance,measurable_snd,?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq ((IGBlueprint.Lib.N25_2.gff_iff hm).1 hG).2.2
      ((IGBlueprint.Lib.N25_2.measurable_sub_fld _).comp measurable_snd)
    unfold killedDiskFiber
    rw [Measure.map_map ((IGBlueprint.Lib.N25_2.measurable_sub_fld _).comp measurable_snd) hf]
    rfl
  exact gff_absolute_of_regular hg'

/-- Every fixed initially killed word supplies the actual coupling,
absolute field and simultaneous stopped-field clauses of 21.1. Its
live restriction is zero for each record stop, for any continuation
kernel family. -/
theorem killedDiskFiber_stops {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) (hk : a.killed)
    (L : CircleWord → Measure DiskPair) :
    let P := killedDiskFiber a q C
    let μ := b/Real.sqrt q
    ∃ M : Radial → ℝ≥0 → DiskField,
      (∀ᵐ r ∂radial q μ a,r.sealedMeans a q b C (M r)) ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q μ a) Radial.past τ →
        let ν := P.restrict {x | (τ x.1:ℝ≥0∞)<x.1.life}
        let H := fun x : DiskPair => x.1.record a (τ x.1)
        let A := fun x : DiskPair => x.1.residual (τ x.1)
        let m := fun x : DiskPair => M x.1 (τ x.1)
        GreenGiven ν (readSigma ν H) Prod.snd m A ∧
        FieldMartAt ν (fun t x => x.1.innovation a q b t) (fun x => τ x.1) (fun x => x.1.poisson) (a.harmonic q C) A m ∧
        Given ν H (fun x => (x.1.rest (τ x.1),x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)) (fun z => L z.2.2) := by
  let P := killedDiskFiber a q C
  let μ := b/Real.sqrt q
  have hzero : ∀ᵐ r ∂radial q μ a,r.life=0 :=
    (radial_clauses_killed hq (μ := μ) ha hk).2.2.2.mono fun r hr => hr.2.2 hk
  refine ⟨fun _ _ => regular dWin (a.harmonic q C),hzero.mono (fun r hr t ht => ?_),?_⟩
  · rw [hr] at ht
    exact (not_lt_of_ge zero_le ht).elim
  intro τ hτ
  have hP := killedDiskFiber_coupling (b := b) (C := C) hq ha hk
  have hE : P {x | x.1.life≠0}=0 := by
    have hm : MeasurableSet {r : Radial | r.life≠0} := (IGBlueprint.Lib.OneUnique.measurable_life (measurableSet_singleton 0)).compl
    change P (Prod.fst ⁻¹' {r : Radial | r.life≠0})=0
    rw [← Measure.map_apply measurable_fst hm,hP.1]
    exact ae_iff.1 hzero
  have hν : P.restrict {x | (τ x.1:ℝ≥0∞)<x.1.life}=0 := Measure.restrict_eq_zero.2
    (measure_mono_null (t := {x : DiskPair | x.1.life≠0}) (by
      intro x hx he
      change (τ x.1:ℝ≥0∞)<x.1.life at hx
      change x.1.life=0 at he
      rw [he] at hx
      exact not_lt_of_ge zero_le hx) hE)
  rw [hν]
  refine ⟨?_,⟨fun φ => ?_,by simp⟩,?_⟩
  · unfold GreenGiven
    refine ⟨aemeasurable_zero_measure,fun B _ => ?_,fun φ => ?_⟩
    · exact ⟨∅,@MeasurableSet.empty _ (readSigma (0 : Measure DiskPair) (fun x => x.1.record a (τ x.1))),by simp⟩
    · rw [Filter.EventuallyEq,ae_zero]
      exact Filter.eventually_bot
  · intro ε hε
    simp
  · unfold Given
    rw [Measure.map_zero]
    exact ⟨aemeasurable_zero_measure,aemeasurable_zero_measure,aemeasurable_zero_measure,by simp,by simp⟩

end IGBlueprint.Lib.N21_1Pair
