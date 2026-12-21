import IGBlueprint.Lib.N27_5CoverEvent
import IGBlueprint.Lib.N27_5RecruitmentProbability
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N1_2Restart
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! The countable compact-exit recruitment integral. Each input field
is read in a fixed centered window at a variable seed, and the sampled
geometric curve is translated back to the actual physical position
before testing the given directed subarc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5RecruitmentRead
open N27_5CoverEvent N27_5RecruitmentProbability CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

/-- Varying translation of the physical sphere is jointly Borel,
including the cemetery point at infinity. -/
theorem measurable_translate : Measurable (fun p : ℂ×Sph=>translate p.1 p.2) := by
  have hc (z : Sph) : Continuous (fun x : ℂ=>translate x z) := by
    induction z using OnePoint.rec with
    | infty => exact continuous_const
    | coe z => exact OnePoint.continuous_coe.comp (continuous_const.add continuous_id)
  exact measurable_uncurry_of_continuous_of_measurable hc
    (fun x=>(N5_2.continuous_translate x).measurable)

def translatedRaw (p : ℂ×Curve) : RawCurve :=
  ⟨fun u=>translate p.1 (p.2.rep u),(N5_2.continuous_translate _).comp p.2.rep.continuous⟩

theorem measurable_translatedRaw : Measurable translatedRaw := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact measurable_translate.comp (measurable_fst.prodMk
    ((ContinuousMap.measurable_eval u).comp (CurveRepMeasurable.measurable_rep.comp measurable_snd)))

def translated (p : ℂ×Curve) : Curve := Curve.ofRaw (translatedRaw p)

theorem measurable_translated : Measurable translated :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_translatedRaw

theorem translated_eq (z : ℂ) (c : Curve) : translated (z,c)=c.map (translate z) := by
  symm
  unfold Curve.map translated
  apply N1_2.ofFun_eq_ofRaw
  intro u
  change translate z (c.rep u)=translate z (c.run u)
  rw [N1_2.run_eq_rep]

variable {F : Type} [MeasurableSpace F]
  {X : ℕ→Type} [∀ i,MeasurableSpace (X i)]

/-- A fixed kernel at each index reads the actual centered local field,
with zero contribution outside its strict-containment eligibility. -/
def seedProbability (K : ∀ i,Kernel (X i) Curve) (read : ∀ i,F×ℂ→X i)
    (eligible : ℕ→Set (F×ℂ)) (i : ℕ) (p : (F×Curve)×ℂ) : ℝ≥0∞ :=
  if (p.1.1,p.2)∈eligible i then
    K i (read i (p.1.1,p.2)) {c | Covers (translated (p.2,c),p.1.2)}
  else 0

theorem measurable_seedProbability (K : ∀ i,Kernel (X i) Curve) [∀ i,IsMarkovKernel (K i)]
    (read : ∀ i,F×ℂ→X i) (hr : ∀ i,Measurable (read i))
    (eligible : ℕ→Set (F×ℂ)) (he : ∀ i,MeasurableSet (eligible i)) (i : ℕ) :
    Measurable (seedProbability K read eligible i) := by
  let E : ((F×Curve)×ℂ)×Curve→Curve×Curve := fun p=>(translated (p.1.2,p.2),p.1.1.2)
  have hE : Measurable E := (measurable_translated.comp (measurable_fst.snd.prodMk measurable_snd)).prodMk
    measurable_fst.fst.snd
  let R : (F×Curve)×ℂ→X i := fun p=>read i (p.1.1,p.2)
  have hR : Measurable R := (hr i).comp (measurable_fst.fst.prodMk measurable_snd)
  let L := (K i).comap R hR
  have hL : Measurable (fun p : (F×Curve)×ℂ=>L p {c | Covers (translated (p.2,c),p.1.2)}) :=
    Kernel.measurable_kernel_prodMk_left (κ:=L) (hE measurableSet_covers)
  exact Measurable.ite ((measurable_fst.fst.prodMk measurable_snd) (he i)) hL measurable_const

/-- A weighted countable list of positive-duration compatible directed
subarc tests defines one nonnegative measurable recruitment reading. -/
def recruitment (ν : Measure ℂ) (K : ∀ i,Kernel (X i) Curve) (read : ∀ i,F×ℂ→X i)
    (eligible : ℕ→Set (F×ℂ)) (p : F×Curve) : ℝ≥0∞ :=
  ∑' i : ℕ, (1/2:ℝ≥0∞)^(i+1)*(∫⁻ z,seedProbability K read eligible i (p,z)∂ν)

theorem measurable_recruitment (ν : Measure ℂ) [SFinite ν]
    (K : ∀ i,Kernel (X i) Curve) [∀ i,IsMarkovKernel (K i)]
    (read : ∀ i,F×ℂ→X i) (hr : ∀ i,Measurable (read i))
    (eligible : ℕ→Set (F×ℂ)) (he : ∀ i,MeasurableSet (eligible i)) :
    Measurable (recruitment ν K read eligible) := by
  unfold recruitment
  exact Measurable.tsum fun i=>measurable_const.mul
    (measurable_seedProbability K read hr eligible he i).lintegral_prod_right'

/-- A positive recruitment reading has a positive-area set of seeds
for some fixed window, which is all the repeated-helper argument needs. -/
theorem positive_recruitment_iff (ν : Measure ℂ)
    (K : ∀ i,Kernel (X i) Curve) [∀ i,IsMarkovKernel (K i)]
    (read : ∀ i,F×ℂ→X i) (hr : ∀ i,Measurable (read i))
    (eligible : ℕ→Set (F×ℂ)) (he : ∀ i,MeasurableSet (eligible i)) (p : F×Curve) :
    0<recruitment ν K read eligible p ↔
      ∃ i,0<ν {z | 0<seedProbability K read eligible i (p,z)} := by
  have hm (i : ℕ) : Measurable (fun z=>seedProbability K read eligible i (p,z)) :=
    (measurable_seedProbability K read hr eligible he i).comp measurable_prodMk_left
  have hw (i : ℕ) : (1/2:ℝ≥0∞)^(i+1)≠0 := by positivity
  rw [pos_iff_ne_zero,recruitment,ENNReal.tsum_eq_zero,not_forall]
  apply exists_congr
  intro i
  simp only [ne_eq,mul_eq_zero,hw i,false_or]
  rw [←pos_iff_ne_zero,positive_integrated_iff (hm i)]

end IGBlueprint.Lib.N27_5RecruitmentRead

#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.measurable_translate
#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.measurable_translated
#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.translated_eq
#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.measurable_seedProbability
#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.measurable_recruitment
#print axioms IGBlueprint.Lib.N27_5RecruitmentRead.positive_recruitment_iff
