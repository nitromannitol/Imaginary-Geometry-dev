import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairCopies

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

abbrev RadialCopies := PCode × RadialCode × RadialCode

def copyPast (t : ℝ≥0) (p : RadialCopies) : RadialCopies :=
  (stopAngleCode t p.1,stopRadialCode t p.2.1,stopRadialCode t p.2.2)

theorem measurable_copyPast (t : ℝ≥0) : Measurable (copyPast t) :=
  ((measurable_stopAngleCode t).comp measurable_fst).prodMk
    (((measurable_stopRadialCode t).comp measurable_snd.fst).prodMk
      ((measurable_stopRadialCode t).comp measurable_snd.snd))

theorem copyPast_stop (s t : ℝ≥0) (hst : s ≤ t) (p : RadialCopies) : copyPast s (copyPast t p)=copyPast s p := by
  simp only [copyPast,stopAngleCode_stop s t hst,stopRadialCode_stop s t hst]

/-- The joint past filtration of a shared Brownian input and two radial
solutions, with no future coordinate in its generators. -/
def copyFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace RadialCopies) where
  seq t := MeasurableSpace.comap (copyPast t) inferInstance
  mono' s t hst := by
    have he : copyPast s=copyPast s ∘ copyPast t := funext fun p => (copyPast_stop s t hst p).symm
    change MeasurableSpace.comap (copyPast s) inferInstance ≤ MeasurableSpace.comap (copyPast t) inferInstance
    rw [he,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_copyPast s).comap_le
  le' t := (measurable_copyPast t).comap_le

def copyNoise (t : ℝ≥0) (p : RadialCopies) : ℝ := decodeAngle p.1 t-decodeAngle p.1 0

theorem continuous_copyNoise (p : RadialCopies) : Continuous (copyNoise · p) :=
  (continuous_decodeAngle p.1).sub continuous_const

theorem copyNoise_zero (p : RadialCopies) : copyNoise 0 p=0 := sub_self _

theorem measurable_copyNoise (t : ℝ≥0) : Measurable (copyNoise t) :=
  ((measurable_pi_apply t).comp (measurable_decodeAngle.comp measurable_fst)).sub
    ((measurable_pi_apply 0).comp (measurable_decodeAngle.comp measurable_fst))

theorem adapted_copyNoise : Adapted copyFiltration copyNoise := by
  intro t
  have h : Measurable[copyFiltration t] (copyPast t) := Measurable.of_comap_le le_rfl
  have he (p : RadialCopies) : copyNoise t (copyPast t p)=copyNoise t p := by
    have hc : Continuous (fun s => decodeAngle p.1 (min t s)) := (continuous_decodeAngle p.1).comp (continuous_const.min continuous_id)
    simp only [copyNoise,copyPast,stopAngleCode,decodeAngle_enc hc,min_self,min_eq_right (zero_le : (0:ℝ≥0) ≤ t)]
  have heq : copyNoise t ∘ copyPast t=copyNoise t := funext he
  rw [← heq]
  exact (measurable_copyNoise t).comp h

/-- A decoded radial history agrees with its decoded stopped code. -/
theorem past_of_stopRadialCode (c : RadialCode) (t : ℝ≥0) :
    ((decodeRadial c).past t) =
      ((decodeRadial (stopRadialCode t c)).W,(decodeRadial (stopRadialCode t c)).V,(decodeRadial (stopRadialCode t c)).life) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (fun s => decodeAngle c.1 (min t s))=decodeAngle (enc (fun s => decodeAngle c.1 (min t s)))
    exact (decodeAngle_enc (show Continuous (fun s => decodeAngle c.1 (min t s)) from
      (continuous_decodeAngle c.1).comp (continuous_const.min continuous_id))).symm
  · funext (i : ℕ)
    change (fun s => decodeAngle (c.2.1 i) (min t s))=decodeAngle (enc (fun s => decodeAngle (c.2.1 i) (min t s)))
    exact (decodeAngle_enc (show Continuous (fun s => decodeAngle (c.2.1 i) (min t s)) from
      (continuous_decodeAngle (c.2.1 i)).comp (continuous_const.min continuous_id))).symm

theorem adapted_copyRadial_left :
    Adapted copyFiltration (fun t (p : RadialCopies) => (decodeRadial p.2.1).past t) := by
  intro t
  have h : Measurable[copyFiltration t] (copyPast t) := Measurable.of_comap_le le_rfl
  have hm : Measurable (fun c : RadialCode => ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life)) :=
    (measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  have he : (fun p : RadialCopies => (decodeRadial p.2.1).past t) =
      (fun c => ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life)) ∘ (Prod.fst ∘ Prod.snd) ∘ copyPast t :=
    funext fun p => past_of_stopRadialCode p.2.1 t
  change Measurable[copyFiltration t] (fun p : RadialCopies => (decodeRadial p.2.1).past t)
  rw [he]
  exact (hm.comp measurable_snd.fst).comp h

theorem adapted_copyRadial_right :
    Adapted copyFiltration (fun t (p : RadialCopies) => (decodeRadial p.2.2).past t) := by
  intro t
  have h : Measurable[copyFiltration t] (copyPast t) := Measurable.of_comap_le le_rfl
  have hm : Measurable (fun c : RadialCode => ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life)) :=
    (measurable_decodeAngle.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => measurable_decodeAngle.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)
  have he : (fun p : RadialCopies => (decodeRadial p.2.2).past t) =
      (fun c => ((decodeRadial c).W,(decodeRadial c).V,(decodeRadial c).life)) ∘ (Prod.snd ∘ Prod.snd) ∘ copyPast t :=
    funext fun p => past_of_stopRadialCode p.2.2 t
  change Measurable[copyFiltration t] (fun p : RadialCopies => (decodeRadial p.2.2).past t)
  rw [he]
  exact (hm.comp measurable_snd.snd).comp h

end IGBlueprint.Lib.N21_1Pair
