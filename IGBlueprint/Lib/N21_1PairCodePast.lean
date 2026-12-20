import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1PairConditionalPast
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

/-- Encode the actual frozen past, whose measurability is supplied directly
by the observing filtration. -/
def encodePast (r : Radial) (t : ℝ≥0) : RadialCode :=
  (enc (r.past t).1,(fun i => enc ((r.past t).2.1 i),(r.past t).2.2))

theorem encodePast_eq_stopRadialCode {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) :
    encodePast r t=stopRadialCode t (encodeRadial r) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change enc (fun s => r.W (min t s))=enc (fun s => decodeAngle (enc r.W) (min t s))
    rw [decodeAngle_enc h.1]
  · funext i
    change enc (fun s => r.V i (min t s))=enc (fun s => decodeAngle (enc (r.V i)) (min t s))
    rw [decodeAngle_enc (h.2 i)]

theorem adapted_encodePast {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} (hX : Adapted F (fun t ω => (X ω).past t)) (t : ℝ≥0) :
    Measurable[F t] (fun ω => encodePast (X ω) t) := by
  letI : MeasurableSpace Ω := F t
  exact (IGBlueprint.Lib.OneStrong.measurable_enc.comp (hX t).fst).prodMk
    ((Measurable.of_eval fun i => IGBlueprint.Lib.OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp (hX t).snd.fst)).prodMk (hX t).snd.snd)

theorem stopAngleCode_stop (s t : ℝ≥0) (hst : s ≤ t) (c : PCode) :
    stopAngleCode s (stopAngleCode t c)=stopAngleCode s c := by
  unfold stopAngleCode
  have hc : Continuous (fun u => decodeAngle c (min t u)) := (continuous_decodeAngle c).comp (continuous_const.min continuous_id)
  rw [decodeAngle_enc hc]
  congr 1
  funext u
  change decodeAngle c (min t (min s u))=decodeAngle c (min s u)
  rw [min_eq_right ((min_le_left _ _).trans hst)]

theorem stopRadialCode_stop (s t : ℝ≥0) (hst : s ≤ t) (c : RadialCode) :
    stopRadialCode s (stopRadialCode t c)=stopRadialCode s c := by
  unfold stopRadialCode
  simp only [stopAngleCode_stop s t hst]
  congr 1
  congr 1
  by_cases h : c.2.2 ≤ (t:ℝ≥0∞)
  · simp [h]
  · have h' : ¬ c.2.2 ≤ (s:ℝ≥0∞) := fun he => h (he.trans (ENNReal.coe_le_coe.2 hst))
    simp [h,h',ENNReal.coe_ne_top]

/-- A stopped path and its shifted future reconstruct its entire input. -/
def joinAngleCode (t : ℝ≥0) (p : PCode × PCode) : PCode :=
  enc (fun s => if s ≤ t then decodeAngle p.1 s else decodeAngle p.1 t+decodeAngle p.2 (s-t))

theorem measurable_joinAngleCode (t : ℝ≥0) : Measurable (joinAngleCode t) := by
  apply IGBlueprint.Lib.OneStrong.measurable_enc.comp
  apply Measurable.of_eval
  intro s
  by_cases hs : s ≤ t
  · simp only [hs,if_true]
    exact measurable_decodeAngle_eval.comp (measurable_fst.prodMk (measurable_const (a := s)))
  · simp only [hs,if_false]
    exact (measurable_decodeAngle_eval.comp (measurable_fst.prodMk (measurable_const (a := t)))).add
      (measurable_decodeAngle_eval.comp (measurable_snd.prodMk (measurable_const (a := s-t))))

theorem joinAngleCode_enc {b : Angle} (hb : Continuous b) (t : ℝ≥0) :
    joinAngleCode t (enc (fun s => b (min t s)),enc (fun s => b (t+s)-b t))=enc b := by
  unfold joinAngleCode
  have h1 : Continuous (fun s => b (min t s)) := hb.comp (continuous_const.min continuous_id)
  have h2 : Continuous (fun s => b (t+s)-b t) := (hb.comp (continuous_const.add continuous_id)).sub continuous_const
  simp only [decodeAngle_enc h1,decodeAngle_enc h2]
  congr 1
  funext s
  by_cases hs : s ≤ t
  · simp [hs,min_eq_right hs]
  · simp only [hs,if_false,min_self,min_eq_left (le_of_not_ge hs),add_tsub_cancel_of_le (le_of_not_ge hs)]
    ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- The actual stopped-past kernel of a radial solution, conditional on
the full Brownian trajectory, depends only on the stopped Brownian
trajectory. This uses the independence of the entire future increments
from the original observing filtration. -/
theorem radialCode_condDistrib_past {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) (t : ℝ≥0) :
    let b (ω : Ω) := enc (B · ω)
    let x (ω : Ω) := encodeRadial (X ω)
    let u (ω : Ω) := enc (fun s => B (min t s) ω)
    let y (ω : Ω) := encodePast (X ω) t
    (condDistrib x b P).map (stopRadialCode t) =ᵐ[P.map b]
      (condDistrib y u P).comap (stopAngleCode t) (measurable_stopAngleCode t) := by
  let b (ω : Ω) := enc (B · ω)
  let x (ω : Ω) := encodeRadial (X ω)
  let u (ω : Ω) := enc (fun s => B (min t s) ω)
  let v (ω : Ω) := enc (fun s => B (t+s) ω-B t ω)
  let y (ω : Ω) := encodePast (X ω) t
  have hmB (s : ℝ≥0) : Measurable (B s) := (hB.2.1 s).mono (F.le s) le_rfl
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval hmB)
  have hu : Measurable[F t] u := by
    letI : MeasurableSpace Ω := F t
    exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
      (Measurable.of_eval fun s => (hB.2.1 (min t s)).mono (F.mono (min_le_left _ _)) le_rfl)
  have hv : Measurable v := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval fun s => (hmB _).sub (hmB _))
  have hv' : Measurable[MeasurableSpace.comap (QuantumZipper.StrongMarkov.smPath B (fun _ => t)) inferInstance] v := by
    letI : MeasurableSpace Ω := MeasurableSpace.comap (QuantumZipper.StrongMarkov.smPath B (fun _ => t)) inferInstance
    exact IGBlueprint.Lib.OneStrong.measurable_enc.comp (comap_measurable _)
  have hy : Measurable[F t] y := adapted_encodePast hX t
  have hx : Measurable x := measurable_encodeRadial.comp hXm
  have hi : IndepFun (fun ω => (u ω,y ω)) v P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (InteractingSLE.Sec2.Restart.indep_future hB t) hv'.comap_le) (hu.prodMk hy).comap_le)
  have hread (ω : Ω) : u ω=stopAngleCode t (b ω) := by simp [u,b,stopAngleCode,decodeAngle_enc (hBc ω)]
  have hj (ω : Ω) : b ω=joinAngleCode t (u ω,v ω) := (joinAngleCode_enc (hBc ω) t).symm
  have h := condDistrib_equivalent_past (P := P) (hu.mono (F.le t) le_rfl) hv (hy.mono (F.le t) le_rfl) hb hi
    (measurable_stopAngleCode t) (measurable_joinAngleCode t) hread hj
  have he : y =ᵐ[P] stopRadialCode t ∘ x := hXc.mono fun ω hω => encodePast_eq_stopRadialCode hω t
  have hh := condDistrib_comp (μ := P) hb.aemeasurable hx.aemeasurable (measurable_stopRadialCode t)
  rw [← condDistrib_congr he (EventuallyEq.rfl : b =ᵐ[P] b)] at hh
  exact hh.symm.trans h

end IGBlueprint.Lib.N21_1Pair
