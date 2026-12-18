import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_1Drift
import LQGMetric.Complex.HarmonicComp

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The frozen radial innovation is exactly the driving Brownian
sample through the lifetime, with the prescribed drift normalization. -/
theorem radial_innovation_eq {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (h : r.solves q (b/Real.sqrt q) a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤r.life) :
    r.innovation a q b t=B t := by
  have hq0 := Real.sqrt_ne_zero'.2 hq
  have hμ : q*(b/Real.sqrt q)=Real.sqrt q*b := by
    field_simp
    rw [Real.sq_sqrt hq.le]
    ring
  rw [Radial.innovation,(h.2 t ht).2.2.2,hμ]
  field_simp
  ring

/-- The radial mean's angular constant is the sum of all raw labelled
angles with their original weights, and its drift is the centered
innovation plus the specified deterministic angular velocity. -/
theorem radial_weighted_center {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (h : r.solves q (b/Real.sqrt q) a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤r.life) :
    ((r.atCut a t).w+(∑ i : (r.atCut a t).Idx,(r.atCut a t).ρ i*(r.atCut a t).v i)/2)/Real.sqrt q =
      (a.w+(∑ i : a.Idx,a.ρ i*a.v i)/2)/Real.sqrt q+B t+b*t := by
  have hv := (h.2 t ht).2.2.1
  have hsum : (∑ i : (r.atCut a t).Idx,(r.atCut a t).ρ i*(r.atCut a t).v i)=
      (∑ i : a.Idx,a.ρ i*a.v i)+(∑ i : a.Idx,a.ρ i*cotInt (r.gap a i) t) := by
    rw [← Equiv.sum_comp (cutLabel r a t)]
    simp only [Function.comp_apply,cutLabel_ρ,cutLabel_v]
    simp only [(fun i => (hv i).2),mul_add,Finset.sum_add_distrib]
  have hq0 := Real.sqrt_ne_zero'.2 hq
  have hi := radial_innovation_eq hq h ht
  unfold Radial.innovation at hi
  rw [show (r.atCut a t).w=r.W t from rfl,hsum]
  rw [sub_eq_iff_eq_add] at hi
  calc
    _ = (a.w+(∑ i : a.Idx,a.ρ i*a.v i)/2)/Real.sqrt q+
      (r.W t-a.w+(∑ i : a.Idx,a.ρ i*cotInt (r.gap a i) t)/2)/Real.sqrt q := by ring
    _ = _ := by rw [hi]; ring

/-- The analytic forward mean in the frozen specification is harmonic
on the actual surviving target component. -/
theorem survivorMean_harmonic (r : Radial) (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) :
    Harmonic (r.dom t) (r.survivorMean a q b C t) := by
  have hW := (hc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (t:ℝ))
  have hU : IsOpen (r.dom t) := RadGen.isOpen_radialDomain hW
  have hg : DifferentiableOn ℂ (r.g t) (r.dom t) := fun z hz =>
    (radialMap_deriv_inverse hW hz).differentiableAt.differentiableWithinAt
  obtain ⟨hl,_,_⟩ := radialMap_logRatio_spec hW
  obtain ⟨hd,_,_⟩ := radialMap_logDeriv_spec hW
  have hh := LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hU
    (IGBlueprint.Lib.N21_1.harmonic_harmonic (r.atCut a t) q C) hg (fun _ hz => radialMap_mem hz)
  intro z hz
  have hla := hl.analyticOnNhd hU z hz
  have hda := hd.analyticOnNhd hU z hz
  exact (((hh z hz).add (hla.harmonicAt_im.const_smul (c := a.strength q))).sub
    (hda.harmonicAt_im.const_smul (c := chi q))).add (hla.harmonicAt_re.const_smul (c := b))

/-- At the target point the normalized analytic logarithms remove the
angular drift exactly, leaving Brownian motion with the negative sign
and unit coefficient in the survivor mean. -/
theorem survivorMean_center {q b C : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (h : r.solves q (b/Real.sqrt q) a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤r.life) :
    r.survivorMean a q b C t 0=a.harmonic q C 0-B t := by
  have hW := (h.1.1.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (t:ℝ))
  have hl : logRatio (r.dom t) (r.g t) t 0=((t:ℝ):ℂ) := (radialMap_logRatio_spec hW).2.1
  have hd : logDeriv (r.dom t) (r.g t) t 0=((t:ℝ):ℂ) := (radialMap_logDeriv_spec hW).2.1
  have hg : r.g t 0=0 := RadGen.radialMap_zero hW
  rw [Radial.survivorMean,hg,hl,hd]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,add_zero,sub_zero,CircleWord.harmonic,zero_mul,
    sub_zero,Complex.arg_one,Finset.sum_const_zero]
  rw [radial_weighted_center hq h ht]
  ring

/-- The surviving Poisson kernel equals one at the radial target point. -/
theorem radial_poisson_center (r : Radial) (hc : Continuous r.W) (t : ℝ≥0) : r.poisson t 0=1 := by
  have hW := (hc.comp continuous_real_toNNReal).continuousOn (s := Icc 0 (t:ℝ))
  have hg : r.g t 0=0 := RadGen.radialMap_zero hW
  have hz : (0:ℂ)∈r.dom t := RadGen.zero_mem_radialDomain hW
  rw [Radial.poisson,if_pos hz,hg]
  simp [radQ]

end IGBlueprint.Lib.N21_1Pair
