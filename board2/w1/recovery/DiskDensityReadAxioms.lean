import IGBlueprint.Lib.N21_1DiskCoordAC
import IGBlueprint.Lib.N21_1DiskPoissonRead
import IGBlueprint.Lib.N21_1PairCodePast

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.RadSew

/-- A complex-valued primitive on a jointly measurable variable clock. -/
theorem measurable_complex_primitive {α : Type} [MeasurableSpace α] {g : α → ℝ → ℂ}
    (hg : Measurable (fun p : α × ℝ => g p.1 p.2)) {T : α → ℝ≥0} (hT : Measurable T) :
    Measurable (fun x => ∫ u in (0:ℝ)..(T x:ℝ),g x u) := by
  let S : Set (α × ℝ) := {p | p.2∈Ioc 0 (T p.1:ℝ)}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hT).comp measurable_fst))
  have he : (fun x => ∫ u in (0:ℝ)..(T x:ℝ),g x u)=fun x =>∫ u,(Ioc 0 (T x:ℝ)).indicator (g x) u := by
    funext x
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(T x:ℝ) from (T x).2),integral_indicator measurableSet_Ioc]
  rw [he]
  exact ((hg.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Borel image factor in the finite-clock radial code. -/
def diskImageRead (z : ℂ) (p : RadialCode × ℝ≥0) : ℂ :=
  diskMapRead (p.1.1,p.2,z)*cis (-(decodeRadial p.1).W p.2)

theorem measurable_diskImageRead (z : ℂ) : Measurable (diskImageRead z) := by
  have hc : Continuous (fun w : ℝ => cis w) := continuous_exp.comp (continuous_ofReal.mul continuous_const)
  exact (measurable_diskMapRead.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_const))).mul
    (hc.measurable.comp measurable_decodeRadial_W.neg)

theorem diskImageRead_encode {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (z : ℂ) (t : ℝ≥0)
    (hz : z∈r.dom t) : diskImageRead z (encodeRadial r,t)=r.g t z*cis (-r.W t) := by
  unfold diskImageRead
  simp only [Prod.fst,Prod.snd,decodeRadial_encode hc]
  change diskMapRead (enc r.W,t,z)*cis (-r.W t)=r.g t z*cis (-r.W t)
  unfold diskMapRead
  simp only [Prod.fst,Prod.snd,decodeAngle_enc hc.1]
  rw [if_pos (show z∈radialDomain r.W t from hz)]
  rfl

/-- The analytic coordinate values are measurable on the whole code
space, defined through their integrated log reads. -/
def diskCoordRead (a : CircleWord) (q : ℝ) (z : ℂ) (p : (RadialCode × ℝ≥0) × ℝ) : DiskCoord a :=
  ((decodeRadial p.1.1).W p.1.2-Real.sqrt q*p.2,fun i => (decodeRadial p.1.1).V i.val p.1.2,
    diskMapRead (p.1.1.1,p.1.2,z),
    ∫ u in (0:ℝ)..p.1.2,radQ (diskImageRead z (p.1.1,u.toNNReal)),
    ∫ u in (0:ℝ)..p.1.2,radialDerivFactor (diskImageRead z (p.1.1,u.toNNReal)))

theorem measurable_diskCoordRead (a : CircleWord) (q : ℝ) (z : ℂ) : Measurable (diskCoordRead a q z) := by
  have hQ : Measurable radQ := by unfold radQ; exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
  have hD : Measurable radialDerivFactor := by unfold radialDerivFactor; exact (measurable_const.div ((measurable_const.sub measurable_id).pow_const _)).sub_const _
  have hI : Measurable (fun p : ((RadialCode × ℝ≥0) × ℝ) × ℝ => diskImageRead z (p.1.1.1,p.2.toNNReal)) :=
    (measurable_diskImageRead z).comp (measurable_fst.fst.fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact ((measurable_decodeRadial_W.comp measurable_fst).sub (measurable_const.mul measurable_snd)).prodMk
    ((measurable_pi_iff.2 fun i : a.Idx => (measurable_decodeRadial_V i.val).comp measurable_fst).prodMk
      ((measurable_diskMapRead.comp (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_const))).prodMk
        ((measurable_complex_primitive (hQ.comp hI) measurable_fst.snd).prodMk
          (measurable_complex_primitive (hD.comp hI) measurable_fst.snd))))

/-- The Borel coordinate read is exact at every surviving point of a
continuous radial record. -/
theorem diskCoordRead_encode (a : CircleWord) (q : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (B : Angle) (z : ℂ) (t : ℝ≥0) (hz : z∈r.dom t) :
    diskCoordRead a q z ((encodeRadial r,t),B t)=diskCoordAt a q r B z t := by
  have hW := contW hc.1 t
  unfold diskCoordRead diskCoordAt
  simp only [Prod.fst,Prod.snd,decodeRadial_encode hc]
  have he : diskMapRead ((encodeRadial r).1,t,z)=r.g t z := by
    change diskMapRead (enc r.W,t,z)=r.g t z
    unfold diskMapRead
    simp only [Prod.fst,Prod.snd,decodeAngle_enc hc.1]
    rw [if_pos (show z∈radialDomain r.W t from hz)]
    rfl
  rw [he]
  have hR := radialMap_logRatio_integral hW hz
  have hD := radialMap_logDeriv_integral hW hz
  change logRatio (r.dom t) (r.g t) t z=_ at hR
  change logDeriv (r.dom t) (r.g t) t z=_ at hD
  rw [hR,hD]
  have hI (u : ℝ) (hu : u∈uIcc 0 (t:ℝ)) : diskImageRead z (encodeRadial r,u.toNNReal)=radialImageFactor r.W u z := by
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
    exact diskImageRead_encode hc z _ (radial_dom_subset_before (Real.toNNReal_le_iff_le_coe.2 hu.2) hz)
  have h1 : (∫ u in (0:ℝ)..t,radQ (diskImageRead z (encodeRadial r,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radQ (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radQ (hI u hu)
  have h2 : (∫ u in (0:ℝ)..t,radialDerivFactor (diskImageRead z (encodeRadial r,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radialDerivFactor (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radialDerivFactor (hI u hu)
  rw [h1,h2]


/-- The surviving domain and image at earlier clocks are determined by
the current radial history. -/
theorem diskMapRead_past {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {s t : ℝ≥0} (hst : s≤t) (z : ℂ) :
    (z∈radialDomain (decodeAngle (encodePast r t).1) s ↔ z∈r.dom s) ∧
      (z∈r.dom s → diskMapRead ((encodePast r t).1,s,z)=r.g s z) := by
  let W := decodeAngle (encodePast r t).1
  have hW : EqOn W r.W (Iic s) := by
    intro u hu
    change decodeAngle (enc (fun v => r.W (min t v))) u=r.W u
    have hwc : Continuous (fun v => r.W (min t v)) := hc.1.comp (continuous_const.min continuous_id)
    rw [decodeAngle_enc hwc]
    change r.W (min t u)=r.W u
    rw [min_eq_right (hu.trans hst)]
  have he : z∈radialDomain W s ↔ z∈r.dom s := by
    constructor <;> rintro ⟨y,hy⟩
    · exact ⟨y,(diskSol_congr_driver hW).1 hy⟩
    · exact ⟨y,(diskSol_congr_driver hW).2 hy⟩
  refine ⟨he,fun hz => ?_⟩
  obtain ⟨y,hy⟩ := hz
  unfold diskMapRead
  change (if z∈radialDomain W s then radialMap W s z else 0)=r.g s z
  rw [if_pos (he.2 ⟨y,hy⟩),radialMap_eq ((diskSol_congr_driver hW).2 hy)]
  exact (radialMap_eq hy).symm

theorem decodeRadial_encodePast {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (t : ℝ≥0) :
    decodeRadial (encodePast r t)=⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩ := by
  let r' : Radial := ⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩
  change decodeRadial (encodeRadial r')=r'
  apply decodeRadial_encode
  exact ⟨hc.1.comp (continuous_const.min continuous_id),fun i => (hc.2 i).comp (continuous_const.min continuous_id)⟩

theorem diskImageRead_past {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {s t : ℝ≥0} (hst : s≤t) {z : ℂ} (hz : z∈r.dom s) :
    diskImageRead z (encodePast r t,s)=r.g s z*cis (-r.W s) := by
  unfold diskImageRead
  rw [show diskMapRead ((encodePast r t).1,s,z)=r.g s z from (diskMapRead_past hc hst z).2 hz]
  rw [decodeRadial_encodePast hc]
  change r.g s z*cis (-r.W (min t s))=_
  rw [min_eq_right hst]

/-- The full finite-variation coordinate read at its own clock uses
only the past, including both integrated logarithms. -/
theorem diskCoordRead_past (a : CircleWord) (q : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (B : Angle) (z : ℂ) (t : ℝ≥0) (hz : z∈r.dom t) :
    diskCoordRead a q z ((encodePast r t,t),B t)=diskCoordAt a q r B z t := by
  have hW := contW hc.1 t
  unfold diskCoordRead diskCoordAt
  simp only [Prod.fst,Prod.snd,decodeRadial_encodePast hc]
  change (r.W (min t t)-Real.sqrt q*B t,fun i : a.Idx => r.V i.val (min t t),diskMapRead ((encodePast r t).1,t,z),_,_)=_
  rw [min_self,(diskMapRead_past hc le_rfl z).2 hz]
  have hR := radialMap_logRatio_integral hW hz
  have hD := radialMap_logDeriv_integral hW hz
  change logRatio (r.dom t) (r.g t) t z=_ at hR
  change logDeriv (r.dom t) (r.g t) t z=_ at hD
  rw [hR,hD]
  have hI (u : ℝ) (hu : u∈uIcc 0 (t:ℝ)) : diskImageRead z (encodePast r t,u.toNNReal)=radialImageFactor r.W u z := by
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
    have hst := Real.toNNReal_le_iff_le_coe.2 hu.2
    exact diskImageRead_past hc hst (radial_dom_subset_before hst hz)
  have h1 : (∫ u in (0:ℝ)..t,radQ (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radQ (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radQ (hI u hu)
  have h2 : (∫ u in (0:ℝ)..t,radialDerivFactor (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radialDerivFactor (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radialDerivFactor (hI u hu)
  rw [h1,h2]


/-- Borel density reads in the same finite-dimensional coordinates. -/
def diskDensityRead (a : CircleWord) (q b : ℝ) (z : ℂ) (p : RadialCode × ℝ) : DiskCoord a :=
  let c (i : a.Idx) := Real.cot ((decodeRadial p.1).gap a i p.2.toNNReal/2)
  (Real.sqrt q*b-(∑ i : a.Idx,a.ρ i*c i)/2, c,
    diskMapRead (p.1.1,p.2.toNNReal,z)*radQ (diskImageRead z (p.1,p.2.toNNReal)),
    radQ (diskImageRead z (p.1,p.2.toNNReal)),radialDerivFactor (diskImageRead z (p.1,p.2.toNNReal)))

theorem measurable_diskDensityRead (a : CircleWord) (q b : ℝ) (z : ℂ) : Measurable (diskDensityRead a q b z) := by
  let c (i : a.Idx) (p : RadialCode × ℝ) := Real.cot ((decodeRadial p.1).gap a i p.2.toNNReal/2)
  have hc (i : a.Idx) : Measurable (c i) := by
    have h := ((measurable_decodeRadial_gap a i).comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))).div_const 2
    simp only [c,Real.cot_eq_cos_div_sin]
    exact (Real.continuous_cos.measurable.comp h).div (Real.continuous_sin.measurable.comp h)
  have hX : Measurable (fun p : RadialCode × ℝ => diskImageRead z (p.1,p.2.toNNReal)) :=
    (measurable_diskImageRead z).comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
  have hQ : Measurable radQ := by unfold radQ; exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
  have hD : Measurable radialDerivFactor := by unfold radialDerivFactor; exact (measurable_const.div ((measurable_const.sub measurable_id).pow_const _)).sub_const _
  have hg : Measurable (fun p : RadialCode × ℝ => diskMapRead (p.1.1,p.2.toNNReal,z)) :=
    measurable_diskMapRead.comp (measurable_fst.fst.prodMk ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_const))
  exact (measurable_const.sub ((Finset.measurable_sum _ fun i _ => measurable_const.mul (hc i)).div_const 2)).prodMk
    ((measurable_pi_iff.2 hc).prodMk ((hg.mul (hQ.comp hX)).prodMk ((hQ.comp hX).prodMk (hD.comp hX))))

/-- Total variation is read measurably from the same path history. -/
def diskVariationRead (a : CircleWord) (q b : ℝ) (z : ℂ) (p : RadialCode × ℝ≥0) : ℝ :=
    ∫ u in (0:ℝ)..p.2,‖diskDensityRead a q b z (p.1,u)‖

theorem measurable_diskVariationRead (a : CircleWord) (q b : ℝ) (z : ℂ) : Measurable (diskVariationRead a q b z) :=
  measurable_intervalIntegral_at ((measurable_diskDensityRead a q b z).norm.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd

theorem diskDensityRead_past (a : CircleWord) (q b : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {t : ℝ≥0} {u : ℝ} (hst : u.toNNReal≤t) {z : ℂ} (hz : z∈r.dom u.toNNReal) :
    diskDensityRead a q b z (encodePast r t,u)=diskCoordDensity a q b r z u := by
  unfold diskDensityRead diskCoordDensity
  simp only [Prod.fst,Prod.snd,decodeRadial_encodePast hc]
  have hgap (i : a.Idx) : (⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩ : Radial).gap a i u.toNNReal=r.gap a i u.toNNReal := by
    change r.V i.val (min t u.toNNReal)+a.offset i-r.W (min t u.toNNReal)=r.gap a i u.toNNReal
    rw [min_eq_right hst]
    rfl
  simp only [hgap,(diskMapRead_past hc hst z).2 hz,diskImageRead_past hc hst hz,radialImageFactor]
  rfl

theorem diskVariationRead_past (a : CircleWord) (q b : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (z : ℂ) (t : ℝ≥0) (hz : z∈r.dom t) :
    diskVariationRead a q b z (encodePast r t,t)=∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖ := by
  unfold diskVariationRead
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
  have hst := Real.toNNReal_le_iff_le_coe.2 hu.2
  exact congrArg norm (diskDensityRead_past a q b hc hst (radial_dom_subset_before hst hz))

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.measurable_complex_primitive
#print axioms IGBlueprint.Lib.N21_1Pair.diskImageRead_encode
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskCoordRead
#print axioms IGBlueprint.Lib.N21_1Pair.diskCoordRead_encode
#print axioms IGBlueprint.Lib.N21_1Pair.diskMapRead_past
#print axioms IGBlueprint.Lib.N21_1Pair.decodeRadial_encodePast
#print axioms IGBlueprint.Lib.N21_1Pair.diskCoordRead_past
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskDensityRead
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskVariationRead
#print axioms IGBlueprint.Lib.N21_1Pair.diskDensityRead_past
#print axioms IGBlueprint.Lib.N21_1Pair.diskVariationRead_past
