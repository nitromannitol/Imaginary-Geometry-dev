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

end IGBlueprint.Lib.N21_1Pair
