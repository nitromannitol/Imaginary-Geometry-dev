import IGBlueprint.Lib.N21_1DiskLogFlow
import IGBlueprint.Lib.N21_1PairEq

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N21_3 (radialMap_toNNReal continuousOn_radialMap2)

/-- A surviving image trajectory satisfies its time-integrated radial
Loewner equation, including at the initial time. -/
theorem radial_image_eq_integral {r : Radial} (hc : Continuous r.W) {t : ℝ≥0} {z : ℂ}
    (hz : z∈r.dom t) :
    r.g t z=z+∫ u in (0:ℝ)..t,r.g u.toNNReal z*radQ (radialImageFactor r.W u z) := by
  obtain ⟨y,hy⟩ := hz
  have hW := contW hc t
  have hyc : ContinuousOn y (Icc 0 (t:ℝ)) := fun u hu => (hy.2.2 u hu).continuousWithinAt
  have hmap (u : ℝ) (hu : u∈Icc 0 (t:ℝ)) : r.g u.toNNReal z=y u := radialMap_toNNReal hy hu
  have hfactor : ContinuousOn (fun u : ℝ => y u*cis (-r.W u.toNNReal)) (Icc 0 (t:ℝ)) :=
    hyc.mul (cis_continuousOn hW)
  have hD : MapsTo (fun u : ℝ => y u*cis (-r.W u.toNNReal)) (Icc 0 (t:ℝ)) D := by
    intro u hu
    change y u*cis (-r.W u.toNNReal)∈Metric.ball 0 1
    rw [mem_ball_zero_iff]
    simpa [norm_mul,norm_cis] using (mem_ball_zero_iff.1 (hy.2.1 hu))
  have hi : IntervalIntegrable (fun u : ℝ => y u*radQ (y u*cis (-r.W u.toNNReal))) volume 0 t :=
    (hyc.mul (continuousOn_radialQ.comp hfactor hD)).intervalIntegrable_of_Icc t.2
  have he : (∫ u in (0:ℝ)..t,y u*radQ (y u*cis (-r.W u.toNNReal)))=y t-y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2 hyc (fun u hu => ?_) hi
    exact ((hy.2.2 u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt
  have he' : (∫ u in (0:ℝ)..t,r.g u.toNNReal z*radQ (radialImageFactor r.W u z))=
      ∫ u in (0:ℝ)..t,y u*radQ (y u*cis (-r.W u.toNNReal)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
    change r.g u.toNNReal z*radQ (radialImageFactor r.W u z)=y u*radQ (y u*cis (-r.W u.toNNReal))
    unfold radialImageFactor
    have hh := hmap u hu
    change radialMap r.W u.toNNReal z=y u at hh
    rw [hmap u hu,hh]
  rw [he',he,hy.1]
  have ht := hmap t (right_mem_Icc.2 t.2)
  simpa only [Real.toNNReal_coe] using ht.trans (by ring)

/-- The original marked angle drift densities are integrable up through
any finite live cut, including arbitrarily many collisions. -/
theorem radial_cot_intervalIntegrable {q μ : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞)≤r.life) (i : a.Idx) :
    IntervalIntegrable (fun u : ℝ => Real.cot (r.gap a i u.toNNReal/2)) volume 0 t := by
  have hgap : Continuous (r.gap a i) := ((hs.1.2.1 i.val).add continuous_const).sub hs.1.1
  exact intervalIntegrable_cot_gap hgap ((hs.2 t ht).2.2.1 i).1

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.radial_image_eq_integral
#print axioms IGBlueprint.Lib.N21_1Pair.radial_cot_intervalIntegrable
