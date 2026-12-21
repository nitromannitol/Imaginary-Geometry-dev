import IGBlueprint.Lib.N21_1DiskCoordRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew
/-- The full finite-variation coordinate read at its own clock uses
only the past, including both integrated logarithms. -/
theorem diskCoordRead_past_of_le (a : CircleWord) (q : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (B : Angle) (z : ℂ) {s t : ℝ≥0} (hst : s≤t) (hz : z∈r.dom s) :
    diskCoordRead a q z ((encodePast r t,s),B s)=diskCoordAt a q r B z s := by
  have hW := contW hc.1 s
  unfold diskCoordRead diskCoordAt
  simp only [Prod.fst,Prod.snd,decodeRadial_encodePast hc]
  change (r.W (min t s)-Real.sqrt q*B s,fun i : a.Idx => r.V i.val (min t s),diskMapRead ((encodePast r t).1,s,z),_,_)=_
  rw [min_eq_right hst,(diskMapRead_past hc hst z).2 hz]
  have hR := radialMap_logRatio_integral hW hz
  have hD := radialMap_logDeriv_integral hW hz
  change logRatio (r.dom s) (r.g s) s z=_ at hR
  change logDeriv (r.dom s) (r.g s) s z=_ at hD
  rw [hR,hD]
  have hI (u : ℝ) (hu : u∈uIcc 0 (s:ℝ)) : diskImageRead z (encodePast r t,u.toNNReal)=radialImageFactor r.W u z := by
    rw [uIcc_of_le (show (0:ℝ)≤(s:ℝ) from s.2)] at hu
    have hus := Real.toNNReal_le_iff_le_coe.2 hu.2
    exact diskImageRead_past hc (hus.trans hst) (radial_dom_subset_before hus hz)
  have h1 : (∫ u in (0:ℝ)..s,radQ (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..s,radQ (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radQ (hI u hu)
  have h2 : (∫ u in (0:ℝ)..s,radialDerivFactor (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..s,radialDerivFactor (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radialDerivFactor (hI u hu)
  rw [h1,h2]

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskCoordRead_past_of_le
