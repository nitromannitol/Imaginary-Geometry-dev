import IGBlueprint.Lib.N21_1DiskMeanExpr

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N21_3 (diskSol_restrict continuousOn_radialMap2)

/-- A survivor stays in the domain at each earlier time. -/
theorem radial_dom_subset_before {r : Radial} {s t : ℝ≥0} (hst : s≤t) : r.dom t⊆r.dom s := by
  rintro z ⟨y,hy⟩
  exact ⟨y,diskSol_restrict hy hst⟩

/-- The explicit survivor profile is continuous along each surviving
point throughout any compact time interval of survival. -/
theorem radial_survivorMean_continuousOn (r : Radial) (a : CircleWord) (q b C : ℝ)
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (T : ℝ≥0) {z : ℂ} (hz : z∈r.dom T) :
    ContinuousOn (fun t : ℝ≥0 => r.survivorMean a q b C t z) (Icc 0 T) := by
  let S := Icc (0:ℝ) (T:ℝ)
  have hW := contW hc.1 T
  have hU := RadGen.isOpen_radialDomain hW
  have hg : ContinuousOn (fun u : ℝ => r.g u.toNNReal z) S :=
    (continuousOn_radialMap2 hU (RadGen.continuousOn_radialMap hW)).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hz⟩)
  have hmem (u : ℝ) (hu : u∈S) : ‖r.g u.toNNReal z‖<1 :=
    mem_ball_zero_iff.1 (radialMap_mem ((radial_dom_subset_before (Real.toNNReal_le_iff_le_coe.2 hu.2)) hz))
  have hangle (ρ : ℝ) (v : Angle) (hv : Continuous v) :
      ContinuousOn (fun u : ℝ => diskAngleTerm q ρ (v u.toNNReal) (r.g u.toNNReal z)) S := by
    have hv' := (hv.comp continuous_real_toNNReal).continuousOn (s := S)
    have hx : ContinuousOn (fun u : ℝ => cis (-(v u.toNNReal))) S :=
      continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hv'.neg).mul_const I)
    have hlog := (continuousOn_const.sub (hg.mul hx)).clog
      (fun u hu => IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) (hmem u hu))
    unfold diskAngleTerm
    exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hv')).sub (continuousOn_const.mul hlog)
  have hF : ContinuousOn (fun u : ℝ => radialImageFactor r.W u z) S := by
    exact hg.mul (cis_continuousOn hW)
  have hA (f : ℂ → ℂ) (hf : ContinuousOn f D) : ContinuousOn (fun u : ℝ => ∫ v in (0:ℝ)..u,f (radialImageFactor r.W v z)) S := by
    have h := hf.comp hF (fun u hu => radialImageFactor_mem hu hz)
    have ht0 : (0:ℝ)≤(T:ℝ) := T.2
    have hi : IntervalIntegrable (fun u => f (radialImageFactor r.W u z)) volume 0 (T:ℝ) :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le ht0, S, Function.comp_def] using h)
    simpa only [uIcc_of_le ht0, S] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  let g (u : ℝ) : ℝ := C+(diskAngleTerm q 2 (r.W u.toNNReal) (r.g u.toNNReal z)+
    ∑ i : a.Idx,diskAngleTerm q (a.ρ i) (r.V i.val u.toNNReal) (r.g u.toNNReal z)+
    ((a.strength q:ℂ)+(b:ℂ)*I)*(∫ v in (0:ℝ)..u,radQ (radialImageFactor r.W v z))-
    (chi q:ℂ)*(∫ v in (0:ℝ)..u,radialDerivFactor (radialImageFactor r.W v z))).im
  have hgc : ContinuousOn g S := continuousOn_const.add (continuous_im.comp_continuousOn
    ((((hangle 2 r.W hc.1).add (continuousOn_finset_sum _ fun i _ => hangle (a.ρ i) (r.V i.val) (hc.2 i.val))).add
      (continuousOn_const.mul (hA radQ continuousOn_radialQ))).sub
      (continuousOn_const.mul (hA radialDerivFactor continuousOn_radialDerivFactor))))
  apply (hgc.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.2,ht.2⟩)).congr
  intro t ht
  have hz' := radial_dom_subset_before ht.2 hz
  change r.survivorMean a q b C t z=g t
  rw [radial_survivorMean_complex]
  have hR := radialMap_logRatio_integral (contW hc.1 t) hz'
  have hD := radialMap_logDeriv_integral (contW hc.1 t) hz'
  change logRatio (r.dom t) (r.g t) t z=_ at hR
  change logDeriv (r.dom t) (r.g t) t z=_ at hD
  rw [hR,hD]
  simp [g]

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.radial_dom_subset_before
#print axioms IGBlueprint.Lib.N21_1Pair.radial_survivorMean_continuousOn
