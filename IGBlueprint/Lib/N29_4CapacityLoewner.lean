import IGBlueprint.Lib.N29_4HullEquality
import IGBlueprint.Lib.N29_4ClockChange
import InteractingSLE.Spec.Ito.Loewner

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Ito.GenCont MathFin.ItoIntegralL2

/-- Capacity values up to a fixed physical cut are all attained. -/
theorem cap_range_Icc {a : HalfPath} (ha : a.valid) {T v : ℝ≥0} (hv : v ≤ a.cap T) :
    ∃ u ≤ T, a.cap u = v := by
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (zero_le (a := T)) (n29_3 a ha).2.2.1.continuousOn
    (show v ∈ Icc (a.cap 0) (a.cap T) by rw [(n29_3 a ha).2.1]; exact ⟨zero_le,hv⟩)
  exact ⟨u,hu.2,he⟩

/-- The actual complex equation defines forward solutions in capacity time
and yields equality of the actual and driver-generated hull on every
finite original-clock window. -/
theorem capacity_hull_of_clock_equation {a : HalfPath} (ha : a.valid) {V w : ℝ≥0 → ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hw : ContinuousOn w (range a.cap))
    (hVw : V = w ∘ a.cap)
    (heq : ∀ t : ℝ≥0, ∀ z ∈ a.exterior t, a.g t z-z =
      (1/2 : ℂ)*(∫ u in Ioc 0 t, (a.g u z-(V u : ℂ))⁻¹ ∂
        (continuousClock (fun v (_ : Unit) => 4*(a.cap v : ℝ)) ()).measure))
    (T : ℝ≥0) :
    a.exterior T = H \ QuantumZipper.fwdHull (fun s : ℝ => w (min s.toNNReal (a.cap T))) (a.cap T) := by
  let W := fun s : ℝ => w (min s.toNNReal (a.cap T))
  have hW : Continuous W := hw.comp_continuous (continuous_real_toNNReal.min continuous_const)
    (fun s => by
      obtain ⟨u,_,hu⟩ := cap_range_Icc ha (min_le_right s.toNNReal (a.cap T))
      exact ⟨u,hu⟩)
  have hw0 : w 0 = 0 := by
    have h := congrFun hVw 0
    simp only [Function.comp_apply,(n29_3 a ha).2.1,hV0] at h
    exact h.symm
  have hW0 : W 0 = 0 := by simp [W,hw0]
  let A := fun t => a.cap (min t T)
  have hAc : Continuous A := (n29_3 a ha).2.2.1.comp (continuous_id.min continuous_const)
  have hAm : Monotone A := fun s t hst => (n29_3 a ha).2.2.2.1 (min_le_min_right _ hst)
  have hA0 : A 0 = 0 := by simp [A,(n29_3 a ha).2.1]
  have hAT (t : ℝ≥0) (ht : T ≤ t) : A t = A T := by simp [A,min_eq_right ht]
  have hglobalc : Continuous (fun t => 4*(a.cap t : ℝ)) :=
    continuous_const.mul (NNReal.continuous_coe.comp (n29_3 a ha).2.2.1)
  have hglobalm : Monotone (fun t => 4*(a.cap t : ℝ)) := fun s t hst =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) (by norm_num)
  let C := continuousClock (fun v (_ : Unit) => 4*(a.cap v : ℝ)) ()
  have hsubset : a.exterior T ⊆ H \ QuantumZipper.fwdHull W (a.cap T) := by
    intro z hz
    let f := fun t => a.g (min t T) z-(V (min t T) : ℂ)
    let p : ℝ≥0 → Iic T × a.exterior T := fun t => (⟨min t T,mem_Iic.2 (min_le_right _ _)⟩,⟨z,hz⟩)
    have hp : Continuous p := ((continuous_id.min continuous_const).subtype_mk _).prodMk continuous_const
    have hf : Continuous f := ((actual_joint_read ha T).1.comp hp).sub
      (continuous_ofReal.comp (hV.comp (continuous_id.min continuous_const)))
    have hflat (s t : ℝ≥0) (hst : s ≤ t) (h : A s = A t) : f s = f t := by
      have hmap := actual_map_flat ha (min_le_min_right T hst) h (exterior_antitone ha (min_le_right t T) hz)
      have hv : V (min s T) = V (min t T) := by rw [hVw]; exact congrArg w h
      dsimp [f]; rw [hmap,hv]
    obtain ⟨g,hgc,hgf,hgflat⟩ := bounded_clock_factor hAm hAc hA0 hAT hf hflat
    have hgpos (u : ℝ≥0) : 0 < (g u).im := by
      by_cases hu : u ≤ a.cap T
      · obtain ⟨v,hv,he⟩ := cap_range_Icc ha hu
        have h : A v = u := by simpa [A,min_eq_left hv] using he
        rw [←h,←hgf v]
        have hz' := exterior_antitone ha (min_le_right v T) hz
        rw [exterior_eq_fill ha] at hz'
        have hi := (actual_mapOut ha (min v T)).1.2.mapsTo hz'
        change 0 < (a.g (min v T) z-(V (min v T) : ℂ)).im
        change 0 < (a.g (min v T) z).im at hi
        simpa [sub_im] using hi
      · have h : A T ≤ u := by simpa [A] using (le_of_not_ge hu)
        rw [hgflat u h,←hgf T]
        have hz' := hz
        rw [exterior_eq_fill ha] at hz'
        have hi := (actual_mapOut ha T).1.2.mapsTo hz'
        change 0 < (a.g (min T T) z-(V (min T T) : ℂ)).im
        change 0 < (a.g T z).im at hi
        simpa [sub_im] using hi
    have hgn (u : ℝ≥0) : g u ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith [hgpos u]
    have hgi : Continuous (fun u => (g u)⁻¹) := hgc.inv₀ hgn
    have hi (u : ℝ≥0) (hu : u ≤ T) : a.g u z-z =
        (2 : ℂ)*(∫ v in Ioc 0 (a.cap u), (g v)⁻¹ ∂timeMeasure) := by
      have h := heq u z (exterior_antitone ha hu hz)
      have hC : C.measure.restrict (Ioc 0 u) =
          ((4 : ℝ≥0) • clockPath A hAm hAc).measure.restrict (Ioc 0 u) := by
        apply clock_restrict_eq
        intro v hv
        rw [continuousClock_apply ⟨hglobalc,hglobalm⟩]
        change 4*(a.cap v : ℝ) = 4*(A v : ℝ)
        simp [A,min_eq_left (hv.2.trans hu)]
      have hI : (∫ v in Ioc 0 u, (a.g v z-(V v : ℂ))⁻¹ ∂C.measure) =
          (∫ v in Ioc 0 u, (g (A v))⁻¹ ∂((4 : ℝ≥0) • clockPath A hAm hAc).measure) := by
        rw [show C.measure.restrict (Ioc 0 u) = _ from hC]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := ((4 : ℝ≥0) • clockPath A hAm hAc).measure) measurableSet_Ioc] with v hv
        rw [←hgf v]
        simp [f,min_eq_left (hv.2.trans hu)]
      rw [hI,StieltjesFunction.measure_smul,Measure.restrict_smul,integral_smul_nnreal_measure] at h
      have hJ := integral_comp_clock_complex hAm hAc hgi (s := 0) (t := u) zero_le
      rw [hA0,show A u = a.cap u by simp [A,min_eq_left hu]] at hJ
      rw [hJ] at h
      convert h using 1
      norm_num [Algebra.smul_def]
      change (2:ℂ)*_ = (1/2:ℂ)*((4:ℂ)*_)
      ring
    let G := fun s : ℝ => g s.toNNReal
    have hG : Continuous G := hgc.comp continuous_real_toNNReal
    have hsol : QuantumZipper.IsForwardSol W z (a.cap T) G := by
      refine ⟨hG.continuousOn,fun s hs => ⟨hgn _,?_⟩⟩
      have hsc : s.toNNReal ≤ a.cap T := Real.toNNReal_le_iff_le_coe.2 hs.2
      obtain ⟨u,hu,heu⟩ := cap_range_Icc ha hsc
      have hgv : g s.toNNReal = f u := by rw [hgf u,show A u = s.toNNReal by simpa [A,min_eq_left hu] using heu]
      have hWv : W s = V u := by rw [hVw]; simp [W,min_eq_left hsc,heu]
      have hI := hi u hu
      rw [heu,timeMeasure_Ioc_eq_interval_complex] at hI
      rw [Real.coe_toNNReal _ hs.1] at hI
      change g s.toNNReal = z-W s+∫ v in (0:ℝ)..s, 2/G v
      rw [hgv,hWv]
      dsimp [f]
      rw [min_eq_left hu,show (∫ v in (0:ℝ)..s, 2/G v) =
        (2:ℂ)*(∫ v in (0:ℝ)..s, (g v.toNNReal)⁻¹) by
          simp only [div_eq_mul_inv,G,intervalIntegral.integral_const_mul]]
      linear_combination hI
    have hzH : z ∈ H := (exterior_eq_fill ha T ▸ hz).1
    exact ⟨hzH, Ito.notMem_fwdHull_of_isForwardSol hW hzH (a.cap T).coe_nonneg hsol⟩
  let K : HPHull := ⟨QuantumZipper.fwdHull W (a.cap T),isHPHull_fwdHull hW (a.cap T).coe_nonneg⟩
  let B : HPHull := ⟨fillH (a.track T),prefix_hull ha T⟩
  have hKB : K.1 ⊆ B.1 := by
    intro z hz
    by_contra hz'
    have h : z ∈ a.exterior T := by rw [exterior_eq_fill ha]; exact ⟨K.2.1 hz,hz'⟩
    exact (hsubset h).2 hz
  have hcapK := hcap_fwdHull hW hW0 (a.cap T).coe_nonneg
  have hcapB := (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 T) B.2).symm
  have he := hull_eq_of_subset_of_hcap_eq hKB (hcapK.trans hcapB.symm)
  change QuantumZipper.fwdHull W (a.cap T) = fillH (a.track T) at he
  rw [exterior_eq_fill ha,←he]

end IGBlueprint.Lib.N29_4
