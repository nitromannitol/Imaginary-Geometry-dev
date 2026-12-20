import IGBlueprint.Lib.N3_2ZhanEuler
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N3_2

/-- Power moments with a fixed integrable weight; this includes the first
and second differentiations of the Euler solution. -/
def eulerMoment (g : ℝ→ℝ) (p x : ℝ) : ℝ := ∫ t in Ioo (0:ℝ) 1,g t*(1-x*t)^p

theorem power_bounds_on_Icc {δ z p : ℝ} (hδ : 0<δ) (hz : z∈Icc δ 2) :
    0≤z^p ∧ z^p≤max (δ^p) ((2:ℝ)^p) := by
  have hz0 := hδ.le.trans hz.1
  refine ⟨Real.rpow_nonneg hz0 _,?_⟩
  by_cases hp : 0≤p
  · exact (Real.rpow_le_rpow hz0 hz.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hδ hz.1 (le_of_not_ge hp)).trans (le_max_left _ _)

/-- Differentiation of a power moment in the subunit interval uses a common
integrable dominator on a neighborhood of the evaluation point. -/
theorem hasDerivAt_eulerMoment {g : ℝ→ℝ} (hg : Measurable g)
    (hi : IntegrableOn g (Ioo (0:ℝ) 1)) {p x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    HasDerivAt (eulerMoment g p) (-p*eulerMoment (fun t=>g t*t) (p-1) x) x := by
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  let u := (1+max x 0)/2
  have hu0 : 0<u := by dsimp [u]; linarith [le_max_right x 0]
  have hu1 : u<1 := by dsimp [u]; linarith [max_lt hx.2 (show (0:ℝ)<1 by norm_num)]
  have hxu : x<u := by dsimp [u]; linarith [le_max_left x 0,hx.2]
  let s := Ioo (-1:ℝ) u
  have hs : s∈𝓝 x := isOpen_Ioo.mem_nhds ⟨hx.1,hxu⟩
  let δ := 1-u
  have hδ : 0<δ := sub_pos.mpr hu1
  have hbase {y t : ℝ} (hy : y∈s) (ht : t∈Ioo (0:ℝ) 1) : 1-y*t∈Icc δ 2 := by
    have hyt := mul_le_mul_of_nonneg_right hy.2.le ht.1.le
    have hut := mul_le_mul_of_nonneg_left ht.2.le hu0.le
    have hyt' := mul_le_mul_of_nonneg_right hy.1.le ht.1.le
    exact ⟨by dsimp [δ]; linarith,by linarith [ht.2]⟩
  let F := fun y t : ℝ=>g t*(1-y*t)^p
  let D := fun y t : ℝ=> (-p)*g t*t*(1-y*t)^(p-1)
  have hFm (y : ℝ) : Measurable (F y) := by dsimp [F]; fun_prop
  have hDm (y : ℝ) : Measurable (D y) := by dsimp [D]; fun_prop
  let C := max (δ^p) ((2:ℝ)^p)
  let C' := max (δ^(p-1)) ((2:ℝ)^(p-1))
  have hC : 0≤C := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
  have hC' : 0≤C' := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
  have hFi : Integrable (F x) ν := by
    apply (hi.norm.const_mul C).mono' (hFm x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hp := power_bounds_on_Icc hδ (hbase ⟨hx.1,hxu⟩ ht) (p:=p)
    dsimp [F]
    rw [abs_mul,abs_of_nonneg hp.1]
    exact (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg (g t))).trans_eq (mul_comm _ _)
  have hB : ∀ᵐ t ∂ν,∀ y∈s,‖D y t‖≤(|p| * C')*‖g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
    have hp := power_bounds_on_Icc hδ (hbase hy ht) (p:=p-1)
    dsimp [D]
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg ht.1.le,abs_of_nonneg hp.1]
    calc
      |p| * ‖g t‖*t*(1-y*t)^(p-1) ≤ |p| * ‖g t‖*t*C' :=
        mul_le_mul_of_nonneg_left hp.2 (mul_nonneg (mul_nonneg (abs_nonneg p) (norm_nonneg (g t))) ht.1.le)
      _ ≤ |p| * ‖g t‖*1*C' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.2.le (by positivity)) hC'
      _ = (|p| * C')*‖g t‖ := by ring
  have hD : ∀ᵐ t ∂ν,∀ y∈s,HasDerivAt (F · t) (D y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht y hy
    have hz : 0<1-y*t := hδ.trans_le (hbase hy ht).1
    have hlin : HasDerivAt (fun y : ℝ=>1-y*t) (-t) y := by
      change HasDerivAt ((fun _ : ℝ=>1) - fun y=>y*t) (-t) y
      simpa using (hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).mul_const t)
    have h := ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hz.ne')).comp y hlin).const_mul (g t)
    have he : g t * (p * (1-y*t)^(p-1) * (-t)) = D y t := by dsimp [D]; ring
    exact h.congr_deriv he
  obtain ⟨-,hh⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=F) hs
    (Eventually.of_forall fun y=>(hFm y).aestronglyMeasurable) hFi (hDm x).aestronglyMeasurable
    hB (hi.norm.const_mul (|p| * C')) hD
  have he : (∫ t,D x t ∂ν) = -p*eulerMoment (fun t=>g t*t) (p-1) x := by
    unfold eulerMoment
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>by dsimp [D,eulerMoment]; ring
  exact he ▸ hh

end IGBlueprint.Lib.N3_2
