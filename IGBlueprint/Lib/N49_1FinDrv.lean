import IGBlueprint.Lib.N24_2FinCap
import IGBlueprint.Lib.N49_1FinDefs

/-!
# Node 49.1: the domains determine the radial driver

`dom_maps`: equal domains have equal times and equal maps. `drv_eq`: two continuous drivers with the same domains up to `T` and the same
start agree up to `T`. No regularity of the tips is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N21_1Pair (radialMap_conformal)

variable {W W' : Angle}

/-- **The domain determines the time and the map.** -/
theorem dom_maps (hW : Continuous W) (hW' : Continuous W') {t t' : ℝ≥0} (hU : radialDomain W t = radialDomain W' t') :
    t = t' ∧ EqOn (radialMap W t) (radialMap W' t') (radialDomain W t) := by
  have hc := contW₀ hW t
  have hc' := contW₀ hW' t'
  have ho := RadGen.isOpen_radialDomain hc
  have h0 := RadGen.zero_mem_radialDomain hc
  have hd := RadGen.deriv_radialMap_zero hc
  have hd' := RadGen.deriv_radialMap_zero hc'
  have hE : EqOn (radialMap W t) (radialMap W' t') (radialDomain W t) := by
    refine InteractingSLE.isConformalBijection_unique_of_deriv_pos ho h0 (radialMap_conformal hc) ?_
      (RadGen.radialMap_zero hc) (RadGen.radialMap_zero hc') ?_ ?_ ?_ ?_
    · rw [hU]; exact radialMap_conformal hc'
    · rw [hd, Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd, Complex.ofReal_im]
    · rw [hd', Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd', Complex.ofReal_im]
  refine ⟨?_, hE⟩
  have h1 : deriv (radialMap W t) 0 = deriv (radialMap W' t') 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (ho.mem_nhds h0) fun y hy => hE hy)
  rw [hd, hd'] at h1
  exact NNReal.coe_injective (Real.exp_injective (Complex.ofReal_injective h1))

theorem cis_of_dom (hW : Continuous W) (hW' : Continuous W') {T : ℝ≥0} (hT : 0 < T)
    (hU : ∀ t ≤ T, radialDomain W t = radialDomain W' t) {u : ℝ≥0} (hu : u ≤ T) : cis (-W u) = cis (-W' u) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W T, z ≠ 0 := by
    have hc := contW₀ hW T
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    refine ⟨radialInv W T (1/2), (RadGen.bijOn_radialInv hc).mapsTo h2, fun h' => ?_⟩
    have := (RadGen.bijOn_radialInv hc).injOn h2 (Metric.mem_ball_self one_pos) (h'.trans (radialInv_zero hc).symm)
    norm_num at this
  have hz' : z ∈ radialDomain W' T := hU T le_rfl ▸ hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', hy'⟩ := hz'
  have hyy : EqOn y y' (Icc 0 (T : ℝ)) := by
    intro v hv
    set t : ℝ≥0 := ⟨v, hv.1⟩
    have ht : t ≤ T := by show v ≤ (T : ℝ); exact hv.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (dom_maps hW hW' (hU t ht)).2 ⟨y, N21_3.diskSol_restrict hy ht⟩
    rw [h1, h2] at hd
    exact hd
  have hmem : (u : ℝ) ∈ Icc 0 (T : ℝ) := ⟨u.coe_nonneg, by exact_mod_cast hu⟩
  have d1 := hy.2.2 u hmem
  have d2 := (hy'.2.2 u hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (T : ℝ)) u := uniqueDiffOn_Icc (show (0 : ℝ) < (T : ℝ) by exact_mod_cast hT) u hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, Real.toNNReal_coe] at heq
  have hyu : y u ≠ 0 := by
    have hu' := N21_3.radialMap_eq_of_le hy hu
    have hcu := contW₀ hW u
    have hzu : z ∈ radialDomain W u := ⟨y, N21_3.diskSol_restrict hy hu⟩
    intro h0
    rw [h0, ← RadGen.radialMap_zero hcu] at hu'
    exact hz0 ((radialMap_conformal hcu).2.injOn hzu (RadGen.zero_mem_radialDomain hcu) hu')
  have hq := mul_left_cancel₀ hyu heq
  have hyD : ‖y u‖ < 1 := mem_ball_zero_iff.1 (hy.2.1 hmem)
  have hc1 : ‖y u * cis (-W u)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hyD
  have hc2 : ‖y u * cis (-W' u)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hyD
  exact mul_left_cancel₀ hyu (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

/-- **Equal domains up to `T` give equal drivers up to `T`.** -/
theorem drv_eq (hW : Continuous W) (hW' : Continuous W') (h0 : W 0 = W' 0) {T : ℝ≥0}
    (hU : ∀ t ≤ T, radialDomain W t = radialDomain W' t) {u : ℝ≥0} (hu : u ≤ T) : W u = W' u := by
  rcases (zero_le : 0 ≤ T).eq_or_lt with h1 | hT
  · rw [le_antisymm (hu.trans h1.ge) zero_le, h0]
  have hm : Continuous fun x : ℝ => min x.toNNReal T := continuous_real_toNNReal.min continuous_const
  have key := N24_5.eq_of_cis_comp (f := fun x : ℝ => -W (min x.toNNReal T))
    (g := fun x : ℝ => -W' (min x.toNNReal T)) (hW.comp hm).neg (hW'.comp hm).neg
    (fun x => cis_of_dom hW hW' hT hU (min_le_right _ _)) (by simp [h0])
  have h1 := congrFun key (u : ℝ)
  simp only [Real.toNNReal_coe, min_eq_left hu] at h1
  exact neg_injective h1

end IGBlueprint.Lib.N49_1Fin
