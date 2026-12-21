import IGBlueprint.Lib.N4_1PassiveRead
import IGBlueprint.Lib.N4_1PassiveConjugation


/-! The Möbius coefficients and passive clock depend only on the
passive read up to the current capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal
open InteractingSLE Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_coefficients_congr {a : ℝ} {w v v' : ℝ≥0 → ℝ} {t : ℝ≥0}
    (he : ∀ u ≤ t, v u = v' u) :
    alpha a w v t = alpha a w v' t ∧ beta a w v t = beta a w v' t ∧
    clk (rate a w v) t = clk (rate a w v') t ∧ mobC a w v t = mobC a w v' t := by
  have hα : ∀ s : ℝ≥0, s ≤ t → alpha a w v s = alpha a w v' s := by
    intro s hs
    have hI : (∫ u in (0 : ℝ)..s, (gap w v u^2)⁻¹) = ∫ u in (0 : ℝ)..s, (gap w v' u^2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le s.coe_nonneg] at hu
      change (gap w v u^2)⁻¹ = (gap w v' u^2)⁻¹
      rw [gap,gap,he _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hs)]
    rw [alpha,alpha,hI]
  have hβ : beta a w v t = beta a w v' t := by
    have hI : (∫ u in (0 : ℝ)..t, alpha a w v u / gap w v u^3) = ∫ u in (0 : ℝ)..t, alpha a w v' u / gap w v' u^3 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      have h := hα u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
      rw [Real.coe_toNNReal _ hu.1] at h
      change alpha a w v u / gap w v u^3 = alpha a w v' u / gap w v' u^3
      rw [h,gap,gap,he _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
    rw [beta,beta,hI]
  have hclock : clk (rate a w v) t = clk (rate a w v') t := by
    unfold clk
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    have h := hα u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [Real.coe_toNNReal _ hu.1] at h
    change rate a w v u = rate a w v' u
    rw [rate,rate,h,gap,gap,he _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  refine ⟨hα t le_rfl,hβ,hclock,?_⟩
  funext z
  rw [mobC,mobC,hα t le_rfl,hβ,Real.toNNReal_coe,he t le_rfl]

theorem passiveRead_coefficients_eq {a : ℝ} {w vk : ℝ≥0 → ℝ} {T : ℝ≥0∞} {t : ℝ≥0}
    (hP : PullData w vk a T) (hW : Continuous w) (ht : (t : ℝ≥0∞) < T) :
    alpha a w (passiveRead a w) t = alpha a w vk t ∧
    beta a w (passiveRead a w) t = beta a w vk t ∧
    clk (rate a w (passiveRead a w)) t = clk (rate a w vk) t ∧
    mobC a w (passiveRead a w) t = mobC a w vk t :=
  passive_coefficients_congr fun u hu => passiveRead_eq_of_pullData hP hW ((ENNReal.coe_le_coe.2 hu).trans_lt ht)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_coefficients_congr
#print axioms IGBlueprint.Lib.N4_1.passiveRead_coefficients_eq


/-! The actual retargeted moving hull is read entirely in old time
by original interior Loewner maps and the canonical passive read. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_obstacle_point_eq {w vk : ℝ≥0 → ℝ} (hw : Continuous w) {a : ℝ} {T S : ℝ≥0}
    (hTS : T < S) (hP : PullData w vk a (S : ℝ≥0∞)) {V : ℝ → ℝ}
    (hVeq : ∀ r ∈ Icc 0 (clk (rate a w vk) T), V r = newDrv a w vk r.toNNReal)
    (hhullT : fwdHull V (clk (rate a w vk) T) = Sec7.targetChange a '' fwdHull (fun s : ℝ => w s.toNNReal) T)
    {K : Set ℂ} (hK : IsHPHull K) (hd : Disjoint K (fwdHull V (clk (rate a w vk) T))) :
    ∀ z ∈ K, mobC a w (passiveRead a w) T (gmap (fun s : ℝ => w s.toNNReal) T (Sec7.targetChangeInv a z)) =
      gmap V (clk (rate a w vk) T) z := by
  let W := fun s : ℝ => w s.toNNReal
  have he : (fun t : ℝ≥0 => W t) = w := by funext t; simp [W]
  have hP' : PullData (fun t : ℝ≥0 => W t) vk a (S : ℝ≥0∞) := he.symm ▸ hP
  have hVeq' : ∀ r ∈ Icc 0 (clk (rate a (fun t : ℝ≥0 => W t) vk) T), V r = newDrv a (fun t : ℝ≥0 => W t) vk r.toNNReal := by rwa [he]
  have hhull' : fwdHull V (clk (rate a (fun t : ℝ≥0 => W t) vk) T) = Sec7.targetChange a '' fwdHull W T := by rwa [he]
  obtain ⟨-,-,hconj⟩ := actual_passive_conjugation hTS hP' hVeq' hhull' le_rfl
  have hc := (passiveRead_coefficients_eq hP hw (ENNReal.coe_lt_coe.2 hTS)).2.2.2
  intro z hz
  have hzH := hK.1 hz
  have hzne : z ≠ -1 := fun h => by rw [h] at hzH; exact absurd (show 0 < (-1 : ℂ).im from hzH) (by simp)
  let p := Sec7.targetChangeInv a z
  have hpH : p ∈ H := Sec7.targetChangeInv_mem_H hP.pos hzH
  have hψ : Sec7.targetChange a p = z := Sec7.targetChange_targetChangeInv hP.pos.ne' hzne
  have hp : p ∈ H \ fwdHull W T := by
    refine ⟨hpH,?_⟩
    intro h
    exact Set.disjoint_left.1 hd hz (hhullT.symm ▸ ⟨p,h,hψ⟩)
  have h := hconj p hp
  rw [he,hψ] at h
  rw [hc]
  exact h.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_obstacle_point_eq
