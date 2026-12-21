import IGBlueprint.Lib.N4_1PassiveReadCoefficients
import IGBlueprint.Lib.N4_1PassiveConjugation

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
