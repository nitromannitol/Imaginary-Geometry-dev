import IGBlueprint.Lib.N4_1PassiveBoundary
import IGBlueprint.Lib.N4_1PassiveAnchorRead
import InteractingSLE.Spec.Zhan.TargetChangeProcessWord

/-! At every original time the live real interval maps into the
retargeted live real interval, on the side of the passive pole. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passive_interval_mapsTo {a l r : ℝ} (ha : 0 < a) {t : ℝ} {w vk : ℝ≥0 → ℝ}
    (hr : r < vk t.toNNReal) :
    MapsTo (mobC a w vk t) (Complex.ofReal '' Icc l r)
      (Complex.ofReal '' Icc (mob a w vk t l) (mob a w vk t r)) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mobC_ofReal]
  exact ⟨_,⟨mob_le_mob_left ha hx.1 (hx.2.trans_lt hr),mob_le_mob_left ha hx.2 hr⟩,rfl⟩

theorem passive_interval_actual {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {a l r : ℝ} (ha : 0 < a) (hlr : l < r) (hra : r < a) {vk : ℝ≥0 → ℝ}
    {T : ℝ≥0} {S : ℝ≥0∞} (hP : PullData (fun t => W t) vk a S) (hTS : (T : ℝ≥0∞) < S)
    {C : ℝ} (hC : 0 ≤ C) {uL uR uA vL vR : ℝ → ℂ}
    (huL : IsForwardSol W (l : ℂ) T uL) (huR : IsForwardSol W (r : ℂ) T uR)
    (huA : IsForwardSol W (a : ℂ) T uA)
    (hvL : IsForwardSol V (Sec7.targetChangeReal a l : ℂ) C vL)
    (hvR : IsForwardSol V (Sec7.targetChangeReal a r : ℂ) C vR)
    (heq : ∀ z ∈ H \ fwdHull W T, gmap V C (Sec7.targetChange a z) = mobC a (fun t => W t) vk T (gmap W T z)) :
    let L := (gmap W T l).re
    let R := (gmap W T r).re
    let L' := (gmap V C (Sec7.targetChangeReal a l)).re
    let R' := (gmap V C (Sec7.targetChangeReal a r)).re
    L < R ∧ R < vk T ∧
      (mob a (fun t => W t) vk T L = L') ∧ (mob a (fun t => W t) vk T R = R') ∧
      MapsTo (mobC a (fun t => W t) vk T) (Complex.ofReal '' Icc L R) (Complex.ofReal '' Icc L' R') := by
  intro L R L' R'
  have htI : (T : ℝ) ∈ Icc 0 (T : ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have horder : ∀ p q : ℝ, p < q → ∀ u v, IsForwardSol W (p : ℂ) T u → IsForwardSol W (q : ℂ) T v →
      (gmap W T p).re < (gmap W T q).re := by
    intro p q hp u v hu hv
    rw [gmap,gmap,fwdMap_eq_of_isForwardSol hW hu htI,fwdMap_eq_of_isForwardSol hW hv htI,add_re,add_re]
    linarith [Zhan.re_lt_re_of_isForwardSol hW hp hu hv htI]
  have hLR : L < R := horder l r hlr _ _ huL huR
  have hRA : R < vk T := by
    rw [show vk T = (gmap W T a).re from congrArg Complex.re (pullData_eq_anchor_gmap hW hP hTS huA)]
    exact horder r a hra _ _ huR huA
  have hreal : ∀ (p : ℝ) (u : ℝ → ℂ), IsForwardSol W (p : ℂ) T u → gmap W T p = ((gmap W T p).re : ℂ) := by
    intro p u hu
    apply Complex.ext (by simp)
    rw [gmap,add_im,ofReal_im,add_zero,ofReal_im,fwdMap_eq_of_isForwardSol hW hu htI,im_eq_zero_of_isForwardSol_real hW hu htI]
  have hcont : ∀ p : ℝ, (gmap W T p).re < vk T → ContinuousAt (mobC a (fun t => W t) vk T) (gmap W T p) := by
    intro p hp
    unfold mobC
    apply continuousAt_const.add
    apply continuousAt_const.div (continuousAt_const.sub continuousAt_id)
    intro hzero
    have he := congrArg Complex.re (sub_eq_zero.1 hzero)
    simp only [ofReal_re,Real.toNNReal_coe] at he
    exact hp.ne he.symm
  have hLreal := hreal l uL huL
  have hRreal := hreal r uR huR
  have hL := passive_boundary_conjugation hW hV T.coe_nonneg hC ha (hlr.trans hra).ne huL hvL (hcont l (hLR.trans hRA)) heq
  have hR := passive_boundary_conjugation hW hV T.coe_nonneg hC ha hra.ne huR hvR (hcont r hRA) heq
  rw [hLreal,mobC_ofReal] at hL
  rw [hRreal,mobC_ofReal] at hR
  have hLe : mob a (fun t => W t) vk T L = L' := by simpa only [ofReal_re] using (congrArg Complex.re hL).symm
  have hRe : mob a (fun t => W t) vk T R = R' := by simpa only [ofReal_re] using (congrArg Complex.re hR).symm
  refine ⟨hLR,hRA,hLe,hRe,?_⟩
  rw [← hLe,← hRe]
  exact passive_interval_mapsTo ha (by simpa using hRA)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passive_interval_mapsTo
#print axioms IGBlueprint.Lib.N4_1.passive_interval_actual
