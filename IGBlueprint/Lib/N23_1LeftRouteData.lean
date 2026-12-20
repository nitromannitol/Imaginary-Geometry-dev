import IGBlueprint.Lib.N23_1RightRouteData
import IGBlueprint.Lib.N23_1FrontierReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The actual leftward last-contact route preserves the periodic invariant
by applying the rightward theorem to the reflected driver and force gap. -/
theorem PeriodicFrontier.left_step_of_last_contact {W g : Angle} {s t τ : ℝ≥0}
    (h : PeriodicFrontier W g s) (hW : Continuous W)
    (hg : ∀ r ≤ s+t, diskGenerated W r)
    (hgen : ∀ r ≤ t, diskGenerated (RadSew.shiftW W s) r)
    (hτ : 0 < τ) (hτt : τ < t)
    (hc : ContinuousOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hL : ContinuousOn (radialCoverTip (RadSew.shiftW W s)) (Icc 0 t))
    (hi : InjOn (radialTip (RadSew.shiftW W s)) (Icc 0 t))
    (hτreal : (radialCoverTip (RadSew.shiftW W s) τ).im = 0)
    (hτleft : (radialCoverTip (RadSew.shiftW W s) τ).re < W s)
    (hcap : ∀ r ≤ t, |(radialCoverTip (RadSew.shiftW W s) r).re-W s| < π/4)
    (hreal : ∀ r ≤ τ, (radialCoverTip (RadSew.shiftW W s) r).im = 0 →
      (radialCoverTip (RadSew.shiftW W s) r).re ∈ Icc (radialCoverTip (RadSew.shiftW W s) τ).re (W s))
    (hTail : ∀ r ∈ Ioc τ t, 0 < (radialCoverTip (RadSew.shiftW W s) r).im)
    (hphys : ∀ r ≤ τ, dist (radialTip (RadSew.shiftW W s) r) (cis (W s)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv (RadSew.shiftW W s) t z-z‖ ≤ ε)
    (haccess : ∀ r ∈ Ioc 0 t, (radialCoverTip (RadSew.shiftW W s) r).im = 0 →
      W s-2*π < (radialCoverTip (RadSew.shiftW W s) r).re ∧
      (radialCoverTip (RadSew.shiftW W s) r).re < W s+g s-2*π)
    (hgap : g s ∈ Icc (0 : ℝ) (2*π)) (hendgap : g (s+t) ∈ Ioo (0 : ℝ) (2*π))
    (hforce : radialCoverInv (RadSew.shiftW W s) t ((W (s+t)+g (s+t)-2*π : ℝ) : ℂ) =
      radialCoverTip (RadSew.shiftW W s) τ) :
    PeriodicFrontier W g (s+t) := by
  let U := RadSew.shiftW W s
  let V : Angle := fun r => -W r
  let f : Angle := fun r => 2*π-g r
  let Z := RadSew.shiftW V s
  have hUc := RadSew.continuous_shiftW hW s
  have hVg (r : ℝ≥0) (hr : r ≤ s+t) : diskGenerated V r := diskGenerated_neg hW hg hr
  have hZg (r : ℝ≥0) (hr : r ≤ t) : diskGenerated Z r := diskGenerated_neg hUc hgen hr
  have htip (r : ℝ≥0) (hr : r ≤ t) : radialTip Z r = conj (radialTip U r) :=
    N20_2.radialTip_neg (hgen r hr) (hZg r hr)
  have htipL (r : ℝ≥0) (hr : r ≤ t) : radialCoverTip Z r = -conj (radialCoverTip U r) :=
    radialCoverTip_neg hUc hgen hr
  have hc' : ContinuousOn (radialTip Z) (Icc 0 t) :=
    (Complex.continuous_conj.comp_continuousOn hc).congr (fun r hr => htip r hr.2)
  have hL' : ContinuousOn (radialCoverTip Z) (Icc 0 t) :=
    (Complex.continuous_conj.comp_continuousOn hL).neg.congr (fun r hr => htipL r hr.2)
  have hi' : InjOn (radialTip Z) (Icc 0 t) := by
    intro r hr q hq he
    apply hi hr hq
    rw [htip r hr.2,htip q hq.2] at he
    exact Complex.conjCLE.injective he
  have him (r : ℝ≥0) (hr : r ≤ t) : (radialCoverTip Z r).im = (radialCoverTip U r).im := by
    rw [htipL r hr]; simp
  have hre (r : ℝ≥0) (hr : r ≤ t) : (radialCoverTip Z r).re = -(radialCoverTip U r).re := by
    rw [htipL r hr]; simp
  have hτreal' : (radialCoverTip Z τ).im = 0 := (him τ hτt.le).trans hτreal
  have hτright' : V s < (radialCoverTip Z τ).re := by rw [hre τ hτt.le]; exact neg_lt_neg hτleft
  have hcap' (r : ℝ≥0) (hr : r ≤ t) : |(radialCoverTip Z r).re-V s| < π/4 := by
    rw [hre r hr,show V s = -W s from rfl,neg_sub_neg,abs_sub_comm]
    exact hcap r hr
  have hreal' (r : ℝ≥0) (hr : r ≤ τ) (hh : (radialCoverTip Z r).im = 0) :
      (radialCoverTip Z r).re ∈ Icc (V s) (radialCoverTip Z τ).re := by
    rw [him r (hr.trans hτt.le)] at hh
    obtain ⟨hl,hu⟩ := hreal r hr hh
    rw [hre r (hr.trans hτt.le),hre τ hτt.le]
    exact ⟨neg_le_neg hu,neg_le_neg hl⟩
  have hTail' (r : ℝ≥0) (hr : r ∈ Ioc τ t) : 0 < (radialCoverTip Z r).im := by
    rw [him r hr.2]; exact hTail r hr
  have hphys' (r : ℝ≥0) (hr : r ≤ τ) : dist (radialTip Z r) (cis (V s)) < 1/2 := by
    rw [htip r (hr.trans hτt.le),show V s = -W s from rfl,N20_2.cis_neg_eq_conj,Complex.dist_conj_conj]
    exact hphys r hr
  have hnear' (z : ℂ) (hz : z ∈ D) : ‖radialInv Z t z-z‖ ≤ ε := by
    change ‖radialInv (fun r => -U r) t z-z‖ ≤ ε
    rw [radialInv_neg_interior hUc hz]
    have he : conj (radialInv U t (conj z))-z = conj (radialInv U t (conj z)-conj z) := by
      rw [map_sub,Complex.conj_conj]
    rw [he,Complex.norm_conj]
    exact hnear _ (by simpa only [D,mem_ball_zero_iff,Complex.norm_conj] using hz)
  have haccess' : RightAccess V f s t := by
    intro r hr hh
    change (radialCoverTip Z r).im = 0 at hh
    rw [him r hr.2] at hh
    obtain ⟨hl,hu⟩ := haccess r hr hh
    change V s+f s < (radialCoverTip Z r).re ∧ (radialCoverTip Z r).re < V s+2*π
    rw [hre r hr.2]
    dsimp [V,f]
    exact ⟨by linarith,by linarith⟩
  have hgap' : f s ∈ Icc (0 : ℝ) (2*π) := ⟨by dsimp [f]; linarith [hgap.2],by dsimp [f]; linarith [hgap.1]⟩
  have hendgap' : f (s+t) ∈ Ioo (0 : ℝ) (2*π) := ⟨by dsimp [f]; linarith [hendgap.2],by dsimp [f]; linarith [hendgap.1]⟩
  have hforce' : radialCoverInv Z t (V (s+t)+f (s+t) : ℝ) = radialCoverTip Z τ := by
    change radialCoverInv (fun r => -U r) t _ = _
    rw [radialCoverInv_neg hUc hgen le_rfl (by simp),htipL τ hτt.le]
    congr 2
    have he : -conj ((V (s+t)+f (s+t) : ℝ) : ℂ) = ((W (s+t)+g (s+t)-2*π : ℝ) : ℂ) := by
      simp only [Complex.conj_ofReal,←Complex.ofReal_neg]
      congr 1; dsimp [V,f]; ring
    rw [he]
    exact hforce
  have hdata := rightStepData_of_last_contact (W := V) (g := f) hW.neg hZg hτ hτt hc' hL' hi'
    hτreal' hτright' hcap' hreal' hTail' hphys' hε hnear' haccess' hendgap' hforce'
  have h' : PeriodicFrontier V f s := h.neg hW (fun r hr => hg r (hr.trans (le_add_right le_rfl)))
  have hs := h'.right_step hW.neg hVg hZg hgap' hdata
  have hz := hs.neg hW.neg hVg
  simpa [V,f] using hz

end IGBlueprint.Lib.N23_1
