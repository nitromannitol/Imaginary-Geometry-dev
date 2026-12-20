import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N4_1ClosedInverseRealContact
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.WangWu.ReverseContactBdryChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE ConformalImage N4_1
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- The stopped forward map has a canonical holomorphic real extension
on a whole untouched left bank. Together with the active upper domain,
this gives one continuous injective chart with ordinary real order. -/
theorem forward_extension {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0<s) (hclear : ∀ y≤ -s,(y:ℂ)∉closure (fwdHull W t)) :
    let D := (H \ fwdHull W t) ∪ Complex.ofReal '' Iio (-s)
    let R := fun z=>reflectMapOut (fun z=>fwdMap W t z+(W t:ℂ)) z-(W t:ℂ)
    ContinuousOn R D ∧ InjOn R D ∧
      EqOn R (fwdMap W t) (H \ fwdHull W t) ∧
      (∀ y< -s,R y=fwdMap W t y ∧ (R y).im=0) ∧
      StrictMonoOn (fun y : ℝ=>(R y).re) (Iio (-s)) := by
  intro D R
  let Q := fun z=>fwdMap W t z+(W t:ℂ)
  have hmap := isMapOut_fwdMap hW hW0 ht
  have hK := isHPHull_fwdHull hW ht
  have hEq (z : ℂ) (hz : z∈H\fwdHull W t) : R z=fwdMap W t z := by
    change reflectMapOut Q z-(W t:ℂ)=_
    rw [reflectMapOut_of_pos Q hz.1]
    simp [Q]
  have hAlive (y : ℝ) (hy : y≤ -s) : ∃ v,QuantumZipper.IsForwardSol W (y:ℂ) t v :=
    Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht (hclear y hy) (by linarith)
  have hReal (y : ℝ) (hy : y< -s) : R y=fwdMap W t y ∧ (R y).im=0 := by
    obtain ⟨v,hv⟩ := hAlive y hy.le
    have hFe := fwdMap_eq_of_isForwardSol hW hv ⟨ht,le_rfl⟩
    haveI : (𝓝[QuantumZipper.H] (y:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H]; simp [Hbar])
    have hlim : Tendsto Q (𝓝[QuantumZipper.H] (y:ℂ)) (𝓝 (fwdMap W t y+(W t:ℂ))) := by
      rw [hFe]
      exact (tendsto_fwdMap_of_isForwardSol hW ht hv).add tendsto_const_nhds
    have hRe : R y=fwdMap W t y := by
      change reflectMapOut Q (y:ℂ)-(W t:ℂ)=_
      rw [reflectMapOut_of_eq Q (by simp),hlim.limUnder_eq,add_sub_cancel_right]
    refine ⟨hRe,?_⟩
    rw [hRe,hFe]
    exact im_eq_zero_of_isForwardSol_real hW hv ⟨ht,le_rfl⟩
  have hMono : StrictMonoOn (fun y : ℝ=>(R y).re) (Iio (-s)) := by
    intro y hy z hz hyz
    obtain ⟨v,hv⟩ := hAlive y hy.le
    obtain ⟨u,hu⟩ := hAlive z hz.le
    change (R y).re<(R z).re
    rw [(hReal y hy).1,(hReal z hz).1]
    exact WangWu.re_fwdMap_lt_re_fwdMap hW hW0 ht hyz (Or.inr (by linarith [show z< -s from hz])) hv hu
  have hc : ContinuousOn R D := by
    intro z hz
    rcases hz with hz|⟨y,hy,rfl⟩
    · have hloc := (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht).differentiableAt (hK.isOpen.mem_nhds hz)
      have he : R=ᶠ[𝓝 z] fwdMap W t := by
        filter_upwards [hK.isOpen.mem_nhds hz] with w hw
        exact hEq w hw
      exact (hloc.congr_of_eventuallyEq he).continuousAt.continuousWithinAt
    · obtain ⟨δ,hδ,hball⟩ := isOpen_iff.mp isClosed_closure.isOpen_compl _ (hclear y hy.le)
      have hdis : Disjoint (ball (y:ℂ) δ) (fwdHull W t) := disjoint_left.mpr fun z hz hK=>hball hz (subset_closure hK)
      have hd := (reflectMapOut_protected hK hmap hδ hdis).1.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (show 0<δ/2 by positivity)))
      exact (hd.sub_const _).continuousAt.continuousWithinAt
  have hi : InjOn R D := by
    intro z hz w hw he
    rcases hz with hz|⟨y,hy,rfl⟩ <;> rcases hw with hw|⟨u,hu,rfl⟩
    · rw [hEq z hz,hEq w hw] at he
      exact QuantumZipper.FwdHolo.injOn_fwdMap hW ht hz hw he
    · have him : 0<(R z).im := by rw [hEq z hz]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hz
      rw [he,(hReal u hu).2] at him
      exact False.elim (lt_irrefl _ him)
    · have him : 0<(R w).im := by rw [hEq w hw]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht hw
      rw [←he,(hReal y hy).2] at him
      exact False.elim (lt_irrefl _ him)
    · exact congrArg Complex.ofReal (hMono.injOn hy hu (congrArg Complex.re he))
  exact ⟨hc,hi,hEq,hReal,hMono⟩

end IGBlueprint.Lib.N15_4
