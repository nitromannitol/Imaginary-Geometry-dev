import IGBlueprint.Lib.N28_2OpeningNoPause
import IGBlueprint.Lib.N28_2ActualEarlyFlank
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open N29_1

/-- The canonical early charged contact of the genuine opening
after a closed return forces the charged old-circle angle clock
to start along the early forward flank. Its actual capacity
coordinate is bounded by the observed compact exit. -/
theorem actual_opening_early_flank {a : PlaneRay} {u s T : ℝ} (hg : a.geometricTo T)
    (hc : a.closes u s) (hsT : s<T) {A : Passage}
    (hI : Icc u T⊆A.I) (hA : ContinuousOn A.pos A.I)
    (hPos : EqOn A.pos a.η (Icc u T)) (hArc : A.localArc s)
    {w v ρ : ℝ} {z : ℂ} {R b : ℝ}
    (hR : 0<R) (hz : 8*R<z.im) (hw : cis w=cis (a.w s))
    (hTime : let o := PlaneTurn.before w v ρ z R b
      (o.time (a.inward s):ℝ)≤T-s)
    (hEnd : let o := PlaneTurn.before w v ρ z R b
      ‖o.inv ((a.inward s).tip (o.time (a.inward s)))‖=o.R)
    (hEarly : let o := PlaneTurn.before w v ρ z R b
      let e := if a.X s=0 then Side.left else Side.right
      ∀ ε : ℝ,0<ε→∃ t∈Ioo (0:ℝ) (min 1 ε),(o.cut (a.inward s)).run t∈e.physicalRay) :
    let e := if a.X s=0 then Side.left else Side.right
    ∀ ε>0,∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
      pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x))) := by
  let o := PlaneTurn.before w v ρ z R b
  have hz' : 0<z.im := by linarith
  have hF0 : o.f 0=cis w := by
    have hz0 : z≠0 := fun he=>by simp [he] at hz'
    change cis w*star z/z*(0-z)/(0-star z)=cis w
    field_simp [hz0,star_ne_zero.2 hz0]
    ring
  have hTip0 : (a.inward s).tip 0=cis (a.w s) := by
    have hD := ((hg.2.2.2 s hsT.le).2.2.2 0 (by simpa using hsT.le)).1
    rw [Radial.tip,N20_2.radialTip_time_zero hD]
    simp [PlaneRay.inward]
  have hTip : (a.inward s).tip 0=o.f 0 := by rw [hTip0,hF0,hw]
  obtain ⟨hτ,hCont,h0,hNo⟩ := actual_opening_no_pause hg hR hz' hsT hTime hTip hEnd hArc
    (hPos.mono (Icc_subset_Icc hc.1.le le_rfl))
  have hHit := actual_opening_charged_hit hsT hτ hCont h0 hNo hEarly
  exact actual_early_flank hg hc hsT hI hA hPos hArc hR hz hw hHit

end IGBlueprint.Lib.N28_2
