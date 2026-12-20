import IGBlueprint.Lib.N14_1LocalCalibration

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- The actual transition between matched full free-side pocket charts
has a continuous argument lift with zero boundary limit on a smaller
common launch cap, including at the shared root. -/
theorem exists_calibrated_pocket_transition {c d : Curve} {p q : Pocket}
    (hc : N4_5I.Good c) (hd : N4_5I.Good d) (hp : p.ofChord c) (hq : q.ofChord d)
    (hside : p.side = q.side) (havc : Disjoint c.realTrace p.side.ray)
    (havd : Disjoint d.realTrace q.side.ray) {r ρ : ℝ} (hρ : 0 < ρ)
    (htrace : c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r)
    (hcap : localCoord p.chart '' halfDisk ρ ⊆ points q.dom)
    (hsmall : MapsTo p.chart (closure (pt '' halfDisk ρ)) (ball (pt 0) r)) :
    let F := InverseOn q.chart (closure half) ∘ p.chart
    ∃ δ > 0, δ < ρ ∧ ∃ a : ℂ → ℝ, Lift (halfDisk δ) (localCoord F) a ∧
      ∀ t ∈ Ioo (-δ) δ, Tendsto a (𝓝[halfDisk δ] (t : ℂ)) (𝓝 0) := by
  intro F
  have hpf := first_last hc.1 hc.2.1 hc.2.2.1 hp havc
  have hqf := first_last hd.1 hd.2.1 hd.2.2.1 hq havd
  have hp0 : p.entry = pt 0 := by unfold Pocket.entry; rw [hp.2.2.2.2.1.1.2.1,hpf.1,hc.2.1]
  have hq0 : q.entry = pt 0 := by unfold Pocket.entry; rw [hq.2.2.2.2.1.1.2.1,hqf.1,hd.2.1]
  have hp1 : p.exit = pole := by unfold Pocket.exit; rw [hp.2.2.2.2.1.1.2.2,hpf.2,hc.2.2.1]
  have hq1 : q.exit = pole := by unfold Pocket.exit; rw [hq.2.2.2.2.1.1.2.2,hqf.2,hd.2.2.1]
  obtain ⟨hFcont,hFinj,hFmaps,hFS,hF0,hFpole,hFdiff,hFrestore⟩ :=
    pocket_transition_of_cap hp hq hρ hcap (hp0.trans hq0.symm) (hp1.trans hq1.symm)
  let V := QuantumZipper.Hbar ∩ ball (0 : ℂ) ρ
  let K := closure (pt '' halfDisk ρ)
  have hpt : MapsTo pt V K := by
    intro z hz
    change pt z ∈ closure (pt '' halfDisk ρ)
    rw [N6_3Nest.closure_semi hρ]
    exact ⟨z,⟨hz.1,(show ‖z‖ < ρ from by simpa only [Metric.mem_ball,dist_zero_right] using hz.2).le⟩,rfl⟩
  have hFfinite (z : ℂ) (hz : z ∈ V) : F (pt z) ≠ pole := fun he => hFpole ⟨pt z,hpt hz,he⟩
  have hrestore (z : ℂ) (hz : z ∈ V) : pt (localCoord F z) = F (pt z) := N17_2Chart.pt_value (hFfinite z hz)
  have hcont : ContinuousOn (localCoord F) V := by
    intro z hz
    have h₁ : ContinuousWithinAt (fun z => F (pt z)) V z :=
      (hFcont (pt z) (hpt hz)).comp OnePoint.continuous_coe.continuousWithinAt hpt
    have h₂ : ContinuousAt value (F (pt z)) := by
      rw [← hrestore z hz]
      exact SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => F (pt z)) h₂ h₁
  have hinj : InjOn (localCoord F) V := by
    intro z hz y hy he
    apply OnePoint.coe_injective
    apply hFinj (hpt hz) (hpt hy)
    change F (pt z) = F (pt y)
    rw [← hrestore z hz,← hrestore y hy,he]
  have hmaps : MapsTo (localCoord F) (halfDisk ρ) H := by
    intro z hz
    obtain ⟨y,hy,he⟩ := hFS (show pt z ∈ pt '' halfDisk ρ from ⟨z,hz,rfl⟩)
    change pt y = F (pt z) at he
    have he' : localCoord F z = y := by change value (F (pt z)) = y; rw [← he]; rfl
    rw [he']; exact hy
  have hreal (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hzi : z.im = 0) : (localCoord F z).im = 0 := by
    let x := z.re
    have he : (x : ℂ) = z := by apply Complex.ext <;> simp [x,hzi]
    have hx : x ∈ Icc (-ρ) ρ := by
      rw [← he,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hz
      exact ⟨hz.1.le,hz.2.le⟩
    by_cases hx0 : x = 0
    · have hz0 : z = 0 := by rw [← he,hx0,Complex.ofReal_zero]
      rw [hz0]
      change (value (F (pt 0))).im = 0
      change F (pt 0) = pt 0 at hF0
      rw [hF0]; rfl
    · have hside' : ∃ side : Side, x ∈ side.ray := by
        rcases lt_or_gt_of_ne hx0 with h | h
        · exact ⟨.left,by change 0 < -1*x; linarith⟩
        · exact ⟨.right,by change 0 < 1*x; linarith⟩
      obtain ⟨side,hxside⟩ := hside'
      obtain ⟨y,hy,hFxy⟩ := pocket_transition_preserves_ray hc hd hp hq hside havc havd hρ htrace hcap hsmall hx hxside
      rw [← he]
      change (value (F (realPt x))).im = 0
      rw [show F (realPt x) = realPt y from hFxy]; rfl
  exact exists_calibrated_halfDisk hρ hFdiff hmaps hcont hinj hreal

end IGBlueprint.Lib.N14_1
