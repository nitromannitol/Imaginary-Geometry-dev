import IGBlueprint.Lib.N25_6OldAnchorReflect
import IGBlueprint.Lib.N25_6SlitExterior
import IGBlueprint.Lib.N59_2BoundaryFiberAnalytic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- An actual collar contains a non-tip point arbitrarily close to
its launch. The entire positive bank cannot collapse to the tip. -/
theorem exists_non_tip_right_anchor {F : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H)
    (hFc : ContinuousOn F (Hbar∩ball 0 r)) {p : ℂ} :
    ∃ R∈Ioo 0 r,F R≠p := by
  by_contra! h
  let x:=r/2
  let ρ:=r/4
  have hρ : 0<ρ := by dsimp [ρ];positivity
  have hB : ball (x:ℂ) ρ⊆ball 0 r := by
    intro w hw
    rw [mem_ball,dist_eq_norm,sub_zero]
    have h := norm_add_le (w-(x:ℂ)) (x:ℂ)
    rw [sub_add_cancel,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)] at h
    rw [mem_ball,dist_eq_norm] at hw
    dsimp [x,ρ] at *
    linarith
  apply N59_2.no_constant_boundary_interval hρ
    (hF.mono inter_subset_left) (hFi.mono inter_subset_left)
    (hFc.mono (inter_subset_inter_right _ hB)) (p:=p)
  intro w hw hwi
  have he : w=(w.re:ℂ) := Complex.ext rfl (by simpa using hwi)
  rw [he]
  apply h
  rw [he,mem_ball,dist_eq_norm,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt] at hw
  dsimp [x,ρ] at hw
  exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

/-- The same protected old physical collar yields actual positive
circle representatives throughout a compact interval of later cuts. -/
theorem surviving_anchor_track {e : PlaneRay} (he : e.generated)
    {s t R r : ℝ} (hr : 0<r) {f : ℂ→ℂ}
    (hfd : DifferentiableOn ℂ f (ball (R:ℂ) r∩H))
    (hE : ∀ u∈Icc s t,MapsTo f (ball (R:ℂ) r∩H) (e.exterior u))
    (hBank : ∀ u∈Icc s t,∀ a:ℝ,(a:ℂ)∈ball (R:ℂ) r→
      ∃ y∈pt '' e.trace u,Tendsto (pt∘f) (𝓝[H] (a:ℂ)) (𝓝 y))
    {y : Sph} (hy : Tendsto (pt∘f) (𝓝[H] (R:ℂ)) (𝓝 y))
    (hTip : ∀ u∈Icc s t,y≠pt (e.η u)) :
    ∃ g : ℝ→ℝ,(∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)∧
      (∀ u∈Icc s t,Tendsto (e.jCoord u∘f) (𝓝[H] (R:ℂ)) (𝓝[D] (cis (g u)))) := by
  have hOne (u:ℝ) (hu:u∈Icc s t) := old_anchor_reflection he hr hfd
    (hE u hu) (hBank u hu) hy (hTip u hu)
  let g (u:ℝ) := if hu:u∈Icc s t then Classical.choose (hOne u hu) else 0
  refine ⟨g,?_,?_⟩
  · intro u hu
    have hg : g u = Classical.choose (hOne u hu) := dif_pos hu
    rw [hg]; exact (Classical.choose_spec (hOne u hu)).1
  · intro u hu
    have hg : g u = Classical.choose (hOne u hu) := dif_pos hu
    rw [hg]; exact (Classical.choose_spec (hOne u hu)).2

end IGBlueprint.Lib.N25_6
