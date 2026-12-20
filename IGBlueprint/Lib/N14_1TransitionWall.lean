import IGBlueprint.Lib.N14_1TransitionBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The real boundary reading of a common-cap transition is continuous and
strictly increasing on the full closed diameter. Exact ray preservation
fixes the orientation on the two sides of the root. -/
theorem transition_wall_data {F : SphereMap} {ρ : ℝ} (hρ : 0 < ρ)
    (hFcont : ContinuousOn F (closure (pt '' halfDisk ρ)))
    (hFinj : InjOn F (closure (pt '' halfDisk ρ))) (hF0 : F (pt 0) = pt 0)
    (hray : ∀ side : Side, ∀ x ∈ Icc (-ρ) ρ, x ∈ side.ray →
      ∃ y ∈ side.ray, F (realPt x) = realPt y) :
    let W := fun x : ℝ => (value (F (realPt x))).re
    ContinuousOn W (Icc (-ρ) ρ) ∧ StrictMonoOn W (Icc (-ρ) ρ) ∧ W 0 = 0 ∧
      ∀ x ∈ Icc (-ρ) ρ, F (realPt x) = realPt (W x) := by
  intro W
  let K := closure (pt '' halfDisk ρ)
  let I := Icc (-ρ) ρ
  have hpt : MapsTo realPt I K := by
    intro x hx
    change realPt x ∈ closure (pt '' halfDisk ρ)
    rw [N6_3Nest.closure_semi hρ]
    exact ⟨(x : ℂ),⟨by simp,by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.2 hx⟩,rfl⟩
  have hW0 : W 0 = 0 := by change (value (F (pt 0))).re = 0; rw [hF0]; rfl
  have hWray (side : Side) (x : ℝ) (hx : x ∈ I) (hs : x ∈ side.ray) :
      W x ∈ side.ray ∧ F (realPt x) = realPt (W x) := by
    obtain ⟨y,hy,he⟩ := hray side x hx hs
    have he' : W x = y := by dsimp [W]; rw [he]; rfl
    rw [he']; exact ⟨hy,he⟩
  have hW (x : ℝ) (hx : x ∈ I) : F (realPt x) = realPt (W x) := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact (hWray .left x hx (by change 0 < -1*x; linarith)).2
    · rw [hW0]; exact hF0
    · exact (hWray .right x hx (by change 0 < 1*x; linarith)).2
  have hRp : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hFc : ContinuousOn (F ∘ realPt) I := hFcont.comp hRp.continuousOn hpt
  have hWc : ContinuousOn W I := by
    intro x hx
    have hv : ContinuousAt value (F (realPt x)) := by rw [hW x hx]; exact SphereRiemann.continuousAt_value _
    have hv' : ContinuousWithinAt (fun t => value (F (realPt t))) I x :=
      hv.comp_continuousWithinAt (f := F ∘ realPt) (hFc x hx)
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt hv'
  have hWi : InjOn W I := by
    intro x hx y hy he
    apply Complex.ofReal_injective
    apply OnePoint.coe_injective
    apply hFinj (hpt hx) (hpt hy)
    rw [hW x hx,hW y hy,he]
  have hab : -ρ ≤ ρ := by linarith
  have hneg := (hWray .left (-ρ) ⟨le_rfl,hab⟩ (by change 0 < -1 * -ρ; linarith)).1
  have hpos := (hWray .right ρ ⟨hab,le_rfl⟩ (by change 0 < 1*ρ; linarith)).1
  change 0 < -1*W (-ρ) at hneg
  change 0 < 1*W ρ at hpos
  have hend : W (-ρ) < W ρ := by linarith
  exact ⟨hWc,ContinuousOn.strictMonoOn_of_injOn_Icc hab hend.le hWc hWi,hW0,hW⟩

end IGBlueprint.Lib.N14_1
