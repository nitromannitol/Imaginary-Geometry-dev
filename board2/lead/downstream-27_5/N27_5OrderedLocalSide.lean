import IGBlueprint.Meetings
import InteractingSLE.Spec.Supplement.S9BOrder

/-! Local one-sidedness of ordered proper completions. The test works
in the pullback of any small real straightening of the receiver,
including a straightening transported through the active conformal
chart after an earlier contact. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal

namespace IGBlueprint.Lib.N27_5OrderedLocalSide
open InteractingSLE InteractingSLE.Supp9B

/-- Along a local chart of a proper receiver, one of the two open
half-balls is entirely outside its closed left Jordan side. No
orientation choice of this local chart is needed for the conclusion. -/
theorem halfball_excluded_of_sides {K A B : Set ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hDis : Disjoint A B)
    (hSides : Kᶜ=A∪B) (hClosure : K⊆closure B)
    {E : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hE : ContinuousOn E (ball 0 r)) (hImage : E '' ball 0 r∈𝓝 (E 0))
    (hReal : ∀ z∈ball 0 r,E z∈K↔z.im=0) :
    (∀ z∈ball 0 r,0<z.im→E z∉(A∪K)) ∨
      (∀ z∈ball 0 r,z.im<0→E z∉(A∪K)) := by
  have hE0 : E 0∈K := (hReal 0 (mem_ball_self hr)).2 zero_im
  have hcl := hClosure hE0
  obtain ⟨V,hV,hVo,hV0⟩ := mem_nhds_iff.1 hImage
  obtain ⟨w,hwV,hwR⟩ := mem_closure_iff.1 hcl V hVo hV0
  obtain ⟨z,hz,hez⟩ := hV hwV
  have hzR : E z∈B := hez.symm ▸ hwR
  have hznon : z.im≠0 := by
    intro h
    have hK := (hReal z hz).2 h
    have hOff : E z∈Kᶜ := hSides.symm ▸ Or.inr hzR
    exact hOff hK
  let U := {z : ℂ | 0<z.im}∩ball 0 r
  let L := {z : ℂ | z.im<0}∩ball 0 r
  have hU : IsPreconnected (E '' U) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected.image E
      (hE.mono inter_subset_right)
  have hL : IsPreconnected (E '' L) :=
    ((convex_halfSpace_im_lt 0).inter (convex_ball 0 r)).isPreconnected.image E
      (hE.mono inter_subset_right)
  have hUS : E '' U⊆(K)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx.1.ne' ((hReal x hx.2).1 h)
  have hLS : E '' L⊆(K)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx.1.ne ((hReal x hx.2).1 h)
  have hExclude {C : Set ℂ} (hC : IsPreconnected C) (hsub : C⊆Kᶜ)
      (hHit : (C∩B).Nonempty) : ∀ w∈C,w∉A∪K := by
    have hC' : C⊆B :=
      hC.subset_left_of_subset_union hB hA hDis.symm
        (by rw [←union_comm,←hSides];exact hsub) hHit
    intro w hw he
    rcases he with he|he
    · exact disjoint_left.1 hDis he (hC' hw)
    · exact hsub hw he
  rcases lt_or_gt_of_ne hznon with hn|hp
  · exact Or.inr fun x hx hxI=>hExclude hL hLS ⟨E z,mem_image_of_mem _ ⟨hn,hz⟩,hzR⟩
      (E x) (mem_image_of_mem _ ⟨hxI,hx⟩)
  · exact Or.inl fun x hx hxI=>hExclude hU hUS ⟨E z,mem_image_of_mem _ ⟨hp,hz⟩,hzR⟩
      (E x) (mem_image_of_mem _ ⟨hxI,hx⟩)

theorem halfball_excluded {γ : ℝ≥0→ℂ}
    (hγ : IsProperCurve γ) (hγ0 : (γ 0).im=0)
    {E : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hE : ContinuousOn E (ball 0 r)) (hImage : E '' ball 0 r∈𝓝 (E 0))
    (hReal : ∀ z∈ball 0 r,E z∈seedRayClosure γ↔z.im=0) :
    (∀ z∈ball 0 r,0<z.im→E z∉closedLeftSide γ) ∨
      (∀ z∈ball 0 r,z.im<0→E z∉closedLeftSide γ) :=
  halfball_excluded_of_sides (isOpen_leftSide hγ) (isOpen_rightSide hγ)
    (disjoint_leftSide_rightSide hγ hγ0) (compl_seedRayClosure_eq hγ hγ0)
    (seedRayClosure_subset_closure_rightSide hγ hγ0) hr hE hImage hReal

theorem halfball_excluded_right {γ : ℝ≥0→ℂ}
    (hγ : IsProperCurve γ) (hγ0 : (γ 0).im=0)
    {E : ℂ→ℂ} {r : ℝ} (hr : 0<r)
    (hE : ContinuousOn E (ball 0 r)) (hImage : E '' ball 0 r∈𝓝 (E 0))
    (hReal : ∀ z∈ball 0 r,E z∈seedRayClosure γ↔z.im=0) :
    (∀ z∈ball 0 r,0<z.im→E z∉closedRightSide γ) ∨
      (∀ z∈ball 0 r,z.im<0→E z∉closedRightSide γ) :=
  halfball_excluded_of_sides (isOpen_rightSide hγ) (isOpen_leftSide hγ)
    (disjoint_leftSide_rightSide hγ hγ0).symm
    ((compl_seedRayClosure_eq hγ hγ0).trans (union_comm _ _))
    (seedRayClosure_subset_closure_leftSide hγ hγ0) hr hE hImage hReal

/-- An available incoming traversal lying in the same closed Jordan
side near a later contact cannot switch in the local straightening. -/
theorem no_switch_of_halfball_exclusion {A : Set ℂ} {E : ℂ→ℂ} {r : ℝ}
    (hExclude : (∀ z∈ball 0 r,0<z.im→E z∉A) ∨
      (∀ z∈ball 0 r,z.im<0→E z∉A))
    {b : Passage} {f : Flattening} {t : ℝ} {e : Side}
    (hNear : ∀ᶠ u in 𝓝 t,f.F (b.pos u)∈ball 0 r)
    (hSide : ∀ᶠ u in 𝓝 t,E (f.F (b.pos u))∈A) :
    ¬f.switched e b t := by
  have hWeak : (∀ᶠ u in 𝓝 t,(f.F (b.pos u)).im≤0) ∨
      ∀ᶠ u in 𝓝 t,0≤(f.F (b.pos u)).im := by
    rcases hExclude with hp|hn
    · left
      filter_upwards [hNear,hSide] with u hu hs
      exact le_of_not_gt fun h=>hp _ hu h hs
    · right
      filter_upwards [hNear,hSide] with u hu hs
      exact le_of_not_gt fun h=>hn _ hu h hs
  intro hh
  cases e <;> rcases hWeak with hw|hw
  · exact (not_frequently.2 ((hw.filter_mono nhdsWithin_le_nhds).mono fun _ hu=>by
      simp [Flattening.height,Side.sign] <;> linarith)) hh.1
  · exact (not_frequently.2 ((hw.filter_mono nhdsWithin_le_nhds).mono fun _ hu=>by
      simp [Flattening.height,Side.sign,Side.opp] <;> linarith)) hh.2
  · exact (not_frequently.2 ((hw.filter_mono nhdsWithin_le_nhds).mono fun _ hu=>by
      simp [Flattening.height,Side.sign,Side.opp] <;> linarith)) hh.2
  · exact (not_frequently.2 ((hw.filter_mono nhdsWithin_le_nhds).mono fun _ hu=>by
      simp [Flattening.height,Side.sign] <;> linarith)) hh.1

end IGBlueprint.Lib.N27_5OrderedLocalSide

#print axioms IGBlueprint.Lib.N27_5OrderedLocalSide.halfball_excluded
#print axioms IGBlueprint.Lib.N27_5OrderedLocalSide.halfball_excluded_right
#print axioms IGBlueprint.Lib.N27_5OrderedLocalSide.no_switch_of_halfball_exclusion
