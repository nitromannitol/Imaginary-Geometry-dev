import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1PhysicalMarks

/-! A connector preserves the same physical ray invariant. Every
retained nonzero label off the enlarged trace comes from an original
mark, while the actual selected interval is fresh and strictly ordered. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Complex
open scoped Classical

namespace IGBlueprint.Lib.N42_1ConnectorProfile

open N42_1RayProfile

/-- Real coordinate after translation outside the traversed interval
has the same side relative to the old and new roots. -/
theorem same_side_outside {s : Side} {x y : ℝ} (hx : x∈s.ray)
    (h : x+y∉uIcc 0 y) : x+y∈s.ray := by
  cases s with
  | left =>
    have hx0 : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hxy : x+y<0 := by
      by_contra! hn
      apply h
      rw [uIcc_of_le (by linarith : 0≤y)]
      exact ⟨hn,by linarith⟩
    simpa [Side.ray,Side.sign] using hxy
  | right =>
    have hx0 : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hxy : 0<x+y := by
      by_contra! hn
      apply h
      rw [uIcc_of_ge (by linarith : y≤0)]
      exact ⟨by linarith,hn⟩
    simpa [Side.ray,Side.sign] using hxy

/-- A point of the new chart whose old coordinate is on the same side
lies outside the connector interval. -/
theorem outside_of_same_side {s : Side} {x y : ℝ} (hx : x∈s.ray) (hxy : x+y∈s.ray) :
    x+y∉uIcc 0 y := by
  intro h
  cases s with
  | left =>
    have hx0 : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hxy0 : x+y<0 := by simpa [Side.ray,Side.sign] using hxy
    by_cases hy : 0≤y
    · rw [uIcc_of_le hy] at h
      linarith [h.1]
    · rw [uIcc_of_ge (le_of_not_ge hy)] at h
      linarith [h.1]
  | right =>
    have hx0 : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hxy0 : 0<x+y := by simpa [Side.ray,Side.sign] using hxy
    by_cases hy : 0≤y
    · rw [uIcc_of_le hy] at h
      linarith [h.2]
    · rw [uIcc_of_ge (le_of_not_ge hy)] at h
      linarith [h.2]

/-- On the same surviving side, strict order is preserved by translation
of both real coordinates. -/
theorem translated_order {s : Side} {x x' y : ℝ} (hx : x∈s.ray) (hx' : x'∈s.ray)
    (hxy : x+y∈s.ray) (hlt : |x| < |x'|) : x'+y∈s.ray ∧ |x+y| < |x'+y| := by
  cases s with
  | left =>
    have hx0 : x<0 := by simpa [Side.ray,Side.sign] using hx
    have hx0' : x'<0 := by simpa [Side.ray,Side.sign] using hx'
    have hy0 : x+y<0 := by simpa [Side.ray,Side.sign] using hxy
    rw [abs_of_neg hx0,abs_of_neg hx0'] at hlt
    have hy0' : x'+y<0 := by linarith
    refine ⟨by simpa [Side.ray,Side.sign] using hy0',?_⟩
    rw [abs_of_neg hy0,abs_of_neg hy0'];linarith
  | right =>
    have hx0 : 0<x := by simpa [Side.ray,Side.sign] using hx
    have hx0' : 0<x' := by simpa [Side.ray,Side.sign] using hx'
    have hy0 : 0<x+y := by simpa [Side.ray,Side.sign] using hxy
    rw [abs_of_pos hx0,abs_of_pos hx0'] at hlt
    have hy0' : 0<x'+y := by linarith
    refine ⟨by simpa [Side.ray,Side.sign] using hy0',?_⟩
    rw [abs_of_pos hy0,abs_of_pos hy0'];linarith

/-- A finite connector with its selected fresh ray preserves the exact
free boundary profile. The trace is the original trace union the image
of the full traversed closed real interval. -/
theorem connector_profile {c d : Cursor} (hc : N42_1RayProfile.Profile c) (s : Side) {r : ℝ} (hr : 0≤r)
    (hFresh : ∀ x∈s.ray,c.chart (realPt x)∉c.past.trace)
    (hchart : d.chart=c.chart∘translate (s.sign*r:ℝ))
    (htrace : d.past.trace=c.past.trace∪(c.chart∘realPt) '' uIcc 0 (s.sign*r)) : N42_1RayProfile.Profile d := by
  let y := s.sign*r
  have hD (x : ℝ) : d.chart (realPt x)=c.chart (realPt (x+y)) := by
    rw [hchart,Function.comp_apply]
    change c.chart (pt ((x:ℂ)+(y:ℂ)))=_
    rw [←Complex.ofReal_add]
    rfl
  have hnew (t : Side) (x : ℝ) (hx : x∈t.ray) (hfree : d.chart (realPt x)∉d.past.trace) :
      x+y∈t.ray ∧ x+y∉uIcc 0 y ∧ c.chart (realPt (x+y))∉c.past.trace := by
    have hA : x+y∉uIcc 0 y := by
      intro h;apply hfree;rw [hD,htrace];exact Or.inr ⟨x+y,h,rfl⟩
    exact ⟨same_side_outside hx hA,hA,fun h=>hfree (by rw [hD,htrace];exact Or.inl h)⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [hchart]
    apply hc.1.comp
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z+(y:ℂ),by simpa [H,Complex.add_im] using hz,rfl⟩
  · rw [hD,zero_add,htrace]
    exact Or.inr ⟨y,right_mem_uIcc,rfl⟩
  · intro t x hx hfree
    obtain ⟨hxy,houtside,hOld⟩ := hnew t x hx hfree
    obtain ⟨p,hp,hpEq,hprev⟩ := hc.2.2.1 t (x+y) hxy hOld
    refine ⟨p,hp,by rw [hD,hpEq],?_⟩
    intro z hz hVisit
    rw [htrace] at hVisit
    rcases hVisit with hOldVisit|⟨v,hv,he⟩
    · exact hprev z hz hOldVisit
    · by_cases hv0 : v=0
      · apply hprev z hz
        rw [←he,hv0]
        exact hc.2.1
      · have hvs : v∈s.ray := by
          cases s with
          | left =>
            have hv' : v∈Icc (-r) 0 := by simpa [y,Side.sign,uIcc_of_ge (neg_nonpos.mpr hr)] using hv
            simpa [Side.ray,Side.sign] using lt_of_le_of_ne hv'.2 hv0
          | right =>
            have hv' : v∈Icc 0 r := by simpa [y,Side.sign,uIcc_of_le hr] using hv
            simpa [Side.ray,Side.sign] using lt_of_le_of_ne hv'.1 hv0.symm
        obtain ⟨q,hq,hqEq,_⟩ := hc.2.2.1 s v hvs (hFresh v hvs)
        have hqz : q=z := N61_1.realPt_injective (hqEq.symm.trans he)
        have hst : s=t := by
          rw [hqz] at hq
          cases s <;> cases t <;> simp [Side.ray,Side.sign] at hq hz ⊢ <;> linarith
        have hlt : |v| < |x+y| := by
          subst t
          cases s with
          | left =>
            have hv' : v∈Icc (-r) 0 := by simpa [y,Side.sign,uIcc_of_ge (neg_nonpos.mpr hr)] using hv
            have hx0 : x<0 := by simpa [Side.ray,Side.sign] using hx
            have hxy0 : x+y<0 := by simpa [Side.ray,Side.sign] using hxy
            rw [abs_of_nonpos hv'.2,abs_of_neg hxy0]
            dsimp [y,Side.sign];linarith [hv'.1]
          | right =>
            have hv' : v∈Icc 0 r := by simpa [y,Side.sign,uIcc_of_le hr] using hv
            have hx0 : 0<x := by simpa [Side.ray,Side.sign] using hx
            have hxy0 : 0<x+y := by simpa [Side.ray,Side.sign] using hxy
            rw [abs_of_nonneg hv'.1,abs_of_pos hxy0]
            dsimp [y,Side.sign];linarith [hv'.2]
        have ho := (hc.2.2.2 t v (x+y) (hst ▸ hvs) hxy hlt (hFresh v hvs)).2
        rw [hqEq,hpEq,hqz] at ho
        exact ho
  · intro t x x' hx hx' hlt hfree
    obtain ⟨hxy,houtside,hOld⟩ := hnew t x hx hfree
    obtain ⟨hxy',horder⟩ := translated_order hx hx' hxy hlt
    obtain ⟨hOld',hphys⟩ := hc.2.2.2 t (x+y) (x'+y) hxy hxy' horder hOld
    refine ⟨?_,by rw [hD,hD];exact hphys⟩
    intro h
    rw [hD,htrace] at h
    rcases h with h|⟨v,hv,he⟩
    · exact hOld' h
    · have hvEq := free_fiber hc hxy' hOld' (show (v:ℂ)∈QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) he
      have hvEq' := Complex.ofReal_injective hvEq
      exact outside_of_same_side hx' hxy' (hvEq' ▸ hv)

end IGBlueprint.Lib.N42_1ConnectorProfile

#print axioms IGBlueprint.Lib.N42_1ConnectorProfile.same_side_outside
#print axioms IGBlueprint.Lib.N42_1ConnectorProfile.outside_of_same_side
#print axioms IGBlueprint.Lib.N42_1ConnectorProfile.translated_order
#print axioms IGBlueprint.Lib.N42_1ConnectorProfile.connector_profile
