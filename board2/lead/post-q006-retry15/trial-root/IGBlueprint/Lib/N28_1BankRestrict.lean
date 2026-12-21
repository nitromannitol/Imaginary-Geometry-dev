import IGBlueprint.Lib.N28_1BankSegment

/-! Q011 B. Restrict an old increasing parametrization of the
unvisited open original bank to the subinterval beyond the last
new contact, and compose with the new ordered access traversal. -/

set_option autoImplicit false
open Set Topology

namespace IGBlueprint.Lib.N28_1BankRestrict

/-- An increasing bijection of an open interval remains an increasing
bijection after discarding its part at or before an interior point. -/
theorem restrict_open_interval {F : ℝ→ℝ} {f a b l P : ℝ}
    (hfa : f≤a) (hab : a<b) (hmono : StrictMonoOn F (Ioo f b))
    (hbij : BijOn F (Ioo f b) (Ioo l P)) :
    let L := if a=f then l else F a
    StrictMonoOn F (Ioo a b) ∧ BijOn F (Ioo a b) (Ioo L P) := by
  by_cases he : a=f
  · subst a
    simpa using And.intro hmono hbij
  have hA : a∈Ioo f b := ⟨lt_of_le_of_ne hfa (Ne.symm he),hab⟩
  have hsub : Ioo a b⊆Ioo f b := fun _ hx=>⟨hfa.trans_lt hx.1,hx.2⟩
  simp only [if_neg he]
  refine ⟨hmono.mono hsub,⟨?_,hbij.injOn.mono hsub,?_⟩⟩
  · intro t ht
    exact ⟨hmono hA (hsub ht) ht.1,(hbij.mapsTo (hsub ht)).2⟩
  · intro y hy
    obtain ⟨t,ht,heq⟩ := hbij.surjOn ⟨(hbij.mapsTo hA).1.trans hy.1,hy.2⟩
    have hat : a<t := by
      by_contra! h
      have hf := hmono.monotoneOn ht hA h
      rw [heq] at hf
      exact hy.1.not_ge hf
    exact ⟨t,⟨hat,ht.2⟩,heq⟩

/-- The real segment traversal reads precisely the remaining old
accesses up to the old upper separator. -/
theorem pullback_bank {F G : ℝ→ℝ} {f a b d l P x y : ℝ}
    (hfa : f≤a) (hab : a<b) (hbd : b≤d) (hxy : x<y)
    (hF : StrictMonoOn F (Ioo f b)) (hFbij : BijOn F (Ioo f b) (Ioo l P))
    (hG : StrictMonoOn G (Icc x y)) (hGimage : G '' Icc x y=Icc a d)
    (hx : G x=a) (hy : G y=d) :
    ∃ z∈Ioc x y,G z=b ∧ BijOn G (Ioo x z) (Ioo a b) ∧
      StrictMonoOn (F∘G) (Ioo x z) ∧
      BijOn (F∘G) (Ioo x z) (Ioo (if a=f then l else F a) P) := by
  obtain ⟨z,hz,hGz⟩ := (show b∈G '' Icc x y from hGimage.symm ▸ ⟨hab.le,hbd⟩)
  have hxz : x<z := lt_of_le_of_ne hz.1 (fun h=>hab.ne (by rw [←hx,h,hGz]))
  have hbij : BijOn G (Ioo x z) (Ioo a b) := by
    have hsub : Ioo x z⊆Icc x y := fun _ ht=>⟨ht.1.le,ht.2.le.trans hz.2⟩
    refine ⟨?_,hG.injOn.mono hsub,?_⟩
    · intro t ht
      exact ⟨by rw [←hx];exact hG ⟨le_rfl,hxy.le⟩ (hsub ht) ht.1,
        by rw [←hGz];exact hG (hsub ht) hz ht.2⟩
    · intro u hu
      obtain ⟨t,ht,heq⟩ := (show u∈G '' Icc x y from hGimage.symm ▸ ⟨hu.1.le,hu.2.le.trans hbd⟩)
      have hxt : x<t := lt_of_le_of_ne ht.1 (fun h=>hu.1.ne (by rw [←hx,h,heq]))
      have htz : t<z := by
        by_contra! h
        have hm := hG.monotoneOn hz ht h
        rw [hGz,heq] at hm
        exact hu.2.not_ge hm
      exact ⟨t,⟨hxt,htz⟩,heq⟩
  obtain ⟨hF',hFbij'⟩ := restrict_open_interval hfa hab hF hFbij
  refine ⟨z,⟨hxz,hz.2⟩,hGz,hbij,?_,hFbij'.comp hbij⟩
  exact hF'.comp (hG.mono (fun t ht=>⟨ht.1.le,ht.2.le.trans hz.2⟩)) hbij.mapsTo

end IGBlueprint.Lib.N28_1BankRestrict

#print axioms IGBlueprint.Lib.N28_1BankRestrict.restrict_open_interval
#print axioms IGBlueprint.Lib.N28_1BankRestrict.pullback_bank
