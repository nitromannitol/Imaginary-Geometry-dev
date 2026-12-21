import IGBlueprint.Lib.N28_1Encloses
import IGBlueprint.Lib.N21_3Cmp

/-! A clean closed loop with disjoint preceding stem has exactly the
claimed exterior. The bounded-side conclusion follows from winding;
the stem is connected to the seed and cannot reach the exterior. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N28_1CleanExterior

/-- A preconnected stem containing the seed and disjoint from the
enclosing loop does not change its spherical exterior. -/
theorem unboundedComp_union_of_inside {C B : Set ℂ}
    (hzero : (0:ℂ)∈B) (hC : pt 0∉unboundedComp C)
    (hB : IsPreconnected B) (hd : Disjoint B C) :
    unboundedComp (B∪C)=unboundedComp C := by
  have hBp : IsPreconnected (pt '' B) := hB.image pt OnePoint.continuous_coe.continuousOn
  have hCp : IsPreconnected (unboundedComp C) := isPreconnected_connectedComponentIn
  have hBsub : pt '' B⊆(pt '' C)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.1 hd hx (OnePoint.coe_injective he ▸ hy)
  have hdisj : Disjoint (unboundedComp C) (pt '' B) := by
    refine Set.disjoint_left.2 fun z hz hzB=>hC ?_
    have hpre := hCp.union z hz hzB hBp
    have hsub : unboundedComp C∪pt '' B⊆(pt '' C)ᶜ :=
      union_subset (connectedComponentIn_subset _ _) hBsub
    exact hpre.subset_connectedComponentIn
      (Or.inl (N21_3.pole_mem_unboundedComp C)) hsub (Or.inr (mem_image_of_mem pt hzero))
  refine subset_antisymm (N21_3.unboundedComp_anti subset_union_right) ?_
  apply hCp.subset_connectedComponentIn (N21_3.pole_mem_unboundedComp C)
  intro z hz ⟨x,hx,he⟩
  rcases hx with hx|hx
  · exact Set.disjoint_left.1 hdisj hz ⟨x,hx,he⟩
  · exact (connectedComponentIn_subset _ _ hz) ⟨x,hx,he⟩

/-- The whole stem before the base of the loop is preconnected,
including the limiting seed at minus infinity. -/
theorem preconnected_stem {η : ℝ→ℂ} (hc : Continuous η)
    (hη : Tendsto η atBot (𝓝 0)) (u : ℝ) :
    IsPreconnected (insert 0 (η '' Iio u)) := by
  have h0 : (0:ℂ)∈closure (η '' Iio u) := by
    apply mem_closure_of_tendsto hη
    filter_upwards [eventually_lt_atBot u] with t ht
    exact mem_image_of_mem η ht
  exact (isPreconnected_Iio.image η hc.continuousOn).subset_closure
    (subset_insert _ _) (insert_subset h0 subset_closure)

/-- The exact clean-loop exterior once the actual simple return
and the two disjointness conditions of the trial are established. -/
theorem clean_exterior {a : PlaneRay} {s u t : ℝ}
    (hsu : s<u) (hut : u<t) (hc : Continuous a.η)
    (hη : Tendsto a.η atBot (𝓝 0))
    (he : a.η u=a.η t)
    (hzero : 0∉a.η '' Icc u t) (hencl : pt 0∉unboundedComp (a.η '' Icc u t))
    (hD : Disjoint (a.η '' Icc u t) (a.trace s))
    (hI : InjOn a.η (Icc s u))
    (hstem : Disjoint (a.η '' Ioo u t) (a.trace u)) :
    a.domain t=unboundedComp (a.η '' Icc u t) := by
  let B := insert 0 (a.η '' Iio u)
  let C := a.η '' Icc u t
  have hBC : Disjoint B C := by
    refine Set.disjoint_left.2 ?_
    rintro _ (h0|⟨r,hr,rfl⟩) hC
    · exact hzero (h0 ▸ hC)
    · by_cases hrs : r≤ s
      · exact Set.disjoint_left.1 hD hC (Or.inr ⟨r,hrs,rfl⟩)
      · obtain ⟨v,hv,hvEq⟩ := hC
        rcases eq_or_lt_of_le hv.1 with huv|huv
        · subst v
          exact hr.ne (hI ⟨(lt_of_not_ge hrs).le,hr.le⟩ ⟨hsu.le,le_rfl⟩ hvEq.symm)
        · rcases eq_or_lt_of_le hv.2 with hvt|hvt
          · subst v
            exact hr.ne (hI ⟨(lt_of_not_ge hrs).le,hr.le⟩ ⟨hsu.le,le_rfl⟩ (hvEq.symm.trans he.symm))
          · exact Set.disjoint_left.1 hstem ⟨v,⟨huv,hvt⟩,hvEq⟩ (Or.inr ⟨r,(show r∈Iic u from le_of_lt hr),rfl⟩)
  have htrace : a.trace t=B∪C := by
    ext z
    constructor
    · rintro (rfl|⟨r,hr,rfl⟩)
      · exact Or.inl (mem_insert _ _)
      · by_cases hru : r<u
        · exact Or.inl (Or.inr ⟨r,hru,rfl⟩)
        · exact Or.inr ⟨r,⟨le_of_not_gt hru,hr⟩,rfl⟩
    · rintro ((rfl|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩)
      · exact mem_insert _ _
      · exact Or.inr ⟨r,hr.le.trans hut.le,rfl⟩
      · exact Or.inr ⟨r,hr.2,rfl⟩
  rw [PlaneRay.domain,htrace]
  exact unboundedComp_union_of_inside (mem_insert _ _) hencl (preconnected_stem hc hη u) hBC

end IGBlueprint.Lib.N28_1CleanExterior

#print axioms IGBlueprint.Lib.N28_1CleanExterior.unboundedComp_union_of_inside
#print axioms IGBlueprint.Lib.N28_1CleanExterior.preconnected_stem
#print axioms IGBlueprint.Lib.N28_1CleanExterior.clean_exterior
