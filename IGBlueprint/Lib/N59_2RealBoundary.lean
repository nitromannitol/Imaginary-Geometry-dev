import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology Complex
namespace IGBlueprint.Lib.N59_2

private theorem pole_closure_real_Ioi (a : ℝ) : pole∈closure (realPt '' Ioi a) := by
  have h := OnePoint.tendsto_coe_infty (X:=ℂ)
  rw [coclosedCompact_eq_cocompact,←cobounded_eq_cocompact] at h
  have hn : Tendsto (fun n : ℕ => (n:ℂ)) atTop (cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA := h.comp ((tendsto_add_const_cobounded (a:ℂ)).comp hn)
  refine mem_closure_of_tendsto hA ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ⟨(n:ℝ)+a,mem_Ioi.2 (by linarith [show 0<(n:ℝ) by exact_mod_cast hn]),?_⟩
  simp [realPt,pt]

private theorem pole_closure_real_Iio (a : ℝ) : pole∈closure (realPt '' Iio a) := by
  have h := OnePoint.tendsto_coe_infty (X:=ℂ)
  rw [coclosedCompact_eq_cocompact,←cobounded_eq_cocompact] at h
  have hn : Tendsto (fun n : ℕ => -(n:ℂ)) atTop (cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA := h.comp ((tendsto_add_const_cobounded (a:ℂ)).comp hn)
  refine mem_closure_of_tendsto hA ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ⟨-(n:ℝ)+a,mem_Iio.2 (by linarith [show 0<(n:ℝ) by exact_mod_cast hn]),?_⟩
  simp [realPt,pt]

/-- The boundary arc from the smaller endpoint to the larger one through
infinity, with the endpoints deleted, is still connected. -/
theorem real_exterior_preconnected (l r : ℝ) :
    IsPreconnected (insert pole (realPt '' (Iio l∪Ioi r))) := by
  have hreal : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hL : IsPreconnected (realPt '' Iio l) := isPreconnected_Iio.image _ hreal.continuousOn
  have hR : IsPreconnected (realPt '' Ioi r) := isPreconnected_Ioi.image _ hreal.continuousOn
  have hLp : IsPreconnected (insert pole (realPt '' Iio l)) :=
    hL.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨pole_closure_real_Iio l,subset_closure⟩)
  have hRp : IsPreconnected (insert pole (realPt '' Ioi r)) :=
    hR.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨pole_closure_real_Ioi r,subset_closure⟩)
  have h := hLp.union pole (mem_insert _ _) (mem_insert _ _) hRp
  rw [image_union,insert_union_distrib]
  exact h

/-- The frontier of the spherical half-plane consists exactly of the
finite real points and the pole. -/
theorem real_half_boundary : closure half\half=insert pole (range realPt) := by
  have hC : IsClosed (insert pole (pt '' {z : ℂ | 0≤z.im})) := by
    refine (OnePoint.isClosed_iff_of_mem (mem_insert pole _)).2 ?_
    have he : ((↑):ℂ→Sph) ⁻¹' insert pole (pt '' {z : ℂ | 0≤z.im})={z : ℂ | 0≤z.im} := by
      ext z
      simp only [mem_preimage,mem_insert_iff,mem_image,pt,mem_setOf_eq]
      constructor
      · rintro (h|⟨w,hw,he⟩)
        · exact (OnePoint.coe_ne_infty z h).elim
        · exact (OnePoint.coe_injective he) ▸ hw
      · intro h; exact Or.inr ⟨z,h,rfl⟩
    rw [he]
    exact isClosed_le continuous_const continuous_im
  have hsub : closure half⊆insert pole (pt '' {z : ℂ | 0≤z.im}) := by
    refine closure_minimal ?_ hC
    rintro _ ⟨z,hz,rfl⟩
    exact Or.inr ⟨z,(show 0<z.im from hz).le,rfl⟩
  have hr (x : ℝ) : realPt x∈closure half := by
    have hx : (x:ℂ)∈closure H := by
      change (x:ℂ)∈closure QuantumZipper.H
      rw [show closure QuantumZipper.H=QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
      simp [QuantumZipper.Hbar]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨(x:ℂ),hx,rfl⟩
  have hp : pole∈closure half := by
    have h := OnePoint.tendsto_coe_infty (X:=ℂ)
    rw [coclosedCompact_eq_cocompact,←cobounded_eq_cocompact] at h
    have hn : Tendsto (fun n : ℕ => (n:ℂ)*I) atTop (cobounded ℂ) := by
      rw [←tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R:=ℝ)
    refine mem_closure_of_tendsto (h.comp hn) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact ⟨(n:ℂ)*I,by change 0<((n:ℂ)*I).im; simpa using hn,rfl⟩
  ext p
  constructor
  · intro hp'
    rcases hsub hp'.1 with h|⟨z,hz,rfl⟩
    · exact Or.inl h
    · have he : z.im=0 := le_antisymm (le_of_not_gt fun h => hp'.2 ⟨z,h,rfl⟩) hz
      exact Or.inr ⟨z.re,congrArg pt (by apply Complex.ext <;> simp [he])⟩
  · rintro (rfl|⟨x,rfl⟩)
    · exact ⟨hp,by rintro ⟨z,-,h⟩; exact OnePoint.coe_ne_infty _ h⟩
    · refine ⟨hr x,?_⟩
      rintro ⟨z,hz,he⟩
      have e : z=(x:ℂ) := OnePoint.coe_injective he
      simpa [e,H,QuantumZipper.H] using hz

end IGBlueprint.Lib.N59_2
