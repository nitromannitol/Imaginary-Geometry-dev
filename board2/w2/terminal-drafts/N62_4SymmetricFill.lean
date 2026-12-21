import IGBlueprint.Geometry
import IGBlueprint.Lib.N62_4CompactFill

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open InteractingSLE

/-- Planar filling preserves reflection symmetry. -/
theorem mapsTo_conj_fillHoles {A : Set ℂ} (hs : MapsTo conj A A) :
    MapsTo conj (fillHoles A) (fillHoles A) := by
  have hAc : MapsTo conj Aᶜ Aᶜ := fun z hz h=>hz (by simpa using hs h)
  have him : conj '' Aᶜ=Aᶜ := hAc.image_subset.antisymm fun z hz=>
    ⟨conj z,hAc hz,conj_conj z⟩
  intro z hz
  by_cases hzA : z∈A
  · exact subset_fillHoles A (hs hzA)
  have he := Complex.conjCLE.toHomeomorph.image_connectedComponentIn
    (show z∈Aᶜ from hzA)
  change conj '' connectedComponentIn Aᶜ z=connectedComponentIn (conj '' Aᶜ) (conj z) at he
  rw [him] at he
  change Bornology.IsBounded (connectedComponentIn Aᶜ (conj z))
  rw [←he]
  have hb : Bornology.IsBounded (connectedComponentIn Aᶜ z) := hz
  exact ((hb.isCompact_closure.image continuous_conj).isBounded).subset (image_mono subset_closure)

/-- An unbounded unobstructed real half-ray excludes its endpoint from
the filled compact piece. -/
theorem real_not_mem_fillHoles_of_ray {A : Set ℂ} {x : ℝ} {s : Side}
    (h : ∀ y : ℝ,s.sign*x≤s.sign*y → (y:ℂ)∉A) :
    (x:ℂ)∉fillHoles A := by
  let B : Set ℂ := ofReal '' {y : ℝ | s.sign*x≤s.sign*y}
  have hBc : IsPreconnected B := by
    refine IsPreconnected.image ?_ _ continuous_ofReal.continuousOn
    cases s
    · rw [show {y : ℝ | Side.left.sign*x≤Side.left.sign*y}=Iic x by ext y; simp [Side.sign,mem_Iic]]
      exact (convex_Iic x).isPreconnected
    · rw [show {y : ℝ | Side.right.sign*x≤Side.right.sign*y}=Ici x by ext y; simp [Side.sign,mem_Ici]]
      exact (convex_Ici x).isPreconnected
  have hxB : (x:ℂ)∈B := ⟨x,by change s.sign*x≤s.sign*x; exact le_rfl,rfl⟩
  have hsub : B⊆Aᶜ := by rintro _ ⟨y,hy,rfl⟩; exact h y hy
  have hu : ¬Bornology.IsBounded B := by
    intro hb
    obtain ⟨R,hR⟩ := hb.subset_closedBall 0
    let y := x+s.sign*(|R|+|x|+1)
    have hy : s.sign*x≤s.sign*y := by
      cases s <;> simp [y,Side.sign] <;> linarith [abs_nonneg R,abs_nonneg x]
    have hnorm := mem_closedBall_zero_iff.mp (hR ⟨y,hy,rfl⟩)
    rw [norm_real,Real.norm_eq_abs] at hnorm
    cases s
    · have hh := neg_le_abs y
      dsimp [y,Side.sign] at hh hnorm
      linarith [le_abs_self x,le_abs_self R]
    · have hh := le_abs_self y
      dsimp [y,Side.sign] at hh hnorm
      linarith [neg_abs_le x,le_abs_self R]
  exact fun hz=>hu ((mem_fillHoles.mp hz).subset (hBc.subset_connectedComponentIn hxB hsub))

end IGBlueprint.Lib.N62_4
