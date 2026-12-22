import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N21_3Kern

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- A connected set avoiding a compact interior front belongs to its
unbounded complementary component if one of its points lies below
the front. The lower half-plane communicates with the pole. -/
theorem exterior_of_connected_near_receiver {K S : Set ℂ} {a : ℝ}
    (hK : ∀ z∈K,a<z.im) (hS : IsPreconnected S) (hSK : Disjoint S K)
    {w : ℂ} (hw : w∈S) (hwa : w.im≤a) :
    pt '' S⊆unboundedComp K := by
  let L : Set ℂ := {z|z.im≤a}
  have hL : IsPreconnected L := (convex_halfSpace_le Complex.imLm.isLinear a).isPreconnected
  have hLP : IsPreconnected (closure (pt '' L)) :=
    (hL.image pt OnePoint.continuous_coe.continuousOn).closure
  have hPole : pole∈closure (pt '' L) := by
    apply N15_3Acc.pole_mem_closure
    intro R
    let z : ℂ := ((|R|+1:ℝ):ℂ)+(a:ℂ)*Complex.I
    have hz : z∈L := by simp [z,L,Complex.mul_im]
    refine ⟨z,hz,?_⟩
    have h := Complex.re_le_norm z
    have h' : |R|+1≤‖z‖ := by simpa [z,Complex.mul_re] using h
    linarith [le_abs_self R]
  have hLC : closure (pt '' L)⊆(pt '' K)ᶜ := by
    let O := pt '' {z : ℂ|a<z.im}
    have hOo : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
    have hsub : pt '' L⊆Oᶜ := by
      rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,he⟩
      have he' : u=z := OnePoint.coe_injective he
      rw [he'] at hu
      exact (not_lt_of_ge (show z.im≤ a from hz)) hu
    have hclosure : closure (pt '' L)⊆Oᶜ := closure_minimal hsub hOo.isClosed_compl
    intro y hy
    exact fun ⟨z,hz,he⟩=>hclosure hy ⟨z,hK z hz,he⟩
  have hSC : pt '' S⊆(pt '' K)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,he⟩
    exact Set.disjoint_left.1 hSK hz (OnePoint.coe_injective he ▸ hu)
  have hU : IsPreconnected (closure (pt '' L)∪pt '' S) :=
    hLP.union (pt w) (subset_closure ⟨w,hwa,rfl⟩) ⟨w,hw,rfl⟩
      (hS.image pt OnePoint.continuous_coe.continuousOn)
  exact subset_union_right.trans (hU.subset_connectedComponentIn (Or.inl hPole) (union_subset hLC hSC))

/-- Compactness of an interior front gives a strictly positive
horizontal separation from the receiving boundary. -/
theorem exists_front_clearance {K : Set ℂ} (hK : IsCompact K)
    (hH : K⊆H) : ∃ δ>0,∀ z∈K,δ<z.im := by
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hn Complex.continuous_im.continuousOn
    have hzH : 0<z.im := hH hz
    exact ⟨z.im/2,half_pos hzH,fun w hw=>lt_of_lt_of_le (by linarith) (hmin hw)⟩
  · exact ⟨1,one_pos,fun z hz=>False.elim (hn ⟨z,hz⟩)⟩

end IGBlueprint.Lib.N25_6
