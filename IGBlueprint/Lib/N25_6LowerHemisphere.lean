import IGBlueprint.Lib.N25_6ProtectedSlitCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Closed lower hemisphere of the centered physical plane, including
the pole. Its finite points are precisely the closed lower half-plane
below the specified horizontal level. -/
def lowerHemisphere (a : ℝ) : Set Sph := closure (pt '' {z : ℂ | z.im≤a})

theorem pole_mem_lowerHemisphere (a : ℝ) : pole∈lowerHemisphere a := by
  apply N15_3Acc.pole_mem_closure
  intro R
  let z : ℂ:=((|R|+1:ℝ):ℂ)+(a:ℂ)*I
  have hz : z.im≤a:=by simp [z,Complex.mul_im]
  exact ⟨z,hz,by
    have h:=Complex.re_le_norm z
    have hre : z.re=|R|+1 := by simp [z]
    rw [hre] at h
    linarith [le_abs_self R]⟩

theorem pt_mem_lowerHemisphere {a : ℝ} {z : ℂ} :
    pt z∈lowerHemisphere a↔z.im≤a := by
  constructor
  · intro h
    by_contra! hn
    have hOpen : IsOpen (pt '' {w:ℂ|a<w.im}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const continuous_im)
    have hsub : pt '' {w:ℂ|w.im≤a}⊆(pt '' {w:ℂ|a<w.im})ᶜ := by
      rintro _ ⟨w,hw,rfl⟩ ⟨u,hu,he⟩
      exact (not_lt_of_ge (show w.im≤a from hw)) ((show u=w from OnePoint.coe_injective he) ▸ (show a<u.im from hu))
    exact closure_minimal hsub hOpen.isClosed_compl h ⟨z,hn,rfl⟩
  · intro h;exact subset_closure ⟨z,h,rfl⟩

theorem lowerHemisphere_connected (a : ℝ) : IsConnected (lowerHemisphere a) := by
  have hc : Convex ℝ {z:ℂ|z.im≤a}:=convex_halfSpace_le Complex.imLm.isLinear a
  have hn : ({z:ℂ|z.im≤a}).Nonempty:=⟨(a:ℂ)*I,by simp [Complex.mul_im]⟩
  exact ((hc.isConnected hn).image pt OnePoint.continuous_coe.continuousOn).closure

theorem lowerHemisphere_compact (a : ℝ) : IsCompact (lowerHemisphere a) :=
  isClosed_closure.isCompact

/-- Every lower hemisphere separated strictly from the compact front
lies in its exterior component. -/
theorem lowerHemisphere_exterior {K : Set ℂ} {a : ℝ}
    (hK : ∀ z∈K,a<z.im) : lowerHemisphere a⊆unboundedComp K := by
  have hsub : lowerHemisphere a⊆(pt '' K)ᶜ := by
    intro y hy
    rintro ⟨z,hz,rfl⟩
    exact (not_lt_of_ge (pt_mem_lowerHemisphere.1 hy)) (hK z hz)
  exact (lowerHemisphere_connected a).isPreconnected.subset_connectedComponentIn
    (pole_mem_lowerHemisphere a) hsub

end IGBlueprint.Lib.N25_6
