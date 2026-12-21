import IGBlueprint.Lib.N62_4WindowReflection
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- A symmetric holomorphic reflected continuation is injective on its
whole open window if it is injective and upper-preserving on the upper
part and the real section of the window is an interval. -/
theorem reflected_window_injective {U : Set ℂ} (ho : IsOpen U) (hs : MapsTo conj U U)
    {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G U)
    (hi : InjOn G (U∩H)) (hm : MapsTo G (U∩H) H)
    (hreal : ∀ z∈U,z.im=0 → (G z).im=0)
    (hGsym : ∀ z∈U,G (conj z)=conj (G z))
    (hinterval : Convex ℝ (Complex.ofReal ⁻¹' U)) : InjOn G U := by
  have hpos (z : ℂ) (hz : z∈U) (hp : 0<z.im) : 0<(G z).im := hm ⟨hz,hp⟩
  have hneg (z : ℂ) (hz : z∈U) (hn : z.im<0) : (G z).im<0 := by
    have hc : 0<(conj z).im := by rw [conj_im]; exact neg_pos.mpr hn
    have h := hpos (conj z) (hs hz) hc
    rw [hGsym z hz,conj_im] at h
    exact neg_pos.mp h
  have himsign (z : ℂ) (hz : z∈U) : 0<z.im ↔ 0<(G z).im := by
    refine ⟨hpos z hz,fun h=>?_⟩
    rcases lt_trichotomy z.im 0 with hn|he|hp
    · exact (h.not_ge (hneg z hz hn).le).elim
    · exact (h.ne' (hreal z hz he)).elim
    · exact hp
  have hzero (z : ℂ) (hz : z∈U) : z.im=0 ↔ (G z).im=0 := by
    refine ⟨hreal z hz,fun h=>?_⟩
    rcases lt_trichotomy z.im 0 with hn|he|hp
    · exact ((hneg z hz hn).ne h).elim
    · exact he
    · exact ((hpos z hz hp).ne' h).elim
  let J : Set ℝ := Complex.ofReal ⁻¹' U
  have hJ : IsOpen J := ho.preimage continuous_ofReal
  have hD (y : ℝ) (hy : y∈J) : HasDerivAt (fun y : ℝ=>(G y).re) (deriv G y).re y :=
    ((hd.differentiableAt (ho.mem_nhds hy)).hasDerivAt).real_of_complex
  have hDpos (y : ℝ) (hy : y∈J) : 0<(deriv G y).re := by
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho y hy
    obtain ⟨d,hd0,hde⟩ := N4_6PositiveReal.reflected_deriv_positive hr (hd.mono hrU)
      (fun z hz=>hreal z (hrU hz)) (hm.mono_left (inter_subset_inter_left _ hrU))
      (hi.mono (inter_subset_inter_left _ hrU))
    rw [hde,ofReal_re]
    exact hd0
  have hmono : StrictMonoOn (fun y : ℝ=>(G y).re) J := by
    refine strictMonoOn_of_deriv_pos hinterval (fun y hy=>(hD y hy).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [(hD y (interior_subset hy)).deriv]
    exact hDpos y (interior_subset hy)
  intro z hz w hw he
  rcases lt_trichotomy z.im 0 with hn|h0|hp
  · have hGn := hneg z hz hn
    rw [he] at hGn
    have hwn : w.im<0 := by
      rcases lt_trichotomy w.im 0 with hn'|he'|hp'
      · exact hn'
      · rw [hreal w hw he'] at hGn; exact (lt_irrefl _ hGn).elim
      · exact ((hpos w hw hp').not_gt hGn).elim
    have hcz : conj z∈H := by change 0<(conj z).im; rw [conj_im]; exact neg_pos.mpr hn
    have hcw : conj w∈H := by change 0<(conj w).im; rw [conj_im]; exact neg_pos.mpr hwn
    have he' : G (conj z)=G (conj w) := by rw [hGsym z hz,hGsym w hw,he]
    have hh := congrArg conj (hi ⟨hs hz,hcz⟩ ⟨hs hw,hcw⟩ he')
    simpa using hh
  · have hw0 : w.im=0 := (hzero w hw).mpr (he ▸ hreal z hz h0)
    have hzR : z=(z.re:ℂ) := Complex.ext rfl (by simp [h0])
    have hwR : w=(w.re:ℂ) := Complex.ext rfl (by simp [hw0])
    have hEq := congrArg Complex.re he
    rw [hzR,hwR] at hEq
    have hr : z.re=w.re := hmono.injOn (hzR ▸ hz) (hwR ▸ hw) hEq
    exact Complex.ext hr (h0.trans hw0.symm)
  · have hw' : 0<w.im := (himsign w hw).mpr (he ▸ hpos z hz hp)
    exact hi ⟨hz,hp⟩ ⟨hw,hw'⟩ he

end IGBlueprint.Lib.N62_4
