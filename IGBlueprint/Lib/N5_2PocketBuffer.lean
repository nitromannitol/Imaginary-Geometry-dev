import IGBlueprint.Lib.N5_2PocketImageNest
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_2PocketSafe

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N4_6FlaredChoice IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N4_6FlaredNest
open IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N6_3Nest
open QuantumZipper (Hbar)

/-- The real contacts of a compact prefix and its seed fit in an open
interval whose translation stays in the genuine base ray. -/
theorem compact_base_interval {K : Set ℂ} (hK : IsCompact K) {p : Pocket} {x : ℝ}
    (hx : x∈p.side.ray) (hb : ∀ z∈K,z.im=0 → z.re+x∈p.side.ray) :
    ∃ l r : ℝ,l<0 ∧ 0<r ∧ (∀ z∈K,z.im=0 → z.re∈Ioo l r) ∧
      ∀ t∈Ioo l r,t+x∈p.side.ray := by
  let J := insert (0:ℂ) (K∩{z:ℂ | z.im=0})
  have hJ : IsCompact J := (hK.inter_right (isClosed_eq continuous_im continuous_const)).insert _
  have hJne : J.Nonempty := ⟨0,mem_insert _ _⟩
  obtain ⟨z₁,h₁,hmin⟩ := hJ.exists_isMinOn hJne continuous_re.continuousOn
  obtain ⟨z₂,h₂,hmax⟩ := hJ.exists_isMaxOn hJne continuous_re.continuousOn
  have hJbase (z : ℂ) (hz : z∈J) : z.re+x∈p.side.ray := by
    rcases hz with rfl|hz
    · simpa using hx
    · exact hb z hz.1 hz.2
  have h₁base := hJbase z₁ h₁
  have h₂base := hJbase z₂ h₂
  have h₁0 : z₁.re ≤ 0 := by simpa using isMinOn_iff.1 hmin (0:ℂ) (mem_insert _ _)
  have h₂0 : 0 ≤ z₂.re := by simpa using isMaxOn_iff.1 hmax (0:ℂ) (mem_insert _ _)
  cases hs : p.side with
  | left =>
    have h₂x : z₂.re+x<0 := N4_5ZI.ray_left hs h₂base
    refine ⟨z₁.re-1,(z₂.re-x)/2,by linarith,by linarith,?_,?_⟩
    · intro z hz him
      have hzJ : z∈J := Or.inr ⟨hz,him⟩
      have hmin' := isMinOn_iff.1 hmin z hzJ
      have hmax' := isMaxOn_iff.1 hmax z hzJ
      exact ⟨by linarith,by linarith⟩
    · intro t ht
      simp only [hs,Side.ray,Side.sign,neg_one_mul,mem_setOf_eq]
      linarith [ht.2]
  | right =>
    have h₁x : 0<z₁.re+x := N4_5ZI.ray_right hs h₁base
    refine ⟨(z₁.re-x)/2,z₂.re+1,by linarith,by linarith,?_,?_⟩
    · intro z hz him
      have hzJ : z∈J := Or.inr ⟨hz,him⟩
      have hmin' := isMinOn_iff.1 hmin z hzJ
      have hmax' := isMaxOn_iff.1 hmax z hzJ
      exact ⟨by linarith,by linarith⟩
    · intro t ht
      simp only [hs,Side.ray,Side.sign,one_mul,mem_setOf_eq]
      linarith [ht.1]

/-- Every compact portion of the local path strictly before its first
contact with the other bank fits in a fixed-type physical nest with
buffered outer closure in the genuine pocket safe set. -/
theorem exists_physical_buffer {p : Pocket} {c : Curve} (hp : p.ofChord c) {x y : ℝ}
    (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt y)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆Hbar)
    (hbase : ∀ z∈K,z.im=0 → z.re+x∈p.side.ray) :
    let F := embedAt p.chart x y
    ∃ D : Nest,D.valid ∧ F '' (pt '' K)⊆closure (onSphere D.inner.inside)\D.inner.edge.trace ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere D.outer.inside)) (onSphere p.dom∪p.base) := by
  intro F
  obtain ⟨l,r,hl,hr,hKlr,hflat⟩ := compact_base_interval hK hx hbase
  obtain ⟨a,m,h,ρ,R,S,hm,hh,hN,hNflat,hcover⟩ := exists_rational_flared_nest hK hKH hl hr hKlr
  let N := flaredNest (a:ℝ) m h ρ R S hm hh
  have hlρ : (a:ℝ)-ρ<0 := hN.1.1
  have hrρ : 0<(a:ℝ)+ρ := hN.1.2.1
  have hρ : 0<(ρ:ℝ) := by linarith
  have hlR : (a:ℝ)-R<(a:ℝ)-ρ := hN.2.2.2.1.1
  have hR : (ρ:ℝ)<R := by linarith
  have hlS : (a:ℝ)-S<(a:ℝ)-R := hN.2.2.2.2.1
  have hS : (R:ℝ)<S := by linarith
  obtain ⟨D,hD,hCl,hE,hSafe⟩ := pocket_image_nest hp h0 hm hh hN.1.1 hN.1.2.1 hR hS
    (fun t ht=>hflat t (hNflat ht))
  have hKi : pt '' K⊆closure (onSphere N.inner.inside)\N.inner.edge.trace := by
    let G := (flareHomeo (a:ℝ) m h hm hh).onePointCongr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hcover hz
    have hnorm : ‖w‖<(ρ:ℝ) := by simpa [Metric.mem_ball,dist_zero_right] using hw.1
    refine ⟨?_,?_⟩
    · change G (pt w)∈closure (onSphere (flaredWindow (a:ℝ) m h ρ hm hh))
      rw [flaredWindow_sphere,←G.image_closure,onSphere_hCap,closure_semi hρ]
      exact ⟨pt w,⟨w,⟨hw.2,hnorm.le⟩,rfl⟩,rfl⟩
    · change G (pt w)∉(flaredArc (a:ℝ) m h ρ).trace
      rw [flaredArc_trace hm hh hρ]
      rintro ⟨v,hv,he⟩
      have he' := G.injective he
      rw [he'] at hv
      obtain ⟨t,ht,he⟩ := mem_arc_trace hv
      have hw' := OnePoint.coe_injective he
      rw [hw',norm_arcF hρ.le] at hnorm
      exact (lt_irrefl _ hnorm).elim
  refine ⟨D,hD,?_,hSafe⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz' := hKi hz
  refine ⟨hCl.symm ▸ mem_image_of_mem _ hz'.1,?_⟩
  rw [hE]
  rintro ⟨w,hw,he⟩
  have hWC : w∈closure (onSphere N.inner.inside) := frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hw)
  have hclosed := closure_mono (show onSphere N.inner.inside⊆half from fun z hz=>by
    obtain ⟨a,ha,rfl⟩ := hz
    exact ⟨a,inside_le_hWin hN.1 ha,rfl⟩)
  have hfi : InjOn F (closure half) := by
    intro a ha b hb he
    exact translate_injective (x:ℂ) (hp.2.2.2.2.1.2
      (translate_closure (by simp) ha) (translate_closure (by simp) hb) (translate_injective (-(y:ℂ)) he))
  exact hz'.2 (hfi (hclosed hWC) (hclosed hz'.1) he ▸ hw)

end IGBlueprint.Lib.N5_2
