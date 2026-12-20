import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N4_6FlaredChoice
import IGBlueprint.Lib.N4_6LaunchGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 N4_1 N4_6FlaredChoice N4_6FlaredCap N4_6FlaredNest N4_6Flare N6_3Nest
open QuantumZipper (Hbar)

/-- A conformal coordinate on the upper half-plane that reflects across
an open base interval takes a suitably flared nest to a physical nest.
Every point of its outer closure is in the genuine chart region. -/
theorem physical_buffer {g : ℂ→ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hH : MapsTo g H H) (h0 : g 0=0) {l r : ℝ} (hl : l<0) (hr : 0<r)
    (hDom : ∀ z : ℂ,0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r) → z∈U)
    (hi : InjOn g {z : ℂ | 0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r)})
    (hreal : ∀ x∈Ioo l r,(g x).im=0)
    (hmono : StrictMonoOn (fun x : ℝ=>(g x).re) (Ioo l r))
    (hder : ∀ x∈Ioo l r,∃ R : ℝ,0<R ∧ deriv g x=R)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆Hbar)
    (hbase : ∀ z∈K,z.im=0 → z.re∈Ioo l r) :
    ∃ N : Nest,N.valid ∧ (pt ∘ g) '' K⊆closure (onSphere N.inner.inside)\N.inner.edge.trace ∧
      closure (onSphere N.outer.inside)⊆(pt ∘ g) '' {z : ℂ | 0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r)} := by
  obtain ⟨c,m,h,ρ,R,S,hm,hh,hN,hflat,hcover⟩ := exists_rational_flared_nest hK hKH hl hr hbase
  let N := flaredNest (c:ℝ) m h ρ R S hm hh
  have hρ : 0<(ρ:ℝ) := by have h1:=hN.1.1; have h2:=hN.1.2.1; change (c:ℝ)-ρ<0 at h1; change 0<(c:ℝ)+ρ at h2; linarith
  have hρR : (ρ:ℝ)<R := by have h1:=hN.2.2.2.1.1; change (c:ℝ)-R<(c:ℝ)-ρ at h1; linarith
  have hRS : (R:ℝ)<S := by have h1:=hN.2.2.2.2.1; change (c:ℝ)-S<(c:ℝ)-R at h1; linarith
  let V : Set ℂ := {z | 0<z.im ∨ (z.im=0 ∧ z.re∈Ioo l r)}
  have hclosed {C : Cap} (hC : C.valid) (hflatC : C.flat⊆Ioo l r) : closure (points C.inside)⊆V := by
    intro z hz
    have hzH := closure_mono (inside_le_hWin hC) hz
    change z∈closure QuantumZipper.H at hzH
    rw [InteractingSLE.closure_H] at hzH
    rcases (show 0 ≤ z.im from hzH).lt_or_eq with hpos|he
    · exact Or.inl hpos
    · have hzreal : z=(z.re:ℂ) := Complex.ext rfl (by simp [←he])
      have hmem : pt z∈closure (onSphere C.inside) := (closed_cap_image hC).symm ▸ mem_image_of_mem _ hz
      rw [hzreal] at hmem
      exact Or.inr ⟨he.symm,hflatC (N4_6LaunchGeometry.cap_real_mem_flat hC hmem)⟩
  have hcform (σ : ℝ) (hσ : (ρ:ℝ)≤σ) (hσS : σ ≤ S) :
      let C := flaredCap (c:ℝ) m h σ hm hh
      ∃ ho : IsOpen (g '' points C.inside),
        let D := imageCap C g ho
        D.valid ∧ ContinuousOn (atInfinity g) (closure (onSphere C.inside)) ∧
          InjOn (atInfinity g) (closure (onSphere C.inside)) ∧
          onSphere D.inside=(atInfinity g) '' onSphere C.inside ∧
          D.edge.trace=(atInfinity g) '' C.edge.trace ∧
          closure (onSphere D.inside)=(atInfinity g) '' closure (onSphere C.inside) ∧
          closure (points C.inside)⊆V := by
    intro C
    have hlC : (c:ℝ)-σ<0 := by have h:=hN.1.1; change (c:ℝ)-ρ<0 at h; linarith
    have hrC : 0<(c:ℝ)+σ := by have h:=hN.1.2.1; change 0<(c:ℝ)+ρ at h; linarith
    have hC := flaredCap_valid hm hh hlC hrC
    have hflatC : C.flat⊆Ioo l r := fun z hz=>hflat (show z∈N.outer.flat from
      ⟨by have hz₁ : (c:ℝ)-σ ≤ z := hz.1; change (c:ℝ)-S ≤ z; linarith,
       by have hz₂ : z≤(c:ℝ)+σ := hz.2; change z≤(c:ℝ)+S; linarith⟩)
    have hV := hclosed hC hflatC
    obtain ⟨ho,hD,hFc,hFi,hI,hE⟩ := image_flared_valid hm hh hlC hrC hU hg
      (fun z hz=>hDom z (hV hz)) (hi.mono hV) hH h0
      (fun z hz=>hreal z (hflatC hz)) (hmono.mono hflatC) (fun z hz=>hder z (hflatC hz))
    refine ⟨ho,hD,hFc,hFi,hI,hE,?_,hV⟩
    rw [hI]
    exact (ContinuousWithinAt.image_closure fun z hz=>(hFc z hz).mono subset_closure).antisymm
      (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hFc).isClosed) |>.symm
  obtain ⟨hI,hIV,hIc,hIi,hII,hIE,hIC,hIV'⟩ := hcform ρ le_rfl (hρR.trans hRS).le
  obtain ⟨hM,hMV,hMc,hMi,hMI,hME,hMC,hMV'⟩ := hcform R hρR.le hRS.le
  obtain ⟨hO,hOV,hOc,hOi,hOI,hOE,hOC,hOV'⟩ := hcform S (hρR.trans hRS).le le_rfl
  let D : Nest := ⟨imageCap N.inner g hI,imageCap N.middle g hM,imageCap N.outer g hO⟩
  have hmonoL {a b : ℝ} (ha : 0<a) (hab : a<b) (hbS : b ≤ S) : (g ((c-b:ℝ):ℂ)).re<(g ((c-a:ℝ):ℂ)).re :=
    hmono (hflat (show (c:ℝ)-b∈Icc ((c:ℝ)-S) ((c:ℝ)+S) from ⟨by linarith,by linarith⟩))
      (hflat (show (c:ℝ)-a∈Icc ((c:ℝ)-S) ((c:ℝ)+S) from ⟨by linarith,by linarith⟩)) (by linarith)
  have hmonoR {a b : ℝ} (ha : 0<a) (hab : a<b) (hbS : b ≤ S) : (g ((c+a:ℝ):ℂ)).re<(g ((c+b:ℝ):ℂ)).re :=
    hmono (hflat (show (c:ℝ)+a∈Icc ((c:ℝ)-S) ((c:ℝ)+S) from ⟨by linarith,by linarith⟩))
      (hflat (show (c:ℝ)+b∈Icc ((c:ℝ)-S) ((c:ℝ)+S) from ⟨by linarith,by linarith⟩)) (by linarith)
  have hD : D.valid := ⟨hIV,hMV,hOV,
    mapped_cap_within hN.2.1 hN.2.2.2.1 hMc hMi hII hMI hME (hmonoL hρ hρR hRS.le) (hmonoR hρ hρR hRS.le),
    mapped_cap_within hN.2.2.1 hN.2.2.2.2 hOc hOi hMI hOI hOE (hmonoL (hρ.trans hρR) hRS le_rfl) (hmonoR (hρ.trans hρR) hRS le_rfl)⟩
  have hKi : pt '' K⊆closure (onSphere N.inner.inside)\N.inner.edge.trace := by
    let G := (flareHomeo (c:ℝ) m h hm hh).onePointCongr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hcover hz
    have hnorm : ‖w‖<(ρ:ℝ) := by simpa [Metric.mem_ball,dist_zero_right] using hw.1
    refine ⟨?_,?_⟩
    · change G (pt w)∈closure (onSphere (flaredWindow (c:ℝ) m h ρ hm hh))
      rw [flaredWindow_sphere,←G.image_closure,onSphere_hCap,closure_semi hρ]
      exact ⟨pt w,⟨w,⟨hw.2,hnorm.le⟩,rfl⟩,rfl⟩
    · change G (pt w)∉(flaredArc (c:ℝ) m h ρ).trace
      rw [flaredArc_trace hm hh hρ]
      rintro ⟨v,hv,he⟩
      have he' := G.injective he
      rw [he'] at hv
      obtain ⟨t,ht,he⟩ := mem_arc_trace hv
      have hw' := OnePoint.coe_injective he
      rw [hw',norm_arcF hρ.le] at hnorm
      exact (lt_irrefl _ hnorm).elim
  refine ⟨D,hD,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hz' := hKi (mem_image_of_mem pt hz)
    refine ⟨hIC.symm ▸ mem_image_of_mem _ hz'.1,?_⟩
    rw [show D.inner.edge.trace=(atInfinity g) '' N.inner.edge.trace from hIE]
    rintro ⟨w,hw,he⟩
    have hwc : w∈closure (onSphere N.inner.inside) := frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hw)
    exact hz'.2 (hIi hwc hz'.1 he ▸ hw)
  · rw [show closure (onSphere D.outer.inside)=(atInfinity g) '' closure (onSphere N.outer.inside) from hOC,closed_cap_image hN.2.2.1]
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hOV' hz,rfl⟩

end IGBlueprint.Lib.N15_4
