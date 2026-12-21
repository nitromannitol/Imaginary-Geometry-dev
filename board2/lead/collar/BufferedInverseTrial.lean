import InteractingSLE.Foundations.Loewner.YuanTrace
import Mathlib.Topology.MetricSpace.Thickening
import InteractingSLE.Spec.Sec7.R5LfReflect

/-! A continuous injective chart on a compact buffered set has
a continuous inverse on its compact image. If its image locally
contains upper half-balls around a prescribed compact set, the
inverse is available on a uniform relative half-plane collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem compact_inverse_collar {K C : Set ℂ} (hK : IsCompact K) (hC : IsCompact C)
    (hCK : C⊆K) (hKH : K⊆Hbar) {f : ℂ → ℂ}
    (hfc : ContinuousOn f K) (hfi : InjOn f K)
    (hH : MapsTo f (K∩H) H)
    (hR : ∀ x∈K, x.im=0 → (f x).im=0)
    (hhalf : ∀ x∈C, ∃ r>0, ball (f x) r∩H⊆f '' K) :
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧
      (∀ x∈K, g (f x)=x) ∧
      (∀ z∈D, g z∈K ∧ f (g z)=z) ∧
      (∀ z∈Hbar, ∀ x∈C, dist z (f x)<ε → z∈D) := by
  let D := f '' K
  let g := Function.invFunOn f K
  have hD : IsCompact D := hK.image_of_continuousOn hfc
  have hgf : LeftInvOn g f K := hfi.leftInvOn_invFunOn
  have hgD : MapsTo g D K := by rintro _ ⟨x,hx,rfl⟩; exact (hgf hx).symm ▸ hx
  have hfg : RightInvOn g f D := by rintro _ ⟨x,hx,rfl⟩; rw [hgf hx]
  have hgc : ContinuousOn g D := by
    refine continuousOn_iff_isClosed.2 fun U hU => ⟨f '' (U∩K),(hK.inter_left hU).image_of_continuousOn (hfc.mono inter_subset_right) |>.isClosed,?_⟩
    ext y
    constructor
    · rintro ⟨hgy,⟨x,hx,rfl⟩⟩
      exact ⟨⟨x,⟨(hgf hx) ▸ hgy,hx⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,⟨hxU,hx⟩,rfl⟩,-⟩
      refine ⟨?_,x,hx,rfl⟩
      change g (f x)∈U
      rwa [hgf hx]
  have hgi : InjOn g D := hfg.injOn
  have hgH : MapsTo g (D∩H) H := by
    rintro z ⟨hz,hzH⟩
    have hg : 0≤(g z).im := hKH (hgD hz)
    rcases lt_or_eq_of_le hg with h | h
    · exact h
    · have h' := hR _ (hgD hz) h.symm
      rw [hfg hz] at h'
      exact (ne_of_gt (show 0<z.im from hzH) h').elim
  choose r hr hball using hhalf
  have hclosed (x : C) : ball (f x) (r x x.2) ∩ Hbar ⊆ D := by
    intro z hz
    have hzb := hz.1
    have hzH : z∈closure H := by rw [InteractingSLE.closure_H]; exact hz.2
    have hzcl : z∈closure (ball (f x) (r x x.2) ∩ H) := by
      rw [mem_closure_iff_nhds] at hzH ⊢
      intro U hU
      obtain ⟨w,hw,hwH⟩ := hzH (U∩ball (f x) (r x x.2)) (inter_mem hU (isOpen_ball.mem_nhds hzb))
      exact ⟨w,hw.1,hw.2,hwH⟩
    exact closure_minimal (hball x x.2) hD.isClosed hzcl
  let U := ⋃ x : C, ball (f x) (r x x.2)
  have hUo : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hCU : f '' C⊆U := by rintro _ ⟨x,hx,rfl⟩; exact mem_iUnion.2 ⟨⟨x,hx⟩,mem_ball_self (hr x hx)⟩
  have hUD : U∩Hbar⊆D := by
    rintro z ⟨hz,hzH⟩
    obtain ⟨x,hx⟩ := mem_iUnion.1 hz
    exact hclosed x ⟨hx,hzH⟩
  obtain ⟨ε,hε,hthick⟩ := (hC.image_of_continuousOn (hfc.mono hCK)).exists_thickening_subset_open hUo hCU
  refine ⟨D,g,ε,hD,hε,image_mono hCK,hgc,hgi,hgH,hgf,fun z hz => ⟨hgD hz,hfg hz⟩,?_⟩
  intro z hz x hx hdist
  apply hUD
  refine ⟨hthick ?_,hz⟩
  exact mem_thickening_iff.2 ⟨f x,⟨x,hx,rfl⟩,hdist⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.compact_inverse_collar

/-! The open mapping theorem in the interior and Schwarz reflection
on a real contact give relative half-plane neighborhoods in the
image of a compact buffered chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem relative_image_halfball {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f K)
    (hi : InjOn f K) (hH : MapsTo f (K∩H) H)
    (hR : ∀ z∈K, z.im=0 → (f z).im=0)
    {x : ℂ} (hx : x∈Hbar) {r : ℝ} (hr : 0<r)
    (hK : ball x r ∩ Hbar⊆K) (hd : DifferentiableOn ℂ f (ball x r ∩ H)) :
    ∃ ε>0, ball (f x) ε ∩ H⊆f '' K := by
  have hx' : 0≤x.im := hx
  rcases hx'.eq_or_lt with he|he
  · have hxreal : x=((x.re:ℝ):ℂ) := Complex.ext rfl (by simpa using he.symm)
    rw [hxreal] at hK hd ⊢
    let U := ball (x.re:ℂ) r
    have hsub : H∩U⊆K := fun z hz => hK ⟨hz.2,QuantumZipper.H_subset_Hbar hz.1⟩
    obtain ⟨ε,hε,hball⟩ := Sec7.R5Lift.exists_halfBall_subset_image_of_reflect hr
      (hd.mono (by intro z hz; exact ⟨hz.2,hz.1⟩))
      (hc.mono (by intro z hz; exact hK ⟨hz.2,hz.1⟩))
      (fun z hz h => hR z (hK ⟨hz,show 0≤z.im by rw [h]⟩) h)
      (fun z hz => hH ⟨hsub hz,hz.1⟩) (hi.mono hsub)
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball ⟨hz.2,hz.1⟩)⟩
  · have hB : IsOpen (ball x r∩H) := isOpen_ball.inter isOpen_H
    have hsub : ball x r∩H⊆K := fun z hz => hK ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
    have ho := QuantumZipper.CA.isOpen_image_of_injOn' hB hd (hi.mono hsub)
    have hmem : f x∈f '' (ball x r∩H) := ⟨x,⟨mem_ball_self hr,he⟩,rfl⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 ho _ hmem
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball hz.1)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.relative_image_halfball

/-! A holomorphic chart on a relative open neighborhood of a compact
trace has a continuous inverse on a uniform relative image collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem buffered_inverse_collar {C U : Set ℂ} (hC : IsCompact C)
    (hCH : C⊆Hbar) (hU : IsOpen U) (hCU : C⊆U) {f : ℂ → ℂ}
    (hd : ∀ z∈U∩Hbar, DifferentiableAt ℂ f z)
    (hi : InjOn f (U∩Hbar)) (hH : MapsTo f (U∩H) H)
    (hR : ∀ z∈U, z.im=0 → (f z).im=0) :
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧
      (∀ x∈C, g (f x)=x) ∧ (∀ z∈D, g z∈U∩Hbar ∧ f (g z)=z) ∧
      (∀ z∈Hbar, ∀ x∈C, dist z (f x)<ε → z∈D) := by
  obtain ⟨δ,hδ,hδU⟩ := hC.exists_cthickening_subset_open hU hCU
  let K := cthickening δ C ∩ Hbar
  have hKH : K⊆Hbar := inter_subset_right
  have hKU : K⊆U := inter_subset_left.trans hδU
  have hCK : C⊆K := fun z hz => ⟨self_subset_cthickening C hz,hCH hz⟩
  have hK : IsCompact K := (hC.cthickening (r := δ)).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hsub : K⊆U∩Hbar := fun z hz => ⟨hKU hz,hKH hz⟩
  have hfc : ContinuousOn f K := fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  have hfi := hi.mono hsub
  have hh : MapsTo f (K∩H) H := fun z hz => hH ⟨hKU hz.1,hz.2⟩
  have hr : ∀ z∈K, z.im=0 → (f z).im=0 := fun z hz => hR z (hKU hz)
  have hb : ∀ x∈C, ∃ r>0, ball (f x) r∩H⊆f '' K := by
    intro x hx
    have hloc : ball x δ ∩ Hbar⊆K :=
      fun z hz => ⟨thickening_subset_cthickening _ _ (ball_subset_thickening hx δ hz.1),hz.2⟩
    exact relative_image_halfball hfc hfi hh hr (hCH hx) hδ hloc
      (fun z hz => (hd z (hsub (hloc ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩))).differentiableWithinAt)
  obtain ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hgf,hfg,hcol⟩ :=
    compact_inverse_collar hK hC hCK hKH hfc hfi hh hr hb
  exact ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,fun z hz => hgf z (hCK hz),
    fun z hz => ⟨hsub (hfg z hz).1,(hfg z hz).2⟩,hcol⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.buffered_inverse_collar
