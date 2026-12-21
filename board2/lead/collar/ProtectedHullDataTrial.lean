import InteractingSLE.Foundations.Loewner.YuanTrace
import Mathlib.Topology.MetricSpace.Thickening
import InteractingSLE.Spec.Sec7.R5LfReflect
import IGBlueprint.Lib.N4_1ReflectionOrientation
import InteractingSLE.Spec.Sec7.ContinuityTargetChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import IGBlueprint.Lib.N4_1TargetInterval
import IGBlueprint.Lib.N4_1ActualTargetRate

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
    have hzH : z∈closure H := by
      change z∈closure QuantumZipper.H
      rw [InteractingSLE.closure_H]
      exact hz.2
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

/-! The normalized image chart at the initial time has a
continuous and strictly increasing real extension on the full
protected collar, with the driver translated to zero. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem reflected_real_interval {K : Set ℂ} {φ : ℂ → ℂ} (hK : IsHPHull K)
    (hφ : IsMapOut K φ) {l r : ℝ} (hclear : ∀ y∈Icc l r, (y:ℂ)∉closure K) :
    ContinuousOn (fun y : ℝ => (reflectMapOut φ (y:ℂ)).re) (Icc l r) ∧
    StrictMonoOn (fun y : ℝ => (reflectMapOut φ (y:ℂ)).re) (Icc l r) := by
  have hloc (y : ℝ) (hy : y∈Icc l r) :
      ∃ δ>0, Disjoint (ball (y:ℂ) δ) K := by
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ (hclear y hy)
    exact ⟨δ,hδ,Set.disjoint_left.2 fun z hz h => hb hz (subset_closure h)⟩
  have hd (y : ℝ) (hy : y∈Icc l r) :
      DifferentiableAt ℂ (reflectMapOut φ) (y:ℂ) ∧ 0 < (deriv (reflectMapOut φ) (y:ℂ)).re := by
    obtain ⟨δ,hδ,hdis⟩ := hloc y hy
    have hR := reflectMapOut_protected hK hφ hδ hdis
    exact ⟨hR.1.differentiableAt (ball_mem_nhds _ (by positivity)),
      (reflectMapOut_deriv_pos hK hφ hδ hdis).1⟩
  have hc : ContinuousOn (fun y : ℝ => (reflectMapOut φ (y:ℂ)).re) (Icc l r) := by
    intro y hy
    exact (continuous_re.continuousAt.comp ((hd y hy).1.continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc l r) hc ?_⟩
  intro y hy
  rw [interior_Icc] at hy
  have he := (hd y (Ioo_subset_Icc_self hy)).1.hasDerivAt.real_of_complex
  rw [he.deriv]
  exact (hd y (Ioo_subset_Icc_self hy)).2

def initialRealChart (a : ℝ) (φ : ℂ → ℂ) (y : ℝ) : ℝ :=
  (reflectMapOut φ (Sec7.targetChangeReal a y : ℂ)).re - (reflectMapOut φ 0).re

@[simp] theorem initialRealChart_zero (a : ℝ) (φ : ℂ → ℂ) : initialRealChart a φ 0=0 := by
  simp [initialRealChart]

theorem initialRealChart_order {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a)
    {K : Set ℂ} {φ : ℂ → ℂ} (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure K) :
    ContinuousOn (initialRealChart a φ) (Icc l r) ∧ StrictMonoOn (initialRealChart a φ) (Icc l r) := by
  let f := Sec7.targetChangeReal a
  have hm : StrictMonoOn f (Icc l r) := (Sec7.strictMonoOn_targetChangeReal_Iio ha).mono (fun x hx => hx.2.trans_lt hr)
  have hf : MapsTo f (Icc l r) (Icc (f l) (f r)) := by
    intro y hy
    exact ⟨hm.monotoneOn ⟨le_rfl,hl⟩ hy hy.1,hm.monotoneOn hy ⟨hl,le_rfl⟩ hy.2⟩
  have hfc : ContinuousOn f (Icc l r) := by
    intro y hy
    unfold f Sec7.targetChangeReal
    fun_prop (disch := exact sub_ne_zero.mpr (hy.2.trans_lt hr).ne')
  obtain ⟨hRc,hRm⟩ := reflected_real_interval hK hφ hc
  refine ⟨(hRc.comp hfc hf).sub continuousOn_const,?_⟩
  intro y hy z hz hyz
  exact sub_lt_sub_right (hRm (hf hy) (hf hz) (hm hy hz hyz)) _

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.initialRealChart_order

/-! The passive-target and obstacle-removal chart has an inverse on
a uniform closed relative neighborhood of a protected compact trace. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

def targetInitialChart (a : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  reflectMapOut φ (Sec7.targetChange a z) - ((reflectMapOut φ 0).re : ℂ)

def targetChartDomain (a l r : ℝ) (E : Set ℂ) : Set ℂ :=
  {z | z≠(a:ℂ) ∧ Sec7.targetChange a z∉closure E ∧ (z.im≠0 ∨ z.re∈Ioo l r)}

theorem targetChange_differentiableAt {a : ℝ} {z : ℂ} (hz : z≠(a:ℂ)) :
    DifferentiableAt ℂ (Sec7.targetChange a) z := by
  unfold Sec7.targetChange
  exact differentiableAt_id.div ((differentiableAt_const (a:ℂ)).sub differentiableAt_id)
    (sub_ne_zero.2 hz.symm)

theorem targetChartDomain_open (a l r : ℝ) (E : Set ℂ) : IsOpen (targetChartDomain a l r E) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with ⟨hn,hE,hr⟩
  have h₁ : {(a:ℂ)}ᶜ∈𝓝 z := isOpen_compl_singleton.mem_nhds hn
  have h₂ : Sec7.targetChange a ⁻¹' (closure E)ᶜ∈𝓝 z :=
    (targetChange_differentiableAt hn).continuousAt (isClosed_closure.isOpen_compl.mem_nhds hE)
  have h₃ : ({0}ᶜ : Set ℝ) ∈𝓝 z.im ∨ Ioo l r∈𝓝 z.re :=
    hr.imp (fun h => isOpen_compl_singleton.mem_nhds h) (fun h => isOpen_Ioo.mem_nhds h)
  have h₄ : {w : ℂ | w.im≠0 ∨ w.re∈Ioo l r}∈𝓝 z := by
    rcases h₃ with h|h
    · exact mem_of_superset (continuous_im.continuousAt h) fun w hw => Or.inl hw
    · exact mem_of_superset (continuous_re.continuousAt h) fun w hw => Or.inr hw
  exact inter_mem h₁ (inter_mem h₂ h₄)

theorem targetInitialChart_local {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a)
    {E : Set ℂ} {φ : ℂ → ℂ} (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E) :
    let U := targetChartDomain a l r E
    let f := targetInitialChart a φ
    (∀ z∈U∩Hbar, DifferentiableAt ℂ f z) ∧ InjOn f (U∩Hbar) ∧
      MapsTo f (U∩H) H ∧ (∀ z∈U, z.im=0 → (f z).im=0) := by
  intro U f
  have hreal (z : ℂ) (hz : z∈U) (hzi : z.im=0) :
      DifferentiableAt ℂ (reflectMapOut φ) (Sec7.targetChange a z) ∧
        (reflectMapOut φ (Sec7.targetChange a z)).im=0 := by
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzi)
    have ht := hz.2.1
    rw [he,Sec7.targetChange_ofReal] at ht ⊢
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ ht
    have hdis : Disjoint (ball (Sec7.targetChangeReal a z.re:ℂ) δ) E :=
      disjoint_left.2 fun w hw hwE => hb hw (subset_closure hwE)
    have h := reflectMapOut_protected hE hφ hδ hdis
    exact ⟨h.1.differentiableAt (ball_mem_nhds _ (by positivity)),
      h.2.2.2.2 _ (mem_ball_self (by positivity)) (ofReal_im _)⟩
  have hupper (z : ℂ) (hz : z∈U) (hzH : z∈H) :
      Sec7.targetChange a z∈H\E := ⟨Sec7.targetChange_mem_H ha hzH,fun h => hz.2.1 (subset_closure h)⟩
  have hF (z : ℂ) (hz : z∈U) (hzH : z∈H) :
      f z=φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ) := by
    exact congrArg (fun w => w-((reflectMapOut φ 0).re:ℂ))
      (reflectMapOut_of_pos φ (Sec7.targetChange_mem_H ha hzH))
  have hH : MapsTo f (U∩H) H := by
    intro z hz
    rw [hF z hz.1 hz.2]
    change 0 < (φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hφ.1.2.mapsTo (hupper z hz.1 hz.2)
  have hR : ∀ z∈U, z.im=0 → (f z).im=0 := by
    intro z hz hzi
    change (reflectMapOut φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ)).im=0
    rw [sub_im,ofReal_im,sub_zero]
    exact (hreal z hz hzi).2
  have hdiff : ∀ z∈U∩Hbar, DifferentiableAt ℂ f z := by
    intro z hz
    have hnn : 0≤z.im := hz.2
    have hd : DifferentiableAt ℂ (reflectMapOut φ) (Sec7.targetChange a z) := by
      rcases lt_or_eq_of_le hnn with hp|hp
      · have hD := hupper z hz.1 hp
        have hd' := hφ.1.1.differentiableAt (hE.isOpen.mem_nhds hD)
        have he : reflectMapOut φ =ᶠ[𝓝 (Sec7.targetChange a z)] φ := by
          filter_upwards [isOpen_H.mem_nhds hD.1] with w hw
          exact reflectMapOut_of_pos φ hw
        exact hd'.congr_of_eventuallyEq he
      · exact (hreal z hz.1 hp.symm).1
    exact (hd.comp z (targetChange_differentiableAt hz.1.1)).sub (differentiableAt_const ((reflectMapOut φ 0).re:ℂ))
  have hm := (initialRealChart_order ha hl hr hE hφ hc).2
  have hinj : InjOn f (U∩Hbar) := by
    intro z hz w hw he
    have hz' : 0≤z.im := hz.2
    have hw' : 0≤w.im := hw.2
    rcases lt_or_eq_of_le hz' with hzH|hzR <;> rcases lt_or_eq_of_le hw' with hwH|hwR
    · rw [hF z hz.1 hzH,hF w hw.1 hwH] at he
      exact (Sec7.bijOn_targetChange_H ha).injOn hzH hwH
        (hφ.1.2.injOn (hupper z hz.1 hzH) (hupper w hw.1 hwH) (sub_left_inj.mp he))
    · have h := congrArg Complex.im he
      rw [hR w hw.1 hwR.symm] at h
      exact absurd h (ne_of_gt (show 0<(f z).im from hH ⟨hz.1,hzH⟩))
    · have h := congrArg Complex.im he
      rw [hR z hz.1 hzR.symm] at h
      exact absurd h.symm (ne_of_gt (show 0<(f w).im from hH ⟨hw.1,hwH⟩))
    · have hzr : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzR.symm)
      have hwr : w=(w.re:ℂ) := Complex.ext rfl (by simpa using hwR.symm)
      have hzI : z.re∈Icc l r := Ioo_subset_Icc_self (hz.1.2.2.resolve_left (not_ne_iff.2 hzR.symm))
      have hwI : w.re∈Icc l r := Ioo_subset_Icc_self (hw.1.2.2.resolve_left (not_ne_iff.2 hwR.symm))
      have h := congrArg Complex.re he
      rw [hzr,hwr] at h
      simp only [f,targetInitialChart,Sec7.targetChange_ofReal,sub_re,ofReal_re] at h
      have hh : z.re=w.re := hm.injOn hzI hwI (show initialRealChart a φ z.re=initialRealChart a φ w.re from h)
      exact Complex.ext hh (hzR.symm.trans hwR)
  exact ⟨hdiff,hinj,hH,hR⟩

theorem target_initial_inverse {C : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E) :
    let f := targetInitialChart a φ
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧
      (∀ x∈C, g (f x)=x) ∧
      (∀ z∈D, g z∈targetChartDomain a l r E∩Hbar ∧ f (g z)=z) ∧
      (∀ z∈Hbar, ∀ x∈C, dist z (f x)<ε → z∈D) := by
  obtain ⟨hd,hi,hH,hR⟩ := targetInitialChart_local ha hl hr hE hφ hc
  exact buffered_inverse_collar hC hCH (targetChartDomain_open a l r E) hCU hd hi hH hR

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_initial_inverse

/-! The actual closed inner cap is a compact, filled, buffered set
for the initial passive-target chart. Thus its inverse is defined on
a uniform relative collar of the exact common observation chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_initial_chart_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x) :
    let a := A.wall x
    let l := A.wall L
    let r := A.wall R
    let E := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    let C := localCoord A.embed '' closure (points N.inner.inside)
    0<a ∧ l≤r ∧ r<a ∧ IsCompact C ∧ C⊆Hbar ∧ fillH C⊆C ∧ 0∈C ∧
      C⊆targetChartDomain a l r E ∧
      ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E := by
  intro a l r E C
  have ha : 0<a := right_anchor_wall_pos hN hA hx
  have hLR : L<R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  have hmid : Icc L x⊆N.middle.flat := fun y hy => ⟨hL.trans hy.1,hy.2.trans hx.2.le⟩
  have hout : ∀ y∈Icc L x, y∈N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 (hmid hy))).1
  have hLout := hout L ⟨le_rfl,(hLR.trans hRx).le⟩
  have hRout := hout R ⟨hLR.le,hRx.le⟩
  have hxout := hout x ⟨(hLR.trans hRx).le,le_rfl⟩
  have hlr : l<r := hA.2.2.2.2.2.2.2.2.1 hLout hRout hLR
  have hra : r<a := hA.2.2.2.2.2.2.2.2.1 hRout hxout hRx
  have hC : IsCompact C := (isCompact_closure_cap hN.1).image_of_continuousOn (launch_closed_inner_coordinate hN hA).1
  have hCbase : ∀ z∈closure (points N.inner.inside), 0≤z.im :=
    closure_minimal (fun z hz => (show 0<z.im from inside_le_hWin hN.1 hz).le) (isClosed_le continuous_const continuous_im)
  have hCH : C⊆Hbar := by
    rintro _ ⟨z,hz,rfl⟩
    rcases lt_or_eq_of_le (hCbase z hz) with h|h
    · exact (show 0<(localCoord A.embed z).im from (embed_pt hA (closure_inner_upper_subset_outer hN hz h)).2).le
    · have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using h.symm)
      have hflat := cap_real_mem_flat_of_closure hN.1 (he ▸ hz)
      rw [he,localCoord_real hA (Ioo_subset_Icc_self (flat_mem_outer hN hflat))]
      exact show 0≤((A.wall z.re:ℝ):ℂ).im by simp
  have hzero : 0∈C := by
    refine ⟨0,cap_real_mem_closure hN.1 (show 0∈N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩),?_⟩
    change value (A.embed (pt 0))=0
    rw [hA.2.1]
    rfl
  let e := affHomeo a ha (-1)
  let D := localCoord A.embed '' points N.outer.inside
  let K := H \ anchorMap a '' D
  have hD : D⊆H := by rintro z ⟨w,hw,rfl⟩; exact (embed_pt hA hw).2
  have hdE : Sec7.targetChange a '' D=e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    apply EqOn.image_eq
    intro z hz
    exact targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hEe : E=e '' K := by
    change H \ Sec7.targetChange a '' D=_
    rw [hdE]
    exact (image_affHomeo_diff_H (x := -1) ha _).symm
  have hdis := (launch_retarget_closed_inner hN hA hx).2
  have hCU : C⊆targetChartDomain a l r E := by
    rintro _ ⟨z,hz,rfl⟩
    have hn := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx z hz)
    refine ⟨hn,?_,?_⟩
    · intro hc
      rw [targetChange_eq_anchor_affine ha hn,hEe,← e.image_closure] at hc
      exact disjoint_left.1 hdis (e.injective.mem_set_image.1 hc) ⟨z,hz,rfl⟩
    · rcases lt_or_eq_of_le (hCbase z hz) with hp|hp
      · exact Or.inl (ne_of_gt (embed_pt hA (closure_inner_upper_subset_outer hN hz hp)).2)
      · have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hp.symm)
        have hf := cap_real_mem_flat_of_closure hN.1 (he ▸ hz)
        have hfo := Ioo_subset_Icc_self (flat_mem_outer hN hf)
        rw [he,localCoord_real hA hfo,ofReal_re]
        exact Or.inr ⟨hA.2.2.2.2.2.2.2.2.1 hLout hfo (hLi.trans_le hf.1),
          hA.2.2.2.2.2.2.2.2.1 hfo hRout (hf.2.trans_lt hRi)⟩
  exact ⟨ha,hlr.le,hra,hC,hCH,(launch_inner_fill hN hA).le.trans inter_subset_left,hzero,hCU,
    (target_wall_interval_clear hN hA hx hL hLi hRi hRx).2.2⟩

theorem launch_initial_inverse {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    let C := localCoord A.embed '' closure (points N.inner.inside)
    let f := targetInitialChart (A.wall x) φ
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧ f 0=0 ∧ g 0=0 ∧
      (∀ y∈C, g (f y)=y) ∧
      (∀ z∈Hbar, ∀ y∈C, dist z (f y)<ε → z∈D) := by
  intro C f
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hgf,hfg,hcol⟩ :=
    target_initial_inverse hC hCH ha hlr hra hE hφ hclear hCU
  have hR := (targetInitialChart_local ha hlr hra hE hφ hclear).2.2.2 0 (hCU hzero) (by simp)
  have hf0 : f 0=0 := by
    apply Complex.ext
    · simp [f,targetInitialChart,Sec7.targetChange]
    · exact hR.trans (by simp)
  have hg0 : g 0=0 := (congrArg g hf0).symm.trans (hgf 0 hzero)
  exact ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hf0,hg0,hgf,hcol⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_initial_chart_data
#print axioms IGBlueprint.Lib.N4_1.launch_initial_inverse

/-! Protected hull geometry depends only on the continuous stopped
driver and its compact containing cap, including inverse reference
records which need no probability law in the original coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem launch_target_outer_hull {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r) :
    IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) := by
  let a := A.wall x
  have ha : 0<a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let D := localCoord A.embed '' points N.outer.inside
  have hD : D⊆H := by rintro _ ⟨z,hz,rfl⟩; exact (embed_pt hA hz).2
  have he : Sec7.targetChange a '' D=e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    exact EqOn.image_eq fun z hz => targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hxmid : x∈N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  change IsHPHull (QuantumZipper.H \ Sec7.targetChange a '' D)
  rw [he]
  change IsHPHull (QuantumZipper.H \ affHomeo a ha (-1) '' (anchorMap a '' D))
  rw [← image_affHomeo_diff_H ha]
  exact (launch_retarget_hull hN hA (cap_real_mem_closure hN.2.1 hxmid)).image_affHomeo ha

theorem protected_launch_hull_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {P : Set ℂ} (hP : P⊆localCoord A.embed '' closure (points N.inner.inside)) :
    let a := A.wall x
    let l := A.wall L
    let r := A.wall R
    let E := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    (a:ℂ)∉closure P ∧ (l:ℂ)∉closure P ∧ (r:ℂ)∉closure P ∧ IsHPHull E ∧
      Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) ∧
      (Sec7.targetChangeReal a l:ℂ)∉closure (Sec7.targetChange a '' P) ∧
      (Sec7.targetChangeReal a r:ℂ)∉closure (Sec7.targetChange a '' P) := by
  intro a l r E
  let C := localCoord A.embed '' closure (points N.inner.inside)
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hPcl : closure P⊆C := closure_minimal hP hC.isClosed
  have hna : (a:ℂ)∉C := fun h => (hCU h).1 rfl
  have hnl : (l:ℂ)∉C := by
    intro h
    exact (lt_irrefl l) (show l<l from (hCU h).2.2.resolve_left (by simp) |>.1)
  have hnr : (r:ℂ)∉C := by
    intro h
    exact (lt_irrefl r) (show r<r from (hCU h).2.2.resolve_left (by simp) |>.2)
  have hm : ContinuousOn (Sec7.targetChange a) C := fun z hz =>
    (targetChange_differentiableAt (hCU hz).1).continuousAt.continuousWithinAt
  have hMC : IsCompact (Sec7.targetChange a '' C) := hC.image_of_continuousOn hm
  have hCl : closure (Sec7.targetChange a '' P)⊆Sec7.targetChange a '' C :=
    closure_minimal (image_mono hP) hMC.isClosed
  have hdis : Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) := by
    apply disjoint_left.2
    intro z hz hzP
    have hmem : z∈Sec7.targetChange a '' C := by
      rcases hzP with h|h
      · exact ⟨0,hzero,by simp [Sec7.targetChange,h]⟩
      · exact hCl h
    obtain ⟨w,hw,rfl⟩ := hmem
    exact (hCU hw).2.1 hz
  have he (p : ℝ) (hp : (p:ℂ)∉C) (hpa : p<a) :
      (Sec7.targetChangeReal a p:ℂ)∉closure (Sec7.targetChange a '' P) := by
    intro h
    obtain ⟨w,hw,he⟩ := hCl h
    rw [← Sec7.targetChange_ofReal] at he
    have h' := congrArg (Sec7.targetChangeInv a) he
    rw [Sec7.targetChangeInv_targetChange ha.ne' (hCU hw).1,Sec7.targetChangeInv_targetChange ha.ne'
      (Complex.ofReal_injective.ne hpa.ne)] at h'
    exact hp (h' ▸ hw)
  exact ⟨fun h => hna (hPcl h),fun h => hnl (hPcl h),fun h => hnr (hPcl h),
    launch_target_outer_hull hN hA hx,hdis,he l hnl (hlr.trans_lt hra),he r hnr hra⟩

/-- Passive retargeting through a finite protected hull, using the
same pull-data construction as a first-edge launch. -/
theorem passive_target_rate_of_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {a : ℝ} (ha : 0<a) {T : ℝ≥0} (hT : 0<T)
    (hclear : (a:ℂ)∉closure (fwdHull W T)) :
    ∃ (S : ℝ≥0) (vk : ℝ≥0 → ℝ) (V : ℝ → ℝ), T<S ∧
      Zhan.Retarget.PullData (fun t => W t) vk a (S:ℝ≥0∞) ∧ Continuous V ∧ V 0=0 ∧
      (∀ r∈Icc 0 (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T),
        V r=Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal) ∧
      fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
        Sec7.targetChange a '' fwdHull W T := by
  obtain ⟨S,hTS,vk,hP⟩ := exists_passive_pullData_beyond hW hW0 ha hT hclear
  obtain ⟨R,hTR,hRS⟩ := exists_between hTS
  have hRS' : (R : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hRS
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  obtain ⟨U,V,hUc,hVc,hU0,hV0,hUeq,hVeq,-⟩ := hP.local_hull hRS'
  have hRate := (hP.sep.isSep_of_lt hRS').isRate ha
  have htR : (T : ℝ) < R := by exact_mod_cast hTR
  have hclock : Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T <
      Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) R :=
    hRate.clk_lt ⟨T.coe_nonneg,htR.le⟩ ⟨R.coe_nonneg,le_rfl⟩ htR
  have hreal : fwdHull (fun s : ℝ => W s.toNNReal) T=fwdHull W T :=
    InteractingSLE.fwdHull_eq_of_eqOn T.coe_nonneg htR fun r hr => by rw [Real.coe_toNNReal _ hr.1]
  have hret := hP.fwdHull_newDrv_eq hTS'
  have heq : fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
      fwdHull (fun r : ℝ => Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal)
        (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T) :=
    InteractingSLE.fwdHull_eq_of_eqOn (hRate.clk_nonneg ⟨T.coe_nonneg,htR.le⟩) hclock hVeq
  exact ⟨S,vk,V,hTS,hP,hVc,hV0,fun r hr => hVeq _ ⟨hr.1,hr.2.trans hclock.le⟩,
    heq.trans (hret.trans (congrArg (fun K => Sec7.targetChange a '' K) hreal))⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_launch_hull_data
