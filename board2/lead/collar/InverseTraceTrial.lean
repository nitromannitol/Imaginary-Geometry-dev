import InteractingSLE.Foundations.Loewner.YuanTrace
import Mathlib.Topology.MetricSpace.Thickening
import InteractingSLE.Spec.Sec7.R5LfReflect
import IGBlueprint.Lib.N4_1ReflectionOrientation
import InteractingSLE.Spec.Sec7.ContinuityTargetChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import InteractingSLE.Foundations.Loewner.ConformalImageUnion
import InteractingSLE.Spec.Sec7.CounterflowProb2Hull
import InteractingSLE.Spec.Supplement.SB2FinHull
import InteractingSLE.Spec.Sec5.CrossRestartMobius
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import Mathlib.Topology.UniformSpace.HeineCantor
import InteractingSLE.Spec.Sec6.DrivingCriterion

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

/-! The common cap map carries the filled path hull to the filling
of the actual mapped trace. The proof uses the relative frontier
inside the half-plane and therefore also applies to nonsimple traces. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem mapped_filling_of_chart {Γ D : Set ℂ} (hΓ : IsCompact Γ)
    (hΓH : ∀ z∈Γ, 0≤z.im) (hA : IsHPHull (fillH Γ))
    (hD : IsOpen D) (hDH : D⊆H) (hAD : fillH Γ⊆D)
    {φ g : ℂ → ℂ} (hφ : IsConformalBijection φ D H) (hφA : IsHPHull (φ '' fillH Γ))
    (hg : ContinuousOn g Γ) (he : ∀ z∈Γ, z∈H → g z=φ z)
    (hr : ∀ z∈Γ, z.im=0 → (g z).im=0) :
    fillH (g '' Γ)=φ '' fillH Γ := by
  let A := fillH Γ
  have hopen : ∀ U : Set ℂ, IsOpen U → U ⊆ D → IsOpen (φ '' U) :=
    fun U hU hUD => QuantumZipper.CA.isOpen_image_of_injOn hD hφ.1 hφ.2.injOn hU hUD
  apply (Sec7.Coding.eq_fillH_of_frontier_subset (hΓ.image_of_continuousOn hg).isClosed hφA.1 hφA.2.1
    hφA.2.2.2.isPathConnected.isConnected.isPreconnected ?_ ?_).symm
  · rintro z ⟨⟨x,hx,rfl⟩,hz⟩
    have hxH : x ∈ H := by
      change 0 < x.im
      rcases (hΓH x hx).eq_or_lt with hx'|hx'
      · exact (ne_of_gt (show 0 < (g x).im from hz) (hr x hx hx'.symm)).elim
      · exact hx'
    exact ⟨x,⟨hxH,Or.inl (subset_closure hx)⟩,(he x hx hxH).symm⟩
  · intro z hz
    obtain ⟨x,hxD,rfl⟩ := hφ.2.surjOn hz.2
    have hxcl : x ∈ closure A := by
      by_contra hn
      let U := D ∩ (closure A)ᶜ
      have hU : IsOpen U := hD.inter isClosed_closure.isOpen_compl
      have hUφ := hopen U hU inter_subset_left
      have hxU : x ∈ U := ⟨hxD,hn⟩
      obtain ⟨y,hy,hya⟩ := mem_closure_iff_nhds.1 hz.1.1 _ (hUφ.mem_nhds ⟨x,hxU,rfl⟩)
      obtain ⟨u,hu,rfl⟩ := hy
      obtain ⟨v,hv,hev⟩ := hya
      have huv := hφ.2.injOn (hAD hv) hu.1 hev
      exact hu.2 (subset_closure (huv ▸ hv))
    have hxfr : x ∈ frontier A := by
      refine ⟨hxcl,fun h => hz.1.2 ?_⟩
      have hiD := interior_subset.trans hAD
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset
        ((hopen (interior A) isOpen_interior hiD).mem_nhds ⟨x,h,rfl⟩) (image_mono interior_subset))
    have hxΓ : x ∈ Γ := hΓ.isClosed.closure_eq ▸
      InteractingSLE.Theorem14.SB.FinRel.frontier_fillH_inter_H_subset Γ ⟨hxfr,(hDH hxD)⟩
    exact ⟨x,hxΓ,he x hxΓ (hDH hxD)⟩

set_option maxHeartbeats 500000 in
theorem mapped_filling {Γ K : Set ℂ} (hΓ : IsCompact Γ)
    (hΓH : ∀ z ∈ Γ, 0 ≤ z.im) (hA : IsHPHull (fillH Γ)) (hK : IsHPHull K)
    (hd : Disjoint (closure K) (closure (fillH Γ)))
    {φ g : ℂ → ℂ} (hφ : IsMapOut K φ) (hg : ContinuousOn g Γ)
    (he : ∀ z ∈ Γ, z ∈ H → g z = φ z)
    (hr : ∀ z ∈ Γ, z.im = 0 → (g z).im = 0) :
    fillH (g '' Γ) = φ '' fillH Γ := by
  let D := H \ K
  let A := fillH Γ
  have hAD : A ⊆ D := fun z hz => ⟨hA.1 hz,fun hk => disjoint_left.1 hd (subset_closure hk) (subset_closure hz)⟩
  have hφA : IsHPHull (φ '' A) := hφ.isHPHull_image_of_disjoint_closure hK hA hd
  exact mapped_filling_of_chart hΓ hΓH hA hK.isOpen sdiff_subset hAD hφ.1 hφA hg he hr

end IGBlueprint.Lib.N4_1

/-! Passive re-targeting maps the filling of every finite protected
trace to the filling of its actual Möbius image. Subsequent
obstacle removal therefore acts on the generating trace itself. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem targetChange_filling {a : ℝ} (ha : 0<a) {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (hΓH : ∀ z∈Γ, 0≤z.im) (hne : (a:ℂ)∉Γ)
    (hA : IsHPHull (fillH Γ)) (hφA : IsHPHull (Sec7.targetChange a '' fillH Γ)) :
    fillH (Sec7.targetChange a '' Γ)=Sec7.targetChange a '' fillH Γ := by
  have hhol : DifferentiableOn ℂ (Sec7.targetChange a) H := by
    unfold Sec7.targetChange
    exact differentiableOn_id.div ((differentiableOn_const (a:ℂ)).sub differentiableOn_id)
      (fun z hz => sub_ne_zero.2 (Sec7.ne_ofReal_of_mem_H hz a).symm)
  have hφ : IsConformalBijection (Sec7.targetChange a) H H := ⟨hhol,Sec7.bijOn_targetChange_H ha⟩
  have hc : ContinuousOn (Sec7.targetChange a) Γ := by
    unfold Sec7.targetChange
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun z hz => sub_ne_zero.2 (fun e => hne (e ▸ hz)))
  exact mapped_filling_of_chart hΓ hΓH hA isOpen_H subset_rfl hA.1 hφ hφA hc
    (fun _ _ _ => rfl) (fun z hz hzi => by rw [Sec7.im_targetChange,hzi,mul_zero,zero_div])

end IGBlueprint.Lib.N4_1

/-! Every compact subtrace of the protected cap has its filling
carried exactly by the normalized common chart. This applies to
inverse images of arbitrary directed reference prefixes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem targetChange_hull {a : ℝ} (ha : 0<a) {K : Set ℂ} (hK : IsHPHull K)
    (hn : (a:ℂ)∉closure K) : IsHPHull (Sec7.targetChange a '' K) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hn
  have hdis : Disjoint (ball (Sec5.CrossRestart.mobPole (-1) a:ℂ) δ) K := by
    have he : Sec5.CrossRestart.mobPole (-1) a=a := by simp [Sec5.CrossRestart.mobPole]
    rw [he]
    exact disjoint_left.2 fun z hz hk => hball hz (subset_closure hk)
  have h := Sec5.CrossRestart.isHPHull_image (a := 1) (b := 0) (c := -1) (d := a)
    (by simpa using ha) (by norm_num) hK hδ hdis
  have he : QuantumZipper.CA.realMobius 1 0 (-1) a=Sec7.targetChange a := by
    ext z
    simp [QuantumZipper.CA.realMobius,Sec7.targetChange,sub_eq_add_neg,add_comm]
  rwa [he] at h

theorem protected_chart_filling {C Γ : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hΓ : IsCompact Γ) (hΓC : Γ⊆C) (hΓA : IsHPHull (fillH Γ))
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E) :
    fillH (targetInitialChart a φ '' Γ)=targetInitialChart a φ '' fillH Γ := by
  let U := targetChartDomain a l r E
  let f := targetInitialChart a φ
  let m := Sec7.targetChange a
  let A := fillH Γ
  let B := m '' A
  let Q := m '' Γ
  have hAC : A⊆C := (fillH_mono hΓC).trans hfillC
  have hneC : (a:ℂ)∉C := fun h => (hCU h).1 rfl
  have hm : ContinuousOn m C := fun z hz =>
    (targetChange_differentiableAt (hCU hz).1).continuousAt.continuousWithinAt
  have hB : IsHPHull B := targetChange_hull ha hΓA
    (fun h => hneC (closure_minimal hAC hC.isClosed h))
  have hQc : IsCompact Q := hΓ.image_of_continuousOn (hm.mono hΓC)
  have hQH : ∀ z∈Q, 0≤z.im := by
    rintro _ ⟨w,hw,rfl⟩
    have h := hCH (hΓC hw)
    change 0≤(m w).im
    rw [Sec7.im_targetChange]
    exact div_nonneg (mul_nonneg ha.le h) (Complex.normSq_nonneg _)
  have hQE : ∀ z∈m '' C, z∉closure E := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hCU hw).2.1
  have hmC : IsCompact (m '' C) := hC.image_of_continuousOn hm
  have hdis : Disjoint (closure E) (closure B) := by
    exact disjoint_left.2 fun z hz hzB => hQE z (closure_minimal (image_mono hAC) hmC.isClosed hzB) hz
  have heq : fillH Q=B :=
    targetChange_filling ha hΓ (fun z hz => hCH (hΓC hz)) (fun h => hneC (hΓC h)) hΓA hB
  have hQcR : ContinuousOn (reflectMapOut φ) Q := by
    intro z hz
    have hclear := hQE z (image_mono hΓC hz)
    rcases lt_or_eq_of_le (hQH z hz) with hp|hp
    · have hd := hφ.1.1.differentiableAt (hE.isOpen.mem_nhds ⟨hp,fun h => hclear (subset_closure h)⟩)
      have he : reflectMapOut φ =ᶠ[𝓝 z] φ := by
        filter_upwards [isOpen_H.mem_nhds hp] with w hw
        exact reflectMapOut_of_pos φ hw
      exact (hd.congr_of_eventuallyEq he).continuousAt.continuousWithinAt
    · have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hp.symm)
      rw [hz'] at hclear
      obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
      have hD : Disjoint (ball (z.re:ℂ) δ) E :=
        disjoint_left.2 fun w hw hwE => hball hw (subset_closure hwE)
      have hd := (reflectMapOut_protected hE hφ hδ hD).1.differentiableAt (ball_mem_nhds _ (by positivity))
      rw [← hz'] at hd
      exact hd.continuousAt.continuousWithinAt
  have hreal : ∀ z∈Q, z.im=0 → (reflectMapOut φ z).im=0 := by
    intro z hz hzi
    have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzi)
    have hclear := hQE z (image_mono hΓC hz)
    rw [hz'] at hclear ⊢
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
    have hD : Disjoint (ball (z.re:ℂ) δ) E :=
      disjoint_left.2 fun w hw hwE => hball hw (subset_closure hwE)
    exact (reflectMapOut_protected hE hφ hδ hD).2.2.2.2 _ (mem_ball_self (by positivity)) (ofReal_im _)
  have hh : fillH (reflectMapOut φ '' Q)=φ '' B := by
    have h := mapped_filling hQc hQH (heq.symm ▸ hB) hE
      (by rw [heq]; exact hdis) hφ hQcR (fun z _ hz => reflectMapOut_of_pos φ hz) hreal
    rwa [heq] at h
  let e := affHomeo 1 one_pos (-(reflectMapOut φ 0).re)
  have hf : f=e ∘ reflectMapOut φ ∘ m := by
    ext z
    simp [f,targetInitialChart,e,m,coe_affHomeo,sub_eq_add_neg]
  have hAB : φ '' B=reflectMapOut φ '' B := by
    apply EqOn.image_eq
    intro z hz
    exact (reflectMapOut_of_pos φ (hB.1 hz)).symm
  change fillH (f '' Γ)=f '' A
  have hΓ' : f '' Γ=e '' (reflectMapOut φ '' Q) := by
    simp only [hf,Q,image_image,Function.comp_apply]
  have hA' : f '' A=e '' (reflectMapOut φ '' B) := by
    simp only [hf,B,image_image,Function.comp_apply]
  rw [hΓ',hA']
  change fillH (affHomeo 1 one_pos (-(reflectMapOut φ 0).re) '' (reflectMapOut φ '' Q))=_
  rw [fillH_image_affHomeo,hh,hAB]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_chart_filling

/-! Uniform simple approximations pass through a conformal coordinate
defined on a compact relative neighborhood of the closed trace.
The resulting nonsimple curve has a continuous Loewner driver
whenever its filled prefixes are strictly increasing. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem mapped_simple_approx {η : ℝ → ℂ} {T : ℝ} (hη : Sec6.HasSimpleApproxOn η T)
    {D : Set ℂ} (hD : IsCompact D) (hηD : MapsTo η (Icc 0 T) D)
    {g : ℂ → ℂ} (hg : ContinuousOn g D) (hi : InjOn g D)
    (hg0 : g 0=0) (hgH : MapsTo g (D∩H) H)
    (hcollar : ∃ ε>0, ∀ z∈Hbar, ∀ t∈Icc 0 T, dist z (η t)<ε → z∈D) :
    Sec6.HasSimpleApproxOn (g ∘ η) T := by
  obtain ⟨γ,hγ,hlim⟩ := hη
  obtain ⟨ε,hε,hεD⟩ := hcollar
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim ε hε)
  have hγH (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : γ n t∈Hbar := by
    by_cases ht0 : t=0
    · subst t
      rw [(hγ n).2.2.1]
      exact show 0≤(0:ℂ).im by simp
    · exact QuantumZipper.H_subset_Hbar ((hγ n).2.2.2 ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩)
  have hγD (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : γ (N+n) t∈D :=
    hεD _ (hγH _ t ht) _ ht (by rw [dist_comm]; exact hN _ (Nat.le_add_right _ _) t ht)
  refine ⟨fun n => g ∘ γ (N+n),?_ ,?_⟩
  · intro n
    refine ⟨hg.comp (hγ (N+n)).1 (hγD n),?_,?_,?_⟩
    · exact hi.comp (hγ (N+n)).2.1 (hγD n)
    · simp [Function.comp_def,(hγ (N+n)).2.2.1,hg0]
    · intro t ht
      exact hgH ⟨hγD n t ⟨ht.1.le,ht.2⟩,(hγ (N+n)).2.2.2 ht⟩
  · have hu := hD.uniformContinuousOn_of_continuous hg
    rw [Metric.uniformContinuousOn_iff] at hu
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    obtain ⟨δ,hδ,hδg⟩ := hu e he
    obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hlim δ hδ)
    filter_upwards [eventually_ge_atTop n] with k hk t ht
    exact hδg _ (hηD ht) _ (hγD k t ht) (hn _ (hk.trans (Nat.le_add_left _ _)) t ht)

theorem mapped_loewner_of_simple_approx {η : ℝ → ℂ} {T : ℝ} (hT : 0<T)
    (hη : Sec6.HasSimpleApproxOn η T) (hηc : ContinuousOn η (Icc 0 T)) (hη0 : η 0=0)
    {D : Set ℂ} (hD : IsCompact D) (hηD : MapsTo η (Icc 0 T) D)
    {g : ℂ → ℂ} (hg : ContinuousOn g D) (hi : InjOn g D)
    (hg0 : g 0=0) (hgH : MapsTo g (D∩H) H)
    (hcollar : ∃ ε>0, ∀ z∈Hbar, ∀ t∈Icc 0 T, dist z (η t)<ε → z∈D)
    (hmono : StrictMonoOn (fun t => fillH ((g ∘ η) '' Icc 0 t)) (Icc 0 T)) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0=0 ∧ ∃ s : ℝ → ℝ, s 0=0 ∧ StrictMonoOn s (Icc 0 T) ∧
      ContinuousOn s (Icc 0 T) ∧ ∀ t∈Icc 0 T, fwdHull W (s t)=fillH ((g ∘ η) '' Icc 0 t) := by
  obtain ⟨γ,hγ,hlim⟩ := mapped_simple_approx hη hD hηD hg hi hg0 hgH hcollar
  exact YuanCharacterisation.exists_loewner_of_simpleApprox hT (hg.comp hηc hηD)
    (by simp [Function.comp_def,hη0,hg0]) hmono hγ hlim

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mapped_loewner_of_simple_approx

/-! A reference trace contained in the common closed image cap can be
read in the original launch coordinate, including nonsimple contacts.
The inverse-filled hulls are strictly increasing because their
forward images are the strictly increasing reference hulls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem inverse_trace_driver {C : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hzero : 0∈C)
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E)
    {η : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hη : Sec6.HasSimpleApproxOn η T)
    (hηc : ContinuousOn η (Icc 0 T)) (hη0 : η 0=0)
    (hηC : MapsTo η (Icc 0 T) (targetInitialChart a φ '' C))
    (hmono : StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 T)) :
    let f := targetInitialChart a φ
    ∃ (g : ℂ → ℂ) (W s : ℝ → ℝ), Continuous W ∧ W 0=0 ∧
      ContinuousOn (g ∘ η) (Icc 0 T) ∧ (g ∘ η) 0=0 ∧
      MapsTo (g ∘ η) (Icc 0 T) C ∧ (∀ t∈Icc 0 T, f (g (η t))=η t) ∧
      s 0=0 ∧ StrictMonoOn s (Icc 0 T) ∧ ContinuousOn s (Icc 0 T) ∧
      ∀ t∈Icc 0 T, fwdHull W (s t)=fillH ((g ∘ η) '' Icc 0 t) := by
  intro f
  obtain ⟨D,g,ε,hD,hε,hCD,hgc,hgi,hgH,hgf,hfg,hcol⟩ :=
    target_initial_inverse hC hCH ha hl hr hE hφ hc hCU
  have hf0 : f 0=0 := by
    apply Complex.ext
    · simp [f,targetInitialChart,Sec7.targetChange]
    · exact (targetInitialChart_local ha hl hr hE hφ hc).2.2.2 0 (hCU hzero) (by simp)
  have hg0 : g 0=0 := (congrArg g hf0).symm.trans (hgf 0 hzero)
  have hηD : MapsTo η (Icc 0 T) D := fun t ht => hCD (hηC ht)
  have hζc : ContinuousOn (g ∘ η) (Icc 0 T) := hgc.comp hηc hηD
  have hζ0 : (g ∘ η) 0=0 := by simp [Function.comp_def,hη0,hg0]
  have hζC : MapsTo (g ∘ η) (Icc 0 T) C := by
    intro t ht
    obtain ⟨x,hx,he⟩ := hηC ht
    change g (η t)∈C
    rw [← he,hgf x hx]
    exact hx
  have hback : ∀ t∈Icc 0 T, f (g (η t))=η t := fun t ht => (hfg _ (hηD ht)).2
  have hfill (t : ℝ) (ht : t∈Icc 0 T) :
      f '' fillH ((g ∘ η) '' Icc 0 t)=fillH (η '' Icc 0 t) := by
    have hsub : Icc (0:ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
    have hcomp : IsCompact ((g ∘ η) '' Icc 0 t) := isCompact_Icc.image_of_continuousOn (hζc.mono hsub)
    have hA : IsHPHull (fillH ((g ∘ η) '' Icc 0 t)) :=
      YuanCharacterisation.isHPHull_fillH_image (hζc.mono hsub) ht.1 hζ0
    have h := protected_chart_filling hC hCH hfillC hcomp
      (image_subset_iff.2 (fun _ hu => hζC (hsub hu))) hA ha hl hr hE hφ hc hCU
    rw [← h,image_image]
    congr 1
    exact EqOn.image_eq fun u hu => hback u (hsub hu)
  have hstrict : StrictMonoOn (fun t => fillH ((g ∘ η) '' Icc 0 t)) (Icc 0 T) := by
    intro u hu v hv huv
    apply lt_of_le_of_ne (fillH_mono (image_mono (Icc_subset_Icc_right huv.le)))
    intro he
    have he' := congrArg (fun K => f '' K) he
    rw [hfill u hu,hfill v hv] at he'
    exact (hmono hu hv huv).ne he'
  obtain ⟨W,hW,hW0,s,hs0,hsm,hsc,hshull⟩ := mapped_loewner_of_simple_approx hT hη hηc hη0
    hD hηD hgc hgi hg0 hgH
    ⟨ε,hε,fun z hz t ht hd => by
      obtain ⟨x,hx,he⟩ := hηC ht
      exact hcol z hz x hx (he ▸ hd)⟩ hstrict
  exact ⟨g,W,s,hW,hW0,hζc,hζ0,hζC,hback,hs0,hsm,hsc,hshull⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.inverse_trace_driver
