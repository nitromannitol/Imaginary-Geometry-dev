import InteractingSLE.Foundations.Loewner.YuanTrace
import Mathlib.Topology.MetricSpace.Thickening
import InteractingSLE.Spec.Sec7.R5LfReflect
import IGBlueprint.Lib.N4_1ReflectionOrientation
import InteractingSLE.Spec.Sec7.ContinuityTargetChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import IGBlueprint.Lib.N4_1TargetInterval
import InteractingSLE.Foundations.Loewner.ConformalImageUnion
import InteractingSLE.Spec.Sec7.CounterflowProb2Hull
import InteractingSLE.Spec.Supplement.SB2FinHull
import InteractingSLE.Spec.Sec5.CrossRestartMobius
import InteractingSLE.Foundations.Loewner.YuanCharacterisationSimple
import Mathlib.Topology.UniformSpace.HeineCantor
import InteractingSLE.Spec.Sec6.DrivingCriterion
import InteractingSLE.Frozen.Spec.IsGeneratingTrace
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Foundations.Loewner.YuanSimpleApprox
import IGBlueprint.Lib.N4_3Start
import InteractingSLE.Spec.Sec7.ContinuityProbCollision
import QuantumZipper.Proofs.RS.HullBasics
import InteractingSLE.Foundations.Loewner.HullFilling
import Mathlib.Topology.Order.IntermediateValue
import IGBlueprint.Lib.N4_1Cut
import QuantumZipper.Proofs.Thm14.FromThm13
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_2Restart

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

/-! At a finite positive continuation threshold or cap exit,
the continuous stopped trace fills the actual hull at the closed
horizon. This includes any pocket completed at the last contact. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem closed_generating_hull {T : ℝ≥0} (hT : 0<T) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (hw0 : w 0=0) {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace w T η) :
    fwdHull (fun t : ℝ => w t.toNNReal) T=fillH (η '' Icc 0 T) := by
  let W := fun r : ℝ => w r.toNNReal
  let γ := fun r : ℝ => η r.toNNReal
  have hηc : ContinuousOn η (Icc 0 T) := hη.2.1.mono (fun _ ht => ENNReal.coe_le_coe.2 ht.2)
  have hγc : ContinuousOn γ (Icc 0 (T:ℝ)) := hηc.comp continuous_real_toNNReal.continuousOn
    (fun t ht => ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩)
  have hIm (r : ℝ) (hr : 0≤r) : γ '' Icc 0 r=η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [γ]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have htrace : IsLoewnerTraceLT W T γ := by
    refine ⟨by simpa [γ] using hη.1,hγc.mono Ico_subset_Icc_self,?_⟩
    intro r hr hrT
    have hrT' : (r.toNNReal:ℝ≥0∞)<T :=
      ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hr).2 hrT)
    have hfill := hη.2.2 r.toNNReal hrT'
    have hcompact := isCompact_Icc.image_of_continuousOn (hηc.mono (Icc_subset_Icc_right (ENNReal.coe_lt_coe.1 hrT').le))
    have heq := (fillH_eq_iff_isFilling_of_isClosed hcompact.isBounded hcompact.isClosed
      (fun z hz => hz.1)).1 hfill
    rw [hIm r hr]
    rw [Real.coe_toNNReal _ hr] at heq
    exact heq
  have heq := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT htrace
    (hw.comp continuous_real_toNNReal) (by simpa [W] using hw0) (NNReal.coe_pos.2 hT) hγc
  rw [hIm T T.coe_nonneg,Real.toNNReal_coe] at heq
  exact heq

end IGBlueprint.Lib.N4_1

/-! A trace continuous through its finite terminal capacity is
still uniformly approximable by simple curves. Reparametrize a
strictly earlier approximant onto the whole closed interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open InteractingSLE
open QuantumZipper (H)
namespace IGBlueprint.Lib.N4_1

theorem finite_closed_simple_approx {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}
    (hT : 0<T) (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (hc : ContinuousOn η (Icc 0 T)) : Sec6.HasSimpleApproxOn η T := by
  have existsApprox (ε : ℝ) (hε : 0<ε) :
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 T) ∧ InjOn γ (Icc 0 T) ∧ γ 0=0 ∧
        MapsTo γ (Ioc 0 T) H ∧ ∀ t∈Icc 0 T, dist (γ t) (η t)<ε := by
    obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
    obtain ⟨R,hR0,hRT⟩ := exists_between (show max 0 (T-δ)<T by
      exact max_lt hT (sub_lt_self _ hδ))
    have hR : 0<R := (le_max_left _ _).trans_lt hR0
    have hTR : T-R<δ := by
      have h := (le_max_right 0 (T-δ)).trans_lt hR0
      linarith
    obtain ⟨γ,hγ,hconv⟩ := hη.hasSimpleApproxOn hW hW0 hRT
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hconv (ε/2) (by positivity)).exists
    let k := R/T
    have hk : 0<k := div_pos hR hT
    have hk1 : k≤1 := (div_le_one hT).2 hRT.le
    have hkT : T*k=R := by dsimp [k]; field_simp
    have hmap (t : ℝ) (ht : t∈Icc 0 T) : t*k∈Icc 0 R :=
      ⟨mul_nonneg ht.1 hk.le,(mul_le_mul_of_nonneg_right ht.2 hk.le).trans_eq hkT⟩
    refine ⟨fun t => γ n (t*k),(hγ n).1.comp (continuous_id.mul continuous_const).continuousOn hmap,
      ?_,by simp [(hγ n).2.2.1],?_,?_⟩
    · intro t ht s hs he
      exact mul_right_cancel₀ hk.ne' ((hγ n).2.1 (hmap t ht) (hmap s hs) he)
    · intro t ht
      exact (hγ n).2.2.2 ⟨mul_pos ht.1 hk,(hmap t ⟨ht.1.le,ht.2⟩).2⟩
    · intro t ht
      have htR := hmap t ht
      have htT : t*k∈Icc 0 T := ⟨htR.1,htR.2.trans hRT.le⟩
      have hdist : dist (t*k) t<δ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 (mul_le_of_le_one_right ht.1 hk1))]
        have hle := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hk1)
        nlinarith [hkT]
      calc
        _ ≤ dist (γ n (t*k)) (η (t*k)) + dist (η (t*k)) (η t) := dist_triangle _ _ _
        _ < ε := by
          have h₁ : dist (γ n (t*k)) (η (t*k))<ε/2 := by rw [dist_comm]; exact hn (t*k) htR
          linarith [h₁,hδc (t*k) htT t ht hdist]
  have hex (n : ℕ) := existsApprox (1/((n:ℝ)+1)) (by positivity)
  choose γ hγc hγi hγ0 hγH hγdist using hex
  refine ⟨γ,fun n => ⟨hγc n,hγi n,hγ0 n,hγH n⟩,Metric.tendstoUniformlyOn_iff.2 ?_⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop n] with k hk t ht
  have hnk : (n:ℝ)≤k := Nat.cast_le.2 hk
  rw [dist_comm]
  exact (hγdist k t ht).trans_le ((one_div_le_one_div_of_le (by positivity) (by linarith : (n:ℝ)+1≤k+1)).trans hn.le)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_closed_simple_approx

/-! Any finite positive closed prefix of a generated reference stage
has strictly increasing filled hulls and uniform simple approximation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem reference_closed_trace {a : Stage} (ha : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0=0) {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) :
    let η := fun r : ℝ => a.η r.toNNReal
    ContinuousOn η (Icc 0 (T:ℝ)) ∧ η 0=0 ∧ Sec6.HasSimpleApproxOn η T ∧
      StrictMonoOn (fun t => fillH (η '' Icc 0 t)) (Icc 0 (T:ℝ)) := by
  intro η
  let W := fun r : ℝ => a.W r.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have h0 : W 0=0 := by simpa [W] using hW0
  have hη0 : η 0=0 := by simpa [η] using ha.1.1
  have hηc : Continuous η := (N4_3Start.eta_continuous ha).comp continuous_real_toNNReal
  have hI (r : ℝ) (hr : 0≤r) : η '' Icc 0 r=a.η '' Icc 0 r.toNNReal := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.toNNReal,⟨bot_le,Real.toNNReal_le_toNNReal hu.2⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(u:ℝ),⟨u.coe_nonneg,?_⟩,by simp [η]⟩
      rw [← Real.coe_toNNReal _ hr]
      exact NNReal.coe_le_coe.2 hu.2
  have hfill (r : ℝ) (hr : r∈Icc 0 (T:ℝ)) : fwdHull W r=fillH (η '' Icc 0 r) := by
    rcases lt_or_eq_of_le hr.1 with hp|hp
    · have hrT : (r.toNNReal:ℝ≥0∞)≤a.life :=
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hTl
      have h := closed_generating_hull (Real.toNNReal_pos.2 hp) hW hW0 (ha.1.mono_horizon hrT)
      rw [Real.coe_toNNReal _ hr.1,← hI r hr.1] at h
      exact h
    · rw [← hp,RS.fwdHull_zero_eq_empty hWc,YuanCharacterisation.fillH_image_Icc_zero hη0]
  have hηLT : IsLoewnerTraceLT W T η := by
    exact ⟨hη0,hηc.continuousOn,fun r hr hrT => hfill r ⟨hr,hrT.le⟩⟩
  refine ⟨hηc.continuousOn,hη0,finite_closed_simple_approx (NNReal.coe_pos.2 hT) hηLT hWc h0 hηc.continuousOn,?_⟩
  intro u hu v hv huv
  change fillH (η '' Icc 0 u) ⊂ fillH (η '' Icc 0 v)
  rw [← hfill u hu,← hfill v hv]
  exact RS.fwdHull_ssubset hWc h0 hu.1 huv

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_closed_trace

/-! The full directed image trace is obtained by the same strictly
increasing capacity change as the image hulls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

variable {T S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}

def clockInverse (s : ℝ≥0 → ℝ≥0) (T : ℝ≥0) : ℝ≥0 → ℝ≥0 := Function.invFunOn s (Icc 0 T)

theorem clock_bij (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) : BijOn s (Icc 0 T) (Icc 0 S) := by
  have him : s '' Icc (0:ℝ≥0) T = Icc (s 0) (s T) := hs.image_Icc_of_monotoneOn bot_le hm.monotoneOn
  rw [h0,hT] at him
  exact him ▸ hm.injOn.bijOn_image

theorem clockInverse_cont (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) : ContinuousOn (clockInverse s T) (Icc 0 S) := by
  have hc : ContinuousOn (clockInverse s T) (s '' Icc 0 T) := by
    refine continuousOn_iff_isClosed.2 fun U hU => ⟨s '' (Icc 0 T ∩ U),
      ((isCompact_Icc.inter_right hU).image_of_continuousOn (hs.mono inter_subset_left)).isClosed,?_⟩
    ext y
    simp only [mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨hyU,x,hx,rfl⟩
      have e : clockInverse s T (s x)=x := hm.injOn.leftInvOn_invFunOn hx
      rw [e] at hyU
      exact ⟨⟨x,⟨hx,hyU⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,⟨hx,hxU⟩,rfl⟩,-⟩
      exact ⟨by rw [show clockInverse s T (s x)=x from hm.injOn.leftInvOn_invFunOn hx]; exact hxU,x,hx,rfl⟩
  rwa [(clock_bij hs hm h0 hT).image_eq] at hc

theorem clockInverse_mem (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T u∈Icc 0 T ∧ s (clockInverse s T u)=u := by
  obtain ⟨t,ht,rfl⟩ := (clock_bij hs hm h0 hT).surjOn ⟨bot_le,hu⟩
  rw [show clockInverse s T (s t)=t from hm.injOn.leftInvOn_invFunOn ht]
  exact ⟨ht,rfl⟩

theorem clockInverse_image (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T '' Icc 0 u = Icc 0 (clockInverse s T u) := by
  have hu' := clockInverse_mem hs hm h0 hT hu
  ext t
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv' := clockInverse_mem hs hm h0 hT (hv.2.trans hu)
    refine ⟨bot_le,?_⟩
    apply (hm.le_iff_le hv'.1 hu'.1).1
    rw [hv'.2,hu'.2]
    exact hv.2
  · intro ht
    have htT : t∈Icc 0 T := ⟨bot_le,ht.2.trans hu'.1.2⟩
    refine ⟨s t,⟨bot_le,?_⟩,hm.injOn.leftInvOn_invFunOn htT⟩
    rw [← hu'.2]
    exact hm.monotoneOn htT hu'.1 ht.2

theorem mapped_generating_trace {w W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {g : ℂ → ℂ}
    (hη : IsGeneratingTrace w T η) (hg : ContinuousOn g (η '' Icc 0 T)) (hseed : g (η 0)=0)
    (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T)) (h0 : s 0=0) (hT : s T=S)
    (hfill : ∀ t : ℝ≥0, t<T → fwdHull (fun r : ℝ => W r.toNNReal) (s t)=fillH (g '' (η '' Icc 0 t))) :
    IsGeneratingTrace W S (g ∘ η ∘ clockInverse s T) := by
  let r := clockInverse s T
  have hc : ContinuousOn η (Icc 0 T) := hη.2.1.mono fun t ht => ENNReal.coe_le_coe.2 ht.2
  have hr : MapsTo r (Icc 0 S) (Icc 0 T) := fun u hu => (clockInverse_mem hs hm h0 hT hu.2).1
  have hrc := clockInverse_cont hs hm h0 hT
  have hr0 : r 0=0 := by
    calc
      r 0 = r (s 0) := congrArg r h0.symm
      _ = 0 := hm.injOn.leftInvOn_invFunOn (show (0:ℝ≥0) ∈ Icc 0 T from ⟨bot_le,bot_le⟩)
  refine ⟨by simp only [Function.comp_apply,hr0,r]; exact hseed,?_,?_⟩
  · have h : {u : ℝ≥0 | (u : ℝ≥0∞)≤S} = Icc 0 S := by ext u; simp
    rw [h]
    exact hg.comp (hc.comp hrc hr) (fun u hu => ⟨r u,hr hu,rfl⟩)
  · intro u hu
    have hu' : u<S := ENNReal.coe_lt_coe.1 hu
    have hr' := clockInverse_mem hs hm h0 hT hu'.le
    have hrt : r u<T := (hm.lt_iff_lt hr'.1 ⟨bot_le,le_rfl⟩).1 (by rw [hr'.2,hT]; exact hu')
    have he : (g ∘ η ∘ r) '' Icc 0 u = g '' (η '' Icc 0 (r u)) := by
      rw [← clockInverse_image hs hm h0 hT hu'.le,image_image,image_image]
      rfl
    change IsFilling (fwdHull (fun x : ℝ => W x.toNNReal) u) ((g ∘ η ∘ r) '' Icc 0 u)
    have hf := hfill (r u) hrt
    have hru : s (r u) = u := hr'.2
    rw [hru] at hf
    rw [he,hf]
    exact isFilling_fillH ((isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right hrt.le))).image_of_continuousOn
      (hg.mono (image_mono (Icc_subset_Icc_right hrt.le))))

end IGBlueprint.Lib.N4_1

/-! A continuous strictly increasing real capacity clock and its
actual filled-prefix identities give a finite frozen generated stage. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper IGBlueprint
namespace IGBlueprint.Lib.N4_1

theorem stage_of_real_clock {T : ℝ≥0} (hT : 0<T) {ζ : ℝ → ℂ}
    (hζc : ContinuousOn ζ (Icc 0 (T:ℝ))) (hζ0 : ζ 0=0)
    (hζH : MapsTo ζ (Icc 0 (T:ℝ)) Hbar)
    {W s : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    (hs0 : s 0=0) (hsm : StrictMonoOn s (Icc 0 (T:ℝ)))
    (hsc : ContinuousOn s (Icc 0 (T:ℝ)))
    (hfill : ∀ t∈Icc 0 (T:ℝ), fwdHull W (s t)=fillH (ζ '' Icc 0 t)) :
    ∃ a : Stage, a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧
      0<a.life ∧ a.life=(s T).toNNReal ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      (∀ t∈Icc (0:ℝ≥0) T, a.η (s t).toNNReal=ζ t) ∧
      (∀ u≤a.life.toNNReal, a.W u=W u) := by
  let S := (s T).toNNReal
  let κ := fun t : ℝ≥0 => (s t).toNNReal
  have hnn (t : ℝ≥0) (ht : t∈Icc (0:ℝ≥0) T) : 0 ≤ s t := by
    rw [← hs0]
    exact hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩ t.coe_nonneg
  have hS : 0<S := Real.toNNReal_pos.2 (by
    rw [←hs0]
    exact hsm ⟨le_rfl,T.coe_nonneg⟩ ⟨T.coe_nonneg,le_rfl⟩ (NNReal.coe_pos.2 hT))
  have hκc : ContinuousOn κ (Icc (0:ℝ≥0) T) := continuous_real_toNNReal.comp_continuousOn
    (hsc.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩)
  have hκm : StrictMonoOn κ (Icc (0:ℝ≥0) T) := by
    intro u hu v hv huv
    rw [←NNReal.coe_lt_coe,show (κ u:ℝ)=s u from Real.coe_toNNReal _ (hnn u hu),
      show (κ v:ℝ)=s v from Real.coe_toNNReal _ (hnn v hv)]
    exact hsm ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩ ⟨v.coe_nonneg,NNReal.coe_le_coe.2 hv.2⟩
      (NNReal.coe_lt_coe.2 huv)
  have hκ0 : κ 0=0 := by simp [κ,hs0]
  have hκT : κ T=S := rfl
  let r := clockInverse κ T
  have hrc := clockInverse_cont hκc hκm hκ0 hκT
  have hr : MapsTo r (Icc (0:ℝ≥0) S) (Icc (0:ℝ≥0) T) := fun u hu =>
    (clockInverse_mem hκc hκm hκ0 hκT hu.2).1
  have hcl : MapsTo (fun u : ℝ≥0 => min u S) univ (Icc (0:ℝ≥0) S) :=
    fun _ _ => ⟨bot_le,min_le_right _ _⟩
  let η := fun u : ℝ≥0 => ζ (r (min u S))
  let V := fun u : ℝ≥0 => W ((min u S : ℝ≥0):ℝ)
  have hηc : Continuous η := by
    apply continuousOn_univ.1
    exact hζc.comp (NNReal.continuous_coe.continuousOn.comp
      (hrc.comp (continuous_id.min continuous_const).continuousOn hcl) (hr.comp hcl))
      (fun u hu => ⟨(r (min u S)).coe_nonneg,NNReal.coe_le_coe.2 (hr (hcl hu)).2⟩)
  have hVc : Continuous V := hW.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hr0 : r 0=0 := (congrArg r hκ0).symm.trans
    (hκm.injOn.leftInvOn_invFunOn (show (0:ℝ≥0)∈Icc (0:ℝ≥0) T from ⟨bot_le,bot_le⟩))
  have hη0 : η 0=0 := by simpa [η,hr0] using hζ0
  have hηH (u : ℝ≥0) : η u∈Hbar :=
    hζH ⟨(r (min u S)).coe_nonneg,NNReal.coe_le_coe.2 (hr (hcl (mem_univ u))).2⟩
  have hηeq (t : ℝ≥0) (ht : t∈Icc (0:ℝ≥0) T) : η (κ t)=ζ t := by
    have hle : κ t≤S := (clock_bij hκc hκm hκ0 hκT).mapsTo ht |>.2
    change ζ (r (min (κ t) S))=ζ t
    rw [min_eq_left hle,show r (κ t)=t from hκm.injOn.leftInvOn_invFunOn ht]
  have hVhull {u : ℝ≥0} (hu : u≤S) :
      fwdHull (fun t : ℝ => V t.toNNReal) u=fillH (η '' Icc (0:ℝ≥0) u) := by
    have hru := clockInverse_mem hκc hκm hκ0 hκT hu
    have hWu : fwdHull (fun t : ℝ => V t.toNNReal) u=fwdHull W u := by
      apply QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (hVc.comp continuous_real_toNNReal) hW u.coe_nonneg
      intro t ht
      have htS : t.toNNReal≤S := (Real.toNNReal_le_iff_le_coe.2 ht.2).trans hu
      change W ((min t.toNNReal S : ℝ≥0):ℝ)=W t
      rw [min_eq_left htS,Real.coe_toNNReal _ ht.1]
    have hI : η '' Icc (0:ℝ≥0) u=ζ '' Icc 0 (r u:ℝ) := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        have hv' := clockInverse_mem hκc hκm hκ0 hκT (hv.2.trans hu)
        have hvr : r v≤r u := (hκm.le_iff_le hv'.1 hru.1).1 (by rw [hv'.2,hru.2]; exact hv.2)
        exact ⟨(r v:ℝ),⟨(r v).coe_nonneg,NNReal.coe_le_coe.2 hvr⟩,by simp [η,min_eq_left (hv.2.trans hu)]⟩
      · rintro ⟨v,hv,rfl⟩
        let t := v.toNNReal
        have ht : t∈Icc (0:ℝ≥0) T := ⟨bot_le,(Real.toNNReal_le_iff_le_coe.2 hv.2).trans hru.1.2⟩
        have htr : t≤r u := Real.toNNReal_le_iff_le_coe.2 hv.2
        have htu : κ t≤u := by rw [← hru.2]; exact hκm.monotoneOn ht hru.1 htr
        exact ⟨κ t,⟨bot_le,htu⟩,by rw [hηeq t ht,Real.coe_toNNReal _ hv.1]⟩
    rw [hWu,hI]
    have hh := hfill (r u) ⟨(r u).coe_nonneg,NNReal.coe_le_coe.2 hru.1.2⟩
    have he : s (r u)=u := by
      rw [← Real.coe_toNNReal _ (hnn _ hru.1)]
      exact congrArg (fun x : ℝ≥0 => (x:ℝ)) hru.2
    rwa [he] at hh
  let a : Stage := ⟨⟨V,fun _ _ _ => 0,(S:ℝ≥0∞)⟩,η⟩
  have ha : a.generated := by
    refine ⟨⟨hη0,hηc.continuousOn,?_⟩,fun t _ => hηH t,?_,fun h => (ENNReal.coe_ne_top h).elim⟩
    · intro u hu
      have hu' := (ENNReal.coe_lt_coe.1 hu).le
      change IsFilling (fwdHull (fun t : ℝ => V t.toNNReal) u) (η '' Icc (0:ℝ≥0) u)
      rw [hVhull hu']
      exact isFilling_fillH (isCompact_Icc.image_of_continuousOn hηc.continuousOn)
    · intro u hu
      have hu' : S≤u := ENNReal.coe_le_coe.1 hu
      change η u=η (S:ℝ≥0∞).toNNReal
      simp [η,min_eq_right hu']
  refine ⟨a,ha,hVc,by simp [a,V,hW0],ENNReal.coe_pos.2 hS,rfl,?_,hηeq,?_⟩
  · intro u hu
    have hu' : S≤u := ENNReal.coe_le_coe.1 hu
    change V u=V (S:ℝ≥0∞).toNNReal
    change W ((min u S : ℝ≥0):ℝ)=W ((min S S : ℝ≥0):ℝ)
    rw [min_eq_right hu',min_self]
  · intro u hu
    change V u=W u
    have hu' : u≤S := hu
    change W ((min u S : ℝ≥0):ℝ)=W u
    rw [min_eq_left hu']

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stage_of_real_clock

/-! The complete finite directed curve is independent of the choice of
continuous increasing capacity parameter, even with repeated points. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint PathMeasurable

def finiteStageRaw (a : Stage) (ha : a.generated) (T : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((T:ℝ)*u).toNNReal),
    OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous ha).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

theorem finite_stage_path_raw {a : Stage} (ha : a.generated) {T : ℝ≥0}
    (hT : 0<T) (hl : a.life=T) : a.path=Curve.ofRaw (finiteStageRaw a ha T) := by
  let α := (T:ℝ)/(1+T)
  have hα0 : 0<α := div_pos (NNReal.coe_pos.2 hT) (by positivity)
  have hα1 : α<1 := (div_lt_one (by positivity)).2 (by linarith [T.coe_nonneg])
  have hαT : α/((T:ℝ)*(1-α))=1 := by
    dsimp [α]
    field_simp
    ring
  let v := fun u : unitInterval => min (u:ℝ) α
  have hv0 (u : unitInterval) : 0≤v u := le_min u.2.1 hα0.le
  have hv1 (u : unitInterval) : v u<1 := (min_le_right _ _).trans_lt hα1
  have hd (u : unitInterval) : 0<(T:ℝ)*(1-v u) := mul_pos (NNReal.coe_pos.2 hT) (sub_pos.2 (hv1 u))
  let ψ : unitInterval → unitInterval := fun u =>
    ⟨v u / ((T:ℝ)*(1-v u)),div_nonneg (hv0 u) (hd u).le,
      (div_le_one (hd u)).2 (by
        have hv := min_le_right (u:ℝ) α
        have h := (le_div_iff₀ (by positivity : 0<1+(T:ℝ))).1 hv
        nlinarith)⟩
  have hψc : Continuous ψ := Continuous.subtype_mk
    ((continuous_subtype_val.min continuous_const).div
      (continuous_const.mul (continuous_const.sub (continuous_subtype_val.min continuous_const)))
      (fun u => (hd u).ne')) _
  have hψm : Monotone ψ := by
    intro u w huw
    change v u/((T:ℝ)*(1-v u))≤v w/((T:ℝ)*(1-v w))
    rw [div_le_div_iff₀ (hd u) (hd w)]
    have hle : v u≤v w := min_le_min_right _ (show (u:ℝ)≤w from huw)
    nlinarith [mul_le_mul_of_nonneg_left hle T.coe_nonneg]
  have hψ0 : ψ 0=0 := Subtype.ext (by simp [ψ,v,min_eq_left hα0.le])
  have hψ1 : ψ 1=1 := Subtype.ext (by
    change min 1 α/((T:ℝ)*(1-min 1 α))=1
    rw [min_eq_right hα1.le,hαT])
  rw [path_eq_raw (good_of_generated ha)]
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 ?_
  intro u
  rw [raw_apply,if_pos (good_of_generated ha)]
  change a.fromTime u=pt (a.η ((T:ℝ)*(ψ u:ℝ)).toNNReal)
  by_cases hu : (u:ℝ)≤α
  · have hu1 := hu.trans_lt hα1
    rw [N6_1.fromTime_lt a hu1]
    have he : (T:ℝ)*(ψ u:ℝ)=(u:ℝ)/(1-u) := by
      change (T:ℝ)*(min (u:ℝ) α/((T:ℝ)*(1-min (u:ℝ) α)))=_
      rw [min_eq_left hu]
      field_simp
    rw [he]
  · have he : ψ u=1 := Subtype.ext (by
      change min (u:ℝ) α/((T:ℝ)*(1-min (u:ℝ) α))=1
      rw [min_eq_right (le_of_not_ge hu),hαT])
    rw [he]
    change a.fromTime u=pt (a.η ((T:ℝ)*1).toNNReal)
    rw [mul_one,Real.toNNReal_coe]
    unfold Stage.fromTime
    by_cases hu1 : (u:ℝ)<1
    · rw [if_pos hu1]
      have hTu : T≤((u:ℝ)/(1-u)).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le (div_nonneg u.2.1 (sub_nonneg.2 hu1.le)),le_div_iff₀ (sub_pos.2 hu1)]
        have h := (div_le_iff₀ (by positivity : 0<1+(T:ℝ))).1 (le_of_not_ge hu)
        nlinarith
      congr 1
      have h := ha.2.2.1 ((u:ℝ)/(1-u)).toNNReal (by rw [hl]; exact ENNReal.coe_le_coe.2 hTu)
      rwa [hl,ENNReal.toNNReal_coe] at h
    · rw [if_neg hu1,Stage.endPoint,hl,if_neg ENNReal.coe_ne_top,ENNReal.toNNReal_coe]

theorem finite_stage_path_of_clock {a : Stage} (ha : a.generated) {S T : ℝ≥0}
    (hS : 0<S) (hl : a.life=S) (hT : 0<T)
    {s : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 T)) (hsm : MonotoneOn s (Icc 0 T))
    (hs0 : s 0=0) (hsT : s T=S) {ζ : ℝ≥0 → ℂ} (hζ : ContinuousOn ζ (Icc 0 T))
    (he : ∀ t∈Icc 0 T, a.η (s t)=ζ t) :
    a.path=Curve.ofFun (fun u => pt (ζ ((T:ℝ)*u).toNNReal)) := by
  let τ : unitInterval → ℝ≥0 := fun u => T*(u:ℝ).toNNReal
  have hτc : Continuous τ := continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)
  have hτm : Monotone τ := fun u v huv => mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal huv) bot_le
  have hτ0 : τ 0=0 := by simp [τ]
  have hτ1 : τ 1=T := by simp [τ]
  have hτT : MapsTo τ univ (Icc 0 T) := fun u _ =>
    ⟨bot_le,mul_le_of_le_one_right bot_le (Real.toNNReal_le_iff_le_coe.2 (by simpa using u.2.2))⟩
  let q : RawCurve := ⟨fun u => pt (ζ (τ u)),OnePoint.continuous_coe.comp (hζ.comp_continuous hτc (fun u => hτT (mem_univ u)))⟩
  let ψ : unitInterval → unitInterval := fun u =>
    ⟨(s (τ u):ℝ)/S,div_nonneg (s (τ u)).coe_nonneg (NNReal.coe_nonneg S),
      (div_le_one (NNReal.coe_pos.2 hS)).2 (NNReal.coe_le_coe.2 (hsT ▸ hsm (hτT (mem_univ u)) ⟨bot_le,le_rfl⟩ (hτT (mem_univ u)).2))⟩
  have hψc : Continuous ψ := Continuous.subtype_mk
    ((NNReal.continuous_coe.comp (hs.comp_continuous hτc (fun u => hτT (mem_univ u)))).div_const _) _
  have hψm : Monotone ψ := fun u v huv =>
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (hsm (hτT (mem_univ u)) (hτT (mem_univ v)) (hτm huv))) S.coe_nonneg
  have hψ0 : ψ 0=0 := Subtype.ext (by simp [ψ,hτ0,hs0])
  have hψ1 : ψ 1=1 := Subtype.ext (by simp [ψ,hτ1,hsT,hS.ne'])
  rw [finite_stage_path_raw ha hS hl, N1_2.ofFun_eq_ofRaw (q := q) (fun u => by
    change pt (ζ (τ u))=pt (ζ ((T:ℝ)*u).toNNReal)
    simp [τ,Real.toNNReal_mul T.coe_nonneg])]
  symm
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 ?_
  intro u
  change pt (ζ (τ u))=pt (a.η ((S:ℝ)*(ψ u:ℝ)).toNNReal)
  have h : (S:ℝ)*(ψ u:ℝ)=s (τ u) := by
    change (S:ℝ)*((s (τ u):ℝ)/S)=_
    field_simp
  rw [h,Real.toNNReal_coe,he _ (hτT (mem_univ u))]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_raw
#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_of_clock

/-! The inverse of the actual closed reference record is a finite
generated original-coordinate stage, with the identical directed
record under the original capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem reference_inverse_stage {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hW : Continuous b.W) (hW0 : b.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤b.life)
    (hηC : b.η '' Icc 0 T⊆targetInitialChart (A.wall x) φ ''
      (localCoord A.embed '' closure (points N.inner.inside))) :
    let C := localCoord A.embed '' closure (points N.inner.inside)
    let f := targetInitialChart (A.wall x) φ
    ∃ (g : ℂ → ℂ) (a : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0),
      a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧ 0<S ∧ a.life=S ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      s 0=0 ∧ s T=S ∧ ContinuousOn s (Icc 0 T) ∧ StrictMonoOn s (Icc 0 T) ∧
      (∀ t∈Icc 0 T, a.η (s t)=g (b.η t) ∧ g (b.η t)∈C ∧ f (g (b.η t))=b.η t) ∧
      a.path=Curve.ofFun (fun u => pt (g (b.η ((T:ℝ)*u).toNNReal))) := by
  intro C f
  obtain ⟨ha,hlr,hra,hC,hCH,hfillC,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hηc,hη0,hη,hmono⟩ := reference_closed_trace hb hW hW0 hT hTl
  let η := fun r : ℝ => b.η r.toNNReal
  have hηC' : MapsTo η (Icc 0 (T:ℝ)) (f '' C) := fun r hr =>
    hηC ⟨r.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hr.2⟩,rfl⟩
  obtain ⟨g,W,s,hWc,hWzero,hζc,hζ0,hζC,hback,hs0,hsm,hsc,hshull⟩ :=
    inverse_trace_driver hC hCH hfillC hzero ha hlr hra hE hφ hclear hCU
      (NNReal.coe_pos.2 hT) hη hηc hη0 hηC' hmono
  have hζH : MapsTo (g ∘ η) (Icc 0 (T:ℝ)) Hbar := fun t ht => hCH (hζC ht)
  obtain ⟨a,hgen,hAc,hA0,hpos,hl,hfr,hηeq,hWeq⟩ :=
    stage_of_real_clock hT hζc hζ0 hζH hWc hWzero hs0 hsm hsc hshull
  let S := (s T).toNNReal
  let σ := fun t : ℝ≥0 => (s t).toNNReal
  have hσc : ContinuousOn σ (Icc 0 T) := continuous_real_toNNReal.comp_continuousOn
    (hsc.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩))
  have hσ0 : σ 0=0 := by simp [σ,hs0]
  have hσT : σ T=S := rfl
  have hσm : StrictMonoOn σ (Icc 0 T) := by
    intro u hu v hv huv
    have hU : (u:ℝ)∈Icc 0 (T:ℝ) := ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩
    have hV : (v:ℝ)∈Icc 0 (T:ℝ) := ⟨v.coe_nonneg,NNReal.coe_le_coe.2 hv.2⟩
    have hnon : ∀ t∈Icc 0 (T:ℝ), 0 ≤ s t := fun t ht =>
      hs0 ▸ hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ht ht.1
    change (s u).toNNReal < (s v).toNNReal
    rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ (hnon u hU),Real.coe_toNNReal _ (hnon v hV)]
    exact hsm hU hV (NNReal.coe_lt_coe.2 huv)
  have hζ' : ContinuousOn (fun t : ℝ≥0 => g (b.η t)) (Icc 0 T) := by
    have hm : MapsTo (fun t : ℝ≥0 => (t:ℝ)) (Icc 0 T) (Icc 0 (T:ℝ)) :=
      fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩
    have h := hζc.comp NNReal.continuous_coe.continuousOn hm
    simpa [η,Function.comp_def] using h
  have hηeq' (t : ℝ≥0) (ht : t∈Icc 0 T) : a.η (σ t)=g (b.η t) := by
    simpa [η,σ,Function.comp_def] using hηeq t ht
  have hS : 0<S := ENNReal.coe_pos.1 (hl ▸ hpos)
  refine ⟨g,a,S,σ,hgen,hAc,hA0,hS,hl,hfr,hσ0,hσT,hσc,hσm,?_,?_⟩
  · intro t ht
    have ht' : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩
    exact ⟨hηeq' t ht,by simpa only [η,Function.comp_apply,Real.toNNReal_coe] using hζC ht',
      by simpa [η] using hback t ht'⟩
  · exact finite_stage_path_of_clock hgen hS hl hT hσc hσm.monotoneOn hσ0 hσT hζ' hηeq'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_inverse_stage
