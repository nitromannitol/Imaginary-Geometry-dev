import IGBlueprint.Lib.N22_1PlaneSplit
import SupercriticalConformalCovariance.Markov.GeneralMarkov
import IGBlueprint.Lib.N25_2TestIntegrable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real Classical ENNReal
open LQGMetric LQGMetric.MarkovGerm
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2

/-- A test with its mass removed against the fixed pin. -/
def pinZeroTest (α : PlaneTest) (hα : mass α=1) (φ : PlaneTest) : TestC0 :=
  ⟨φ-mass φ • α,by
    change ∫ z,φ z-mass φ*α z=0
    rw [integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      ((α.continuous.integrable_of_hasCompactSupport α.hasCompactSupport).const_mul _),integral_const_mul]
    change mass φ-mass φ*mass α=0
    rw [hα,mul_one,sub_self]⟩

/-- Pinning the plane field by a unit-mass test disjoint from an
arbitrary admissible domain makes its actual zero-boundary extension
independent of the entire pinned harmonic remainder. This includes
unbounded exterior domains. -/
theorem exists_pinned_plane_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {V : Window} (hV : ZBAdmissible V) (α : PlaneTest) (hα : mass α=1)
    (hαV : tsupport α⊆(closure (points V))ᶜ) :
    ∃ (Z R : Ω→PlaneField),
      Measurable Z ∧ Measurable R ∧
      IsWholePlaneGFF (fun ω=>shift (h ω) (-h ω α)) P ∧
      IsZeroBoundaryGFF V (fun ω=>restrictTo V (Z ω)) P ∧
      (∀ ω,restrictTo ⟨(closure (points V))ᶜ,isClosed_closure.isOpen_compl⟩ (Z ω)=0) ∧
      IndepFun Z R P ∧ (∀ᵐ ω∂P,HarmonicDist (R ω) (points V)) ∧
      ∀ ω,shift (h ω) (-h ω α)=Z ω+R ω := by
  obtain ⟨Z,M,hZm,hZae,hZsupp,hZg,hMm,hMh,hInd⟩ :=
    SupercriticalConformalCovariance.Markov.exists_joint_markov_general hh hV
  let V' : Opens ℂ := ⟨(closure (points V))ᶜ,isClosed_closure.isOpen_compl⟩
  let α' : Test V' := ⟨α,α.contDiff,α.hasCompactSupport,hαV⟩
  have hZ0 (ω : Ω) : Z ω α=0 := by
    have h := congrArg (fun T : Fld V'=>T α') (hZsupp ω)
    change Z ω (extC V' α')=0 at h
    have he : extC V' α'=α := by
      ext z
      rw [coe_extC]
      rfl
    rwa [he] at h
  let g (ω : Ω) := shift (h ω) (-h ω α)
  let R (ω : Ω) := g ω-Z ω
  have hg : Measurable g := by
    apply measurable_distOn_iff.2
    intro φ
    simp only [g,shift_apply_window]
    exact ((measurable_distOn_apply φ).comp hh.measurable).add
      (((measurable_distOn_apply α).comp hh.measurable).neg.mul_const _)
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ=>
    ((measurable_distOn_apply φ).comp hg).sub ((measurable_distOn_apply φ).comp hZm)
  have hg0 (φ : TestC0) (ω : Ω) : g ω φ.1=h ω φ.1 := by
    simp only [g,shift_apply_window]
    change h ω φ.1+(-h ω α)*mass φ.1=_
    rw [show mass φ.1=0 from φ.2,mul_zero,add_zero]
  have hgG : IsWholePlaneGFF g P := by
    refine ⟨hg,?_,?_,?_⟩
    · rw [show (fun (φ : TestC0) ω=>g ω φ.1)=(fun φ ω=>h ω φ.1) from funext fun φ=>funext fun ω=>hg0 φ ω]
      exact hh.gaussian
    · intro φ
      simp_rw [hg0];exact hh.centered φ
    · intro φ ψ
      simp_rw [hg0];exact hh.covariance_eq φ ψ
  let L (f : TestC0→ℝ) (φ : PlaneTest) := f (pinZeroTest α hα φ)
  have hL : Measurable L := measurable_pi_iff.2 fun φ=>measurable_pi_apply _
  have he1 : L∘(fun ω (φ : TestC0)=>Z ω φ.1)=fun ω φ=>Z ω φ := by
    funext ω φ
    change Z ω (φ-mass φ • α)=Z ω φ
    rw [map_sub,map_smul,smul_eq_mul,hZ0,mul_zero,sub_zero]
  have he2 : L∘(fun ω (φ : TestC0)=>h ω φ.1-Z ω φ.1)=fun ω φ=>R ω φ := by
    funext ω φ
    change h ω (φ-mass φ • α)-Z ω (φ-mass φ • α)=g ω φ-Z ω φ
    rw [show g ω φ=h ω φ+(-h ω α)*mass φ from shift_apply_window _ _ _,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hZ0]
    ring
  have hZR' := hInd.comp hL hL
  rw [he1,he2] at hZR'
  have hZR : IndepFun Z R P := by
    rw [IndepFun_iff_Indep] at hZR' ⊢
    simp only [DistOn.measurableSpace,MeasurableSpace.comap_comp]
    exact hZR'
  have hRh : ∀ᵐ ω∂P,HarmonicDist (R ω) (points V) := by
    filter_upwards [hMh] with ω hω
    refine ⟨fun z=>M ω z-h ω α,fun z hz=>(hω.1 z hz).sub (InnerProductSpace.harmonicAt_const _),?_⟩
    intro φ hφ
    let φ' : Test V := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
    have hTest := hω.2 φ'
    change (h ω-Z ω) (extC V φ')=∫ x,M ω x*φ' x at hTest
    have he : extC V φ'=φ := by ext z;rw [coe_extC];rfl
    rw [he] at hTest
    change h ω φ-Z ω φ=∫ x,M ω x*φ x at hTest
    change g ω φ-Z ω φ=_
    simp only [g,shift_apply_window]
    have hi : Integrable (fun z=>M ω z*φ z) := integrable_mul_test (continuousOn_of_harmonic hω.1) φ'
    rw [show h ω φ+(-h ω α)*mass φ-Z ω φ=(h ω φ-Z ω φ)-(h ω α)*mass φ by ring,hTest]
    unfold mass
    rw [←integral_const_mul,←integral_sub hi ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  refine ⟨Z,R,hZm,hRm,hgG,hZg,hZsupp,hZR,hRh,?_⟩
  intro ω
  change g ω=Z ω+(g ω-Z ω)
  abel

end IGBlueprint.Lib.N22_1
