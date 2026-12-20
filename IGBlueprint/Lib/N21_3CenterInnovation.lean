import IGBlueprint.Lib.N21_3CircleInnovation
import IGBlueprint.Lib.N21_3ProtectedReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2 QuantumZipper.CA.Koebe

theorem center_fourier_condExp {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) (n : ℤ) :
    letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
    J[fun x=>fourier n (circleDelta p s t x)|visibleFilt p J s]=ᵐ[J]
      fun _=>((Real.exp (-((2*π*n/p.r)^2*(t-s))/2):ℝ):ℂ) := by
  letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
  haveI := hJ.1
  let F := circleDelta p s t
  have hFm : Measurable F := measurable_circleDelta p s t
  have h := condExp_indep_eq hFm.comap_le ((visibleFilt p J).le s)
    ((fourier n).continuous.measurable.comp (Measurable.of_comap_le (f:=F) le_rfl)).stronglyMeasurable
    (circleDelta_indep hp hJ hst)
  let B (x : PlanePair p) := actualNoise p t x-actualNoise p s x
  have hB : HasLaw B (gaussianReal 0 (t-s).toNNReal) J := by
    have hh := (actualNoise_cut hp hJ s).1.toIsPreBrownianReal.hasLaw_eval (t-s).toNNReal
    simpa only [B,Real.coe_toNNReal _ (sub_nonneg.2 hst),add_sub_cancel] using hh
  have hBm : Measurable B := (measurable_actualNoise p t).sub (measurable_actualNoise p s)
  have hmap : J.map F=wrapped p.r (t-s).toNNReal := by
    change J.map ((fun y : ℝ=>(y:AddCircle p.r)) ∘ B)=_
    rw [← Measure.map_map AddCircle.measurable_mk' hBm,hB.map_eq]
    rfl
  have hInt : (∫ x,fourier n (F x) ∂J)=((Real.exp (-((2*π*n/p.r)^2*(t-s))/2):ℝ):ℂ) := by
    rw [← integral_map hFm.aemeasurable (fourier n).continuous.aestronglyMeasurable,hmap,integral_fourier_wrapped,
      Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  filter_upwards [h] with x hx
  exact hx.trans hInt

theorem protected_char_increment {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (ψ : LQGMetric.TestOn puncPlane)
    (hψ0 : ∀ x,0≤ψ x) (hψ1 : ∫ z,ψ z=1) {δ T : ℝ}
    (hδ0 : 0≤δ) (hδ : δ<koebeCovConst*Real.exp (-T))
    (hsupp : ∀ x,δ<‖x‖→ψ x=0) (hrad : ∀ (c : Circle) y,ψ (c*y)=ψ y)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) (n : ℤ)
    {zS zT : CenterRec→ℂ}
    (hzS : (fun x=>zS (VisibleRecord p s x))=ᵐ[J] J[fun x=>x.2.character ((2*π*n/p.r) • planeTest ψ)|recFilt J p.ρ s])
    (hzT : (fun x=>zT (VisibleRecord p t x))=ᵐ[J] J[fun x=>x.2.character ((2*π*n/p.r) • planeTest ψ)|recFilt J p.ρ t]) :
    letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
    ∀ᵐ x∂J,zT (VisibleRecord p t x)=zS (VisibleRecord p s x)*
      (Real.exp ((2*π*n/p.r)^2*(t-s)/2):ℂ)*fourier n (circleDelta p s t x) := by
  letI : Fact (0<p.r) := ⟨seed_r_pos hp⟩
  let ξ := 2*π*n/p.r
  have hξ : ∃ k : ℤ,p.r*ξ=2*π*k := ⟨n,by unfold ξ;field_simp [(seed_r_pos hp).ne']⟩
  have hS := condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ (hst.trans ht)
  have hT := condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ ht
  filter_upwards [hzS,hzT,hS,hT,hJ.2.2.1] with x hx hy hs hz ha
  have hV := greenCov_fixed_sub (reciprocalDisk_inv ha s) (reciprocalDisk_inv ha t) hst
    (isClosed_trace_of_admissible ha s) (isClosed_trace_of_admissible ha t)
    ψ hψ0 hδ0 (closedBall_subset_of_le ha hδ ht) hsupp hrad
  rw [hψ1] at hV
  have hV' : greenCov (x.1.outside t) (planeTest ψ) (planeTest ψ)=
      greenCov (x.1.outside s) (planeTest ψ) (planeTest ψ)-(t-s) := by linarith
  have hF : fourier n (circleDelta p s t x)=
      Complex.exp (I*((ξ*(centerValue x.1 p t-centerValue x.1 p s):ℝ):ℂ)) := by
    rw [circleDelta,fourier_coe_apply]
    simp only [actualNoise,planeContinuous_eq_of_admissible ha]
    congr 1
    unfold ξ
    push_cast
    ring
  have hA := hx.trans hs
  have hB := hy.trans hz
  change zT (VisibleRecord p t x)=zS (VisibleRecord p s x)*(Real.exp (ξ^2*(t-s)/2):ℂ)*fourier n (circleDelta p s t x)
  rw [hA,hB,hV',hF]
  rw [Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_exp]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem protected_char_nonzero_bounded {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (ψ : LQGMetric.TestOn puncPlane) (hψ1 : ∫ z,ψ z=1)
    {δ T : ℝ} (hδ : δ<koebeCovConst*Real.exp (-T))
    (hsupp : ∀ x,δ<‖x‖→ψ x=0) (hrad : ∀ (c : Circle) y,ψ (c*y)=ψ y)
    {s : ℝ} (hs : s ≤ T) (n : ℤ) {zS : CenterRec→ℂ}
    (hzS : (fun x=>zS (VisibleRecord p s x))=ᵐ[J] J[fun x=>x.2.character ((2*π*n/p.r) • planeTest ψ)|recFilt J p.ρ s]) :
    ∀ᵐ x∂J,zS (VisibleRecord p s x)≠0 ∧ ‖zS (VisibleRecord p s x)‖≤1 := by
  let ξ := 2*π*n/p.r
  have hξ : ∃ k : ℤ,p.r*ξ=2*π*k := ⟨n,by unfold ξ;field_simp [(seed_r_pos hp).ne']⟩
  filter_upwards [hzS,condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ hs,hJ.2.2.1] with x hx hy ha
  rw [hx.trans hy]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'),?_⟩
  rw [norm_mul,norm_exp_I_mul,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_one_iff.2
  have hV : 0≤greenCov (x.1.outside s) (planeTest ψ) (planeTest ψ) := by
    rw [plane_greenCov_inner (fun T=>(ha.2 T).1)]
    exact real_inner_self_nonneg
  nlinarith [mul_nonneg (sq_nonneg ξ) hV]

end IGBlueprint.Lib.N21_3
