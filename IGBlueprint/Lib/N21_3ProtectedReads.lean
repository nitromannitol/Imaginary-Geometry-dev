import IGBlueprint.Lib.N21_3ReferenceRecord
import IGBlueprint.Lib.N21_3PlaneTwistedMean
import IGBlueprint.Lib.N21_3TwistedProjection
import IGBlueprint.Lib.N21_3Global

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2 QuantumZipper.CA.Koebe

abbrev CenterRec := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

theorem plane_greenCov_lin_tests {e : PlaneRay} (he : e.generated) (t : ℝ)
    (f g : PlaneTest) (a : ℝ) :
    greenCov (e.outside t) (a • f+g : PlaneTest) (a • f+g : PlaneTest)=
      a^2*greenCov (e.outside t) f f+2*a*greenCov (e.outside t) f g+greenCov (e.outside t) g g := by
  exact plane_greenCov_lin he t f g a

theorem reference_cross_read {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (t : ℝ) (f g : PlaneTest) (hf : mass f=0) (hg : resonant p.r g) :
    ∃ c : CenterRec→ℝ, Measurable c ∧
      (∀ᵐ x∂J,c (VisibleRecord p t x)=greenCov (x.1.outside t) f g) ∧
      (∀ᵐ x∂K,c (VisibleRecord p t x)=greenCov (x.1.outside t) f g) := by
  have hres (a : ℝ) : resonant p.r (a • f+g) := by
    rw [resonant,mass_lin_test,hf,mul_zero,zero_add]
    exact hg
  obtain ⟨a,ha,haJ,haK⟩ := reference_variance_read hp hJ hK hKray t _ (hres 1)
  obtain ⟨b,hb,hbJ,hbK⟩ := reference_variance_read hp hJ hK hKray t _ (hres (-1))
  refine ⟨fun z=>(a z-b z)/4,(ha.sub hb).div_const _,?_,?_⟩
  · filter_upwards [haJ,hbJ,hJ.2.2.1] with x hx hy he
    rw [hx,hy,plane_greenCov_lin_tests (fun T=>(he.2 T).1) t f g 1,plane_greenCov_lin_tests (fun T=>(he.2 T).1) t f g (-1)]
    ring
  · filter_upwards [haK,hbK,hK.2.2.1] with x hx hy he
    rw [hx,hy,plane_greenCov_lin_tests (fun T=>(he.2 T).1) t f g 1,plane_greenCov_lin_tests (fun T=>(he.2 T).1) t f g (-1)]
    ring

theorem reference_center_char {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) (hKray : K.map Prod.fst=p.rayLaw)
    (ψ : LQGMetric.TestOn puncPlane) (hψ1 : ∫ z,ψ z=1) {δ T : ℝ}
    (hδ : δ < koebeCovConst * Real.exp (-T)) (hsupp : ∀ z,δ < ‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (y : ℂ),ψ (c*y)=ψ y) {ξ : ℝ}
    (hξ : ∃ k : ℤ,p.r*ξ=2*π*k) {t : ℝ} (ht : t ≤ T) :
    ∃ z : CenterRec→ℂ,Measurable z ∧
      (∀ᵐ x∂J,z (VisibleRecord p t x)=J[fun x=>x.2.character (ξ • planeTest ψ)|recFilt J p.ρ t] x) ∧
      (∀ᵐ x∂K,z (VisibleRecord p t x)=K[fun x=>x.2.character (ξ • planeTest ψ)|recFilt K p.ρ t] x) := by
  haveI := hK.1
  let g := ξ • planeTest ψ
  have hg : resonant p.r g := resonant_smul_planeTest ψ hψ1 hξ
  have hgm : Measurable (fun x : PlanePair p=>x.2.character g) :=
    (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hgi : Integrable (fun x : PlanePair p=>x.2.character g) K :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun x=>by unfold ModField.character;rw [IGBlueprint.Lib.norm_cis])
  obtain ⟨c,hcm,hc⟩ := exists_record_condExp ((measurable_fixed_record p t).comp measurable_fst) hgi
  let z := c ∘ fullRecordRead p t
  have hzm : Measurable z := hcm.comp (measurable_fullRecordRead p t)
  have hKz : ∀ᵐ x∂K,z (VisibleRecord p t x)=K[fun x=>x.2.character g|recFilt K p.ρ t] x := by
    filter_upwards [hc,ae_fullRecordRead hp hKray t] with x hx hy
    change c (fullRecordRead p t (VisibleRecord p t x))=_
    rw [← show x.1.record p.ρ t=fullRecordRead p t (VisibleRecord p t x) from hy]
    exact hx.symm
  have hKform := condExp_char_center hK ψ hψ1 hδ hsupp hrad hξ ht
  have hKvis : ∀ᵐ x∂K,z ((visibleRay p x.1).record p.ρ t)=
      Complex.exp (I*((ξ*centerValue (visibleRay p x.1) p t:ℝ):ℂ))*
        (Real.exp (-(ξ^2*greenCov ((visibleRay p x.1).outside t) (planeTest ψ) (planeTest ψ))/2):ℂ) := by
    filter_upwards [hKz,hKform] with x hx hy
    rw [visible_centerValue,visible_outside]
    exact hx.trans hy
  have hJform := condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ ht
  refine ⟨z,hzm,?_,hKz⟩
  filter_upwards [ae_visible_transfer hp hJ hK (P:=fun e=>z (e.record p.ρ t)=
      Complex.exp (I*((ξ*centerValue e p t:ℝ):ℂ))*
        (Real.exp (-(ξ^2*greenCov (e.outside t) (planeTest ψ) (planeTest ψ))/2):ℂ)) hKvis,
    hJform] with x hx hy
  rw [visible_centerValue,visible_outside] at hx
  exact hx.trans hy.symm

end IGBlueprint.Lib.N21_3
