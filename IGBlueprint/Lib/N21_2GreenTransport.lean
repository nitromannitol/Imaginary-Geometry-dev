import IGBlueprint.Lib.N21_2ReadTransport
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.RadialFlow

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {T S : Ω→Ω}
  {m n : MeasurableSpace Ω} {U : Window}

/-- Adding a deterministic field height and transporting an observed
record carries the full conditional Gaussian law, including the mean. -/
theorem greenGiven_transport_shift [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hm : m ≤ mΩ) (hn : n ≤ mΩ)
    (hT : @MeasurePreserving Ω Ω mΩ mΩ T P Q) (hS : @MeasurePreserving Ω Ω mΩ mΩ S Q P)
    (hTm : Measurable[m,n] T) (hSn : Measurable[n,m] S) (he : ∀ᵐ x∂P,S (T x)=x)
    {h h' M : Ω→Fld U} {A : Ω→Set ℂ} (d : ℝ)
    (hMeas : @Measurable Ω (Fld U) mΩ _ h) (hField : ∀ y,h' y=shift (h (S y)) d)
    (hG : GreenGiven (mΩ:=mΩ) P m h M A) :
    GreenGiven (mΩ:=mΩ) Q n h' (fun y=>shift (M (S y)) d) (A ∘ S) := by
  letI : MeasurableSpace Ω := mΩ
  have hshift : Measurable (fun g : Fld U=>shift g d) := N25_2.measurable_add_fld _
  refine ⟨hshift.comp_aemeasurable (hG.1.comp_quasiMeasurePreserving hS.quasiMeasurePreserving),?_ ,?_⟩
  · intro B hB
    have hK := hG.2.1 ((fun g : Fld U=>shift g d) ⁻¹' B) (hshift hB)
    exact known_transport hS hSn hK
  · intro φ
    let f (x : Ω) := cis (h x φ)
    have hf : Integrable f P := Integrable.of_bound
      ((show Measurable cis from by unfold cis;fun_prop).comp ((measurable_distOn_apply φ).comp hMeas)).aestronglyMeasurable
      1 (ae_of_all _ fun x=>(norm_cis _).le)
    let a := cis (d*mass φ)
    have hEq : (fun y=>cis (h' y φ))=a • (f ∘ S) := by
      funext y
      rw [hField,shift_apply_window,cis_add]
      change _ = a*cis (h (S y) φ)
      exact mul_comm _ _
    rw [hEq]
    refine (condExp_smul a (f ∘ S) n).trans ?_
    have hC := condExp_transport hm hn hT hS hTm hSn he hf
    have hE : ∀ᵐ y∂Q,(condExp m P f) (S y)=charGaussian (M (S y) φ) (greenCov (A (S y)) φ φ) := by
      have hh : ∀ᵐ x∂Q.map S,condExp m P f x=charGaussian (M x φ) (greenCov (A x) φ φ) := by rw [hS.map_eq];exact hG.2.2 φ
      exact ae_of_ae_map hS.measurable.aemeasurable hh
    filter_upwards [hC,hE] with y hy hEy
    change a*condExp n Q (f ∘ S) y=charGaussian (shift (M (S y)) d φ) (greenCov (A (S y)) φ φ)
    rw [hy]
    change a*(condExp m P f) (S y)=_
    rw [hEy,shift_apply_window]
    unfold a cis charGaussian
    rw [← Complex.exp_add,Complex.ofReal_add]
    congr 1
    ring

end IGBlueprint.Lib.N21_2
