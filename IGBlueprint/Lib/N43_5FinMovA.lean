import IGBlueprint.Lib.N43_5FinGluA
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N21_2FinLevel
import InteractingSLE.Spec.Sec7.FlowReflectCov

/-!
# Node 43.5: kernels under the symmetries of the half-plane

`Mov E T c ε ρ`: the involution `E` of the fields, `E h φ = ε h (T φ) + c φ`, which moves the points by `ρ`. The three cases are the sign
(`mov_neg`), the mirror (`mov_flip`) and the exchange (`mov_exch`). `green_pull`: a free field kernel is carried back by `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

/-- A symmetry of the fields over the involution `ρ` of the half-plane. -/
structure Mov (E : HField → HField) (T : HTest → HTest) (c : HTest → ℝ) (ε : ℝ) (ρ : ℂ → ℂ) : Prop where
  meas : Measurable E
  val : ∀ h φ, E h φ = ε * h (T φ) + c φ
  sign : ε = 1 ∨ ε = -1
  field : ∀ h, E (E h) = h
  test : ∀ φ, T (T φ) = φ
  maps : MapsTo ρ H H
  back : ∀ z ∈ H, ρ (ρ z) = z
  cont : ContinuousOn ρ H
  cov : ∀ V : Set ℂ, IsOpen V → V ⊆ H → ∀ φ : HTest, greenCov (ρ '' V) φ φ = greenCov V (T φ) (T φ)

namespace Mov

variable {E : HField → HField} {T : HTest → HTest} {c : HTest → ℝ} {ε : ℝ} {ρ : ℂ → ℂ} (mv : Mov E T c ε ρ)
include mv

theorem sq : ε * ε = 1 := by rcases mv.sign with h | h <;> rw [h] <;> norm_num

theorem shift (φ : HTest) : c φ + ε * c (T φ) = 0 := by
  have h1 := mv.field 0
  have h2 : E (E 0) φ = 0 := by rw [h1]; rfl
  rw [mv.val, mv.val, mv.test] at h2
  have h3 : (0 : HField) φ = 0 := rfl
  rw [h3] at h2
  linarith

/-- The image of an open set is a preimage. -/
theorem image_eq {V : Set ℂ} (hV : V ⊆ H) : ρ '' V = H ∩ ρ ⁻¹' V := by
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨mv.maps (hV hv), by show ρ (ρ v) ∈ V; rw [mv.back _ (hV hv)]; exact hv⟩
  · rintro ⟨h1, h2⟩; exact ⟨ρ w, h2, mv.back w h1⟩

theorem isOpen_image {V : Set ℂ} (hO : IsOpen V) (hV : V ⊆ H) : IsOpen (ρ '' V) := by
  rw [mv.image_eq hV]; exact mv.cont.isOpen_inter_preimage QuantumZipper.isOpen_H hO

theorem image_sub {V : Set ℂ} (hV : V ⊆ H) : ρ '' V ⊆ H := by rw [mv.image_eq hV]; exact inter_subset_left

/-- **A free field kernel is carried back.** -/
theorem green_pull {P Q : Measure HField} [IsProbabilityMeasure P] (hQ : P.map E = Q) {Y : Type} [MeasurableSpace Y] {F : HField → Y}
    (hF : AEMeasurable F Q) {A : HField → Set ℂ} {M : HField → HField} (hA : ∀ᵐ h ∂Q, IsOpen (A h) ∧ A h ⊆ H)
    (g : GreenGiven Q (readSigma Q F) id M A) :
    GreenGiven P (readSigma P (F ∘ E)) id (fun h => E (M (E h))) (fun h => ρ '' A (E h)) := by
  have hE : AEMeasurable E P := mv.meas.aemeasurable
  have hm : ∀ X : Set HField, Known Q (readSigma Q F) X → Known P (readSigma P (F ∘ E)) (E ⁻¹' X) := fun X hX => by
    obtain ⟨B, hB, h1⟩ := hX
    obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hB
    refine ⟨E ⁻¹' B, N22_1Fin.mem_readSigma.2 ⟨mv.meas h2, C, hC, ?_⟩, ?_⟩
    · rw [← hQ] at h3; exact ae_of_ae_map hE h3
    · rw [← hQ] at h1; exact ae_of_ae_map hE h1
  have : IsProbabilityMeasure Q := hQ ▸ (Measure.isProbabilityMeasure_map_iff hE).2 inferInstance
  refine ⟨?_, fun B hB => ?_, fun φ => ?_⟩
  · have h1 : AEMeasurable (M ∘ E) P := AEMeasurable.comp_aemeasurable (by rw [hQ]; exact g.1) hE
    exact mv.meas.comp_aemeasurable h1
  · exact hm _ (g.2.1 _ (mv.meas hB))
  · set ψ : HTest := ε • T φ with hψ
    have e1 : ∀ h : HField, h ψ = ε * h (T φ) := fun h => by rw [hψ, map_smul]; rfl
    have e2 : ∀ h : HField, h φ = E h ψ + c φ := fun h => by
      rw [e1, mv.val, mv.test, mul_add, ← mul_assoc, mv.sq]
      linarith [mv.shift φ]
    have h1 := N32_3Fin.condExp_pull hE hQ hF (f := fun h : HField => cis (h ψ))
      (N42_1Fin.integrable_cis (N25_2.measurable_eval ψ).aestronglyMeasurable)
    have h2 := g.2.2 ψ
    rw [← hQ] at h2 hA
    have h2 := ae_of_ae_map hE h2
    have hA := ae_of_ae_map hE hA
    rw [hQ] at h2
    have h3 : (fun h : HField => cis (h φ)) = fun h => cis (c φ) • cis (E h ψ) := funext fun h => by
      rw [e2, smul_eq_mul]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    show P[fun h : HField => cis (h φ) | _] =ᵐ[P] _
    rw [h3]
    have h4 : P[cis (c φ) • (fun h : HField => cis (E h ψ)) | readSigma P (F ∘ E)] =ᵐ[P]
        cis (c φ) • P[(fun h : HField => cis (E h ψ)) | readSigma P (F ∘ E)] := condExp_smul _ _ _
    refine h4.trans ?_
    filter_upwards [h1, h2, hA] with h a1 a2 a3
    have e3 : P[fun h : HField => cis (E h ψ) | readSigma P (F ∘ E)] h = charGaussian (M (E h) ψ) (greenCov (A (E h)) ψ ψ) := a1.symm.trans a2
    refine (congrArg (fun x : ℂ => cis (c φ) * x) e3).trans ?_
    have e4 : greenCov (A (E h)) ψ ψ = greenCov (ρ '' A (E h)) φ φ := by
      rw [mv.cov _ a3.1 a3.2]
      rcases mv.sign with h0 | h0
      · rw [hψ, h0, one_smul]
      · rw [hψ, h0, neg_one_smul]; exact N21_2Fin.greenCov_neg _ _
    rw [e4, e2 (E (M (E h))), mv.field]
    unfold charGaussian cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring

end Mov

/-! ### The three symmetries -/

theorem mov_neg : Mov (fun h => -h) (fun φ => φ) (fun _ => 0) (-1) id where
  meas := N7_1F.measurable_neg_fld
  val h φ := by show -h φ = _; ring
  sign := Or.inr rfl
  field h := neg_neg h
  test _ := rfl
  maps _ h := h
  back _ _ := rfl
  cont := continuousOn_id
  cov V _ _ φ := by rw [image_id]

theorem mov_flip : Mov flip mir (fun _ => 0) (-1) (fun z => -star z) where
  meas := meas_flip
  val h φ := by rw [flip_apply]; ring
  sign := Or.inr rfl
  field := flip_flip
  test := mir_mir
  maps _ h := sigma_H h
  back z _ := by simp
  cont := sigma.continuous.continuousOn
  cov V _ _ φ := InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_image_reflectC V φ φ

theorem push_push (φ : HTest) : conf_J.push (conf_J.push φ) = φ := test_ext fun g => by
  rw [conf_J.push_int, conf_J.push_int]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show g (-(-z⁻¹)⁻¹) * φ z = _
  rw [inv_neg, neg_neg, inv_inv]

theorem mov_exch (k : ℝ) : Mov (exchangeField k) (fun φ => conf_J.push φ) (fun φ => ∫ z, lift k z * φ z) 1 (fun z => -z⁻¹) where
  meas := meas_exch k
  val h φ := by rw [exch_apply]; ring
  sign := Or.inl rfl
  field := exch_exch k
  test := push_push
  maps := conf_J.maps
  back z _ := by rw [inv_neg, neg_neg, inv_inv]
  cont := conf_J.hol.continuousOn
  cov V hV hVH φ := by
    have h1 := conf_J.push_cov hV hVH (conf_J.push φ) (conf_J.push φ)
    rw [push_push] at h1; exact h1

end IGBlueprint.Lib.N43_5Fin
