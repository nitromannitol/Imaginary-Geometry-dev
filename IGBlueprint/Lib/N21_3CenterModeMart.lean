import IGBlueprint.Lib.N21_3RealCrossStep
import IGBlueprint.Lib.N21_3DeterministicClamp

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito InteractingSLE

theorem center_mode_martingale {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : ℝ≥0→Ω→ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBs : IsSqMart F P B (fun t _=>(t:ℝ))) {T : ℝ≥0}
    {Y C : ℝ≥0→Ω→ℝ}
    (hY : ∀ t≤T,Measurable[F t] (Y t)) (hC : ∀ t≤T,Measurable[F t] (C t))
    {S : Set Ω} (hS : MeasurableSet[F 0] S) {U : ℝ≥0→Ω→ℝ}
    (hM : IsSqMart F P (fun t=>S.indicator (Y (min t T))) U)
    {K D w : ℝ} (hK : 0≤K) (hD : 0≤D) (hw : w≠0)
    (hBd : ∀ s t : ℝ≥0,s≤t→t≤T→∀ᵐ x∂P.restrict S,
      |Y s x|≤K ∧ |Y t x|≤K ∧ |C s x|≤K ∧ |C t x|≤K ∧ |C s x-C t x|≤D*((t:ℝ)-s))
    (hTw : ∀ s t : ℝ≥0,s≤t→t≤T→∀ A : Set Ω,MeasurableSet[F s] A →
      (∫ x in A∩S,cexp (I*((w*(B t x-B s x):ℝ):ℂ))*(I*(Y t x:ℂ)-(w*C t x:ℝ))∂P)=
        (Real.exp (-(w^2*((t:ℝ)-s))/2):ℂ)*∫ x in A∩S,I*(Y s x:ℂ)-(w*C s x:ℝ)∂P) :
    Martingale (fun t x=>S.indicator (Y (min t T)) x*B (min t T) x+S.indicator (C (min t T)) x) F P := by
  let B' (t : ℝ≥0) := B (min t T)
  let M (t : ℝ≥0) := S.indicator (Y (min t T))
  let A' (t : ℝ≥0) := -S.indicator (C (min t T))
  have hs : MeasurableSet S := F.le 0 S hS
  have hA' : StronglyAdapted F A' := fun t=>(((hC (min t T) (min_le_right _ _)).mono (F.mono (min_le_left _ _)) le_rfl).indicator (F.mono (zero_le : (0 : ℝ≥0) ≤ _) S hS)).stronglyMeasurable.neg
  have hi (t : ℝ≥0) : Integrable (A' t) P := by
    have h := hBd (min t T) (min t T) le_rfl (min_le_right _ _)
    refine Integrable.of_bound ((hA' t).mono (F.le t)).aestronglyMeasurable K ?_
    have hmem : ∀ᵐ x∂P,x∈S→|C (min t T) x|≤K := (ae_restrict_iff' hs).1 (h.mono fun x hx=>hx.2.2.1)
    filter_upwards [hmem] with x hx
    by_cases hxS : x∈S
    · simpa [A',hxS,Real.norm_eq_abs] using hx hxS
    · simp [A',hxS,hK]
  let Q := 2*K*w^2/6*(∫ y,|y|^3∂gaussianReal 0 1)+D*|w| *(∫ y,|y|^1∂gaussianReal 0 1)
  have hQ : 0≤Q := by
    unfold Q
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _))
      (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (abs_nonneg _) _))
  have hM' : IsSqMart F P M U := hM
  have hB' : IsSqMart F P B' (fun t _=>((min t T:ℝ≥0):ℝ)) := isSqMart_min_const hBs T
  have hCross := martingale_of_cross_mesh hM' hB' hA' hi hQ ?_
  · simpa [M,B',A',Pi.neg_apply] using hCross
  · intro s t hst A hA
    by_cases hsT : s≤T
    · let v := min t T
      have hsv : s≤v := le_min hst hsT
      have hvT : v≤T := min_le_right _ _
      have hAv : MeasurableSet[F s] (A∩S) := hA.inter (F.mono (zero_le : (0 : ℝ≥0) ≤ _) S hS)
      have hb := (hBd s v hsv hvT).mono fun x hx=>hx
      have hAb : ∀ᵐ x∂P.restrict (A∩S),|Y s x|≤K ∧ |Y v x|≤K ∧ |C s x|≤K ∧ |C v x|≤K ∧ |C s x-C v x|≤D*((v:ℝ)-s) := by
        rw [← Measure.restrict_restrict (F.le s A hA)]
        exact ae_restrict_of_ae hb
      have he := real_cross_step_error hB hsv hAv (hY s hsT) (hC s hsT)
        ((hY v hvT).mono (F.le v) le_rfl) ((hC v hvT).mono (F.le v) le_rfl)
        hK hD hw hAb (hTw s v hsv hvT A hA)
      have hM' : (fun x=>(M t x-M s x)*(B' t x-B' s x))=
        S.indicator (fun x=>(Y v x-Y s x)*(B v x-B s x)) := by
        funext x
        by_cases hx : x∈S <;> simp [M,B',v,min_eq_left hsT,hx]
      have hC' : (fun x=>A' t x-A' s x)=S.indicator (fun x=>C s x-C v x) := by
        funext x
        by_cases hx : x∈S <;> simp [A',v,min_eq_left hsT,hx] <;> ring
      rw [hM',hC',integral_indicator hs,integral_indicator hs,Measure.restrict_restrict hs,inter_comm S A]
      refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3) hQ)
      have hv : (v:ℝ)≤t := NNReal.coe_le_coe.2 (min_le_left _ _)
      linarith
    · have hst' : T ≤ s := le_of_not_ge hsT
      have htt : T ≤ t := hst'.trans hst
      simp [M,B',A',min_eq_right hst',min_eq_right htt]
      positivity

end IGBlueprint.Lib.N21_3
