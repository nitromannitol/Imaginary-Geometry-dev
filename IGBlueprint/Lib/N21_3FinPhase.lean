import IGBlueprint.Lib.N21_3FinShare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped Real

/-! # Node 21.3: moving a phase character along time

Before the horizon the bracket identity moves the character together with the conditional mean;
after the horizon the noise is independent of the past. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

section One

variable {p : Seed} {K : Measure (PlanePair p)} (hp : p.good) (hK : PlanePrescription p K)
include hp hK

omit hp in
theorem aesm_ep (k : ℤ) (s : ℝ) :
    AEStronglyMeasurable[recFilt K p.ρ s] (fun x : PlanePair p => ep p k s x.1) K := by
  refine ⟨fun x : PlanePair p => ep p k s x.1, ?_, EventuallyEq.rfl⟩
  have h : (fun x : PlanePair p => ep p k s x.1) = fun x => (cis (phv p s x.1) : ℂ) ^ k :=
    funext fun x => ep_eq k s x.1
  rw [h]
  have h1 := measurable_phase hK s
  have h2 : Measurable fun z : ℂ => z ^ k := by fun_prop
  exact (h2.comp h1).stronglyMeasurable

/-- **After the horizon.** -/
theorem noise_step {s u : ℝ} (hsu : s ≤ u) (k : ℤ) {Y : PlanePair p → ℂ}
    (hY : AEStronglyMeasurable[recFilt K p.ρ s] Y K) (hYi : Integrable Y K) :
    ∫ x, Y x * ep p k u x.1 ∂K = epC p k s u * ∫ x, Y x * ep p k s x.1 ∂K := by
  have : IsProbabilityMeasure K := hK.1
  have hle := (recFilt K p.ρ).le s
  set l : ℝ := k / dco p with hl
  let E : PlanePair p → ℂ := fun x => cexp (I * ((l * (noiseN p u x.1 - noiseN p s x.1) : ℝ) : ℂ))
  have hEm : Measurable E := by
    have h1 : Measurable fun x : PlanePair p => l * (noiseN p u x.1 - noiseN p s x.1) :=
      (((measurable_noiseN p u).comp measurable_fst).sub
        ((measurable_noiseN p s).comp measurable_fst)).const_mul l
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h1).const_mul I))
  have hEb : ∀ x, ‖E x‖ = 1 := fun x => norm_exp_I_mul _
  have hEi : Integrable E K := Integrable.of_bound hEm.aestronglyMeasurable 1
    (.of_forall fun x => (hEb x).le)
  have hce : (fun _ => ((Real.exp (-(l ^ 2 * (u - s)) / 2) : ℝ) : ℂ)) =ᵐ[K]
      K[E | recFilt K p.ρ s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hEi (fun A _ _ => (integrable_const _).integrableOn)
      (fun A hA _ => ?_) aestronglyMeasurable_const
    rw [noise_char hp hK hsu l hA, setIntegral_const, Complex.real_smul]
  have hYs : AEStronglyMeasurable[recFilt K p.ρ s] (fun x => Y x * ep p k s x.1) K :=
    hY.mul (aesm_ep hK k s)
  have hYsi : Integrable (fun x => Y x * ep p k s x.1) K := by
    refine Integrable.mono' hYi.norm (hYs.mono hle) (.of_forall fun x => ?_)
    rw [norm_mul, norm_ep, mul_one]
  have hYE : Integrable (fun x => (Y x * ep p k s x.1) * E x) K := by
    refine Integrable.mono' hYi.norm ((hYs.mono hle).mul hEm.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, norm_ep, hEb, mul_one, mul_one]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := recFilt K p.ρ s) (.mul ℝ ℂ) hYs
    hYE hEi
  have h1 : ∫ x, (Y x * ep p k s x.1) * E x ∂K =
      ((Real.exp (-(l ^ 2 * (u - s)) / 2) : ℝ) : ℂ) * ∫ x, Y x * ep p k s x.1 ∂K := by
    rw [← integral_condExp hle, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hce] with x h2 h3
    refine h2.trans ?_
    show (Y x * ep p k s x.1) * _ = _
    rw [← h3, mul_comm]
  unfold epC
  rw [mul_right_comm, ← hl, ← h1, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (hK.2.2.1.mono fun x he => ?_)
  beta_reduce
  rw [ep_step hp he k s u]
  simp only [E, noiseN_eq he]
  rw [← hl]; ring

variable {T ρ : ℝ} (hρ : 0 < ρ) {φ ψ : PlaneTest}
  (hφ0 : mass φ = 0) (hφ : OffZero ρ φ) (hψ : IsCenter p T ψ) (hψρ : OffZero ρ ψ)
  {m : ℝ → PlanePair p → ℝ} (hm : JointData p K T ρ φ ψ m)
include hρ hφ0 hφ hψ hψρ hm

/-- **Before the horizon.** -/
theorem bracket_step {s u : ℝ} (hsu : s ≤ u) (hu : u ≤ T) (k : ℤ) {Z : PlanePair p → ℂ}
    (hZ : AEStronglyMeasurable[recFilt K p.ρ s] Z K) {B : ℝ} (hB : ∀ᵐ x ∂K, ‖Z x‖ ≤ B) :
    ∫ x, (Z x * ep p k u x.1) * brR p m φ ψ (k / dco p) u x ∂K =
      epC p k s u * ∫ x, (Z x * ep p k s x.1) * brR p m φ ψ (k / dco p) s x ∂K := by
  have hd := dco_pos hp
  have hω : ∃ j : ℤ, p.r * (k / dco p) = 2 * π * j := ⟨k, by rw [r_eq hp]; field_simp⟩
  have hZs : AEStronglyMeasurable[recFilt K p.ρ s] (fun x => Z x * ep p k s x.1) K :=
    hZ.mul (aesm_ep hK k s)
  have h := mul_bracket hp hK hρ hφ0 hφ hψ hψρ hm hω hsu hu hZs (B := B)
    (hB.mono fun x hx => by rw [norm_mul, norm_ep, mul_one]; exact hx)
  unfold epC
  rw [mul_right_comm, ← h, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (hK.2.2.1.mono fun x he => ?_)
  beta_reduce
  rw [ep_step hp he k s u]
  ring

end One

end IGBlueprint.Lib.N21_3Fin
