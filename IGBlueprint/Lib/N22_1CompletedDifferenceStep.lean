import IGBlueprint.Lib.N22_1BrownianRealChar
import IGBlueprint.Lib.N22_1RealCharStep

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 N21_2 InteractingSLE

/-- A twisted mean difference for the completed real Brownian noise
vanishes conditionally on each entire real increment. The exponential
is scaled by a deterministic terminal factor, so its past modulus is
bounded by one on the finite interval. -/
theorem completed_difference_step {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0→Ω→ℝ} (hB : IsFilteredBrownianReal F B P)
    {s t : ℝ≥0} (hst : s≤t) {D E : Ω→ℝ}
    (hD : Integrable D P) (hE : Integrable E P) (hEm : StronglyMeasurable[F s] E)
    (hTw : ∀ a : ℝ,P[fun x=>cis (a*B t x)*(D x:ℂ)|F s]=ᵐ[P]
      fun x=>cis (a*B s x)*(Real.exp (-(a^2*((t:ℝ)-s))/2):ℂ)*(E x:ℂ)) :
    P[D|F s⊔observed (fun x=>B t x-B s x)]=ᵐ[P] E := by
  let n (x : Ω) := B t x-B s x
  have hn : Measurable n := ((hB.2.1 t).mono (F.le t) le_rfl).sub ((hB.2.1 s).mono (F.le s) le_rfl)
  apply condExp_eq_of_real_char_step (F.le s) hn hD hE hEm
  intro a
  let Z (x : Ω) := cis (a*B s x)*(Real.exp (-(a^2*((t:ℝ)-s))/2):ℂ)
  let L (x : Ω) := cis (a*n x)
  let c := Real.exp (a^2*((t:ℝ)-s)/2)
  have hZm : StronglyMeasurable[F s] Z :=
    ((N21_2.continuous_cis.measurable.comp ((hB.2.1 s).const_mul a)).mul_const _).stronglyMeasurable
  have hZne : ∀ᵐ x∂P,Z x≠0 := ae_of_all _ fun x=>mul_ne_zero (by unfold cis;exact Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have hZb : ∀ᵐ x∂P,‖Z x‖≤1 := ae_of_all _ fun x=>by
    change ‖cis (a*B s x)*(Real.exp (-(a^2*((t:ℝ)-s))/2):ℂ)‖≤1
    rw [norm_mul,IGBlueprint.Lib.norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by
      have hd : 0≤(t:ℝ)-s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      have := mul_nonneg (sq_nonneg a) hd
      linarith)
  have hLm : Measurable L := N21_2.continuous_cis.measurable.comp (measurable_const.mul hn)
  have hLb (x : Ω) : ‖L x‖≤1 := by change ‖cis (a*n x)‖≤1; rw [IGBlueprint.Lib.norm_cis]
  have hc : c≠0 := Real.exp_ne_zero _
  have hF := brownian_real_char_condExp hB hst a
  have hFc : P[L|F s]=ᵐ[P] fun _=>((c⁻¹:ℝ):ℂ) := by
    have he : Real.exp (-(a^2*((t:ℝ)-s))/2)=c⁻¹ := by rw [show -(a^2*((t:ℝ)-s))/2= -(a^2*((t:ℝ)-s)/2) by ring,Real.exp_neg]
    simpa only [L,n,he] using hF
  have he (x : Ω) : Z x*(c:ℂ)*L x*(D x:ℂ)=cis (a*B t x)*(D x:ℂ) := by
    dsimp [Z,c,L,n]
    rw [mul_assoc (cis _) _ _,←Complex.ofReal_mul,←Real.exp_add,show -(a^2*((t:ℝ)-s))/2+a^2*((t:ℝ)-s)/2=0 by ring,Real.exp_zero,Complex.ofReal_one,mul_one,←cis_add]
    congr 2
    ring
  have hCE : P[fun x=>Z x*(c:ℂ)*L x*(D x:ℂ)|F s]=ᵐ[P] fun x=>Z x*(E x:ℂ) :=
    (condExp_congr_ae (ae_of_all _ he)).trans (hTw a)
  exact cancel_twisted_martingale (F.le s) hD hE hEm hZm hZne hLm hLb hZb hc hCE hFc

end IGBlueprint.Lib.N22_1
