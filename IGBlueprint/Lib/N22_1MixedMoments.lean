import IGBlueprint.Lib.N22_1CenterMoments

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1

/-- Polarization of the real square conditional moments computes an
actual mixed conditional moment. The covariance term may be random. -/
theorem conditional_mixed_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : MeasurableSpace Ω)
    {X Y : Ω→ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {a b v w c : Ω→ℝ}
    (hXX : P[fun x=>X x^2|G]=ᵐ[P] fun x=>a x^2+v x)
    (hYY : P[fun x=>Y x^2|G]=ᵐ[P] fun x=>b x^2+w x)
    (hXY : P[fun x=>(X x+Y x)^2|G]=ᵐ[P] fun x=>(a x+b x)^2+v x+w x+2*c x) :
    P[fun x=>X x*Y x|G]=ᵐ[P] fun x=>a x*b x+c x := by
  have hXXi := hX.integrable_sq
  have hYYi := hY.integrable_sq
  have hXYi : Integrable (fun x=>(X x+Y x)^2) P := (hX.add hY).integrable_sq
  have he : (fun x=>X x*Y x)=(1/2:ℝ) •
      ((fun x=>(X x+Y x)^2)-(fun x=>X x^2)-(fun x=>Y x^2)) := by
    funext x
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [he]
  refine (condExp_smul (μ:=P) (1/2:ℝ) _ G).trans ?_
  have h₁ := condExp_sub (m:=G) hXYi hXXi
  have h₂ := condExp_sub (m:=G) (hXYi.sub hXXi) hYYi
  filter_upwards [h₁,h₂,hXX,hYY,hXY] with x hx₁ hx₂ hx₃ hx₄ hx₅
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at *
  rw [hx₂,hx₁,hx₃,hx₄,hx₅]
  ring

/-- For actual real Gaussian conditional means, a finite early restriction
makes the mixed product plus its remaining covariance a martingale. -/
theorem mixed_moment_martingale {Ω I : Type} [mΩ : MeasurableSpace Ω] [Preorder I]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration I mΩ}
    {X Y : Ω→ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (a b v w c : I→Ω→ℝ)
    (hAdapt : StronglyAdapted F (fun t x=>a t x*b t x+c t x))
    (hXX : ∀ t,P[fun x=>X x^2|F t]=ᵐ[P] fun x=>a t x^2+v t x)
    (hYY : ∀ t,P[fun x=>Y x^2|F t]=ᵐ[P] fun x=>b t x^2+w t x)
    (hXY : ∀ t,P[fun x=>(X x+Y x)^2|F t]=ᵐ[P] fun x=>(a t x+b t x)^2+v t x+w t x+2*c t x) :
    Martingale (fun t x=>a t x*b t x+c t x) F P := by
  exact (martingale_condExp (fun x=>X x*Y x) F P).congr hAdapt
    (fun t=>conditional_mixed_moment (F t) hX hY (hXX t) (hYY t) (hXY t))

end IGBlueprint.Lib.N22_1
