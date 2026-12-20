import IGBlueprint.Lib.N21_3TwistedProjection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3

theorem cancel_twisted_martingale {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {D E : Ω→ℝ} (hD : Integrable D P) (hE : Integrable E P)
    (hEm : StronglyMeasurable[G] E)
    {Z F : Ω→ℂ} (hZm : StronglyMeasurable[G] Z)
    (hZne : ∀ᵐ x∂P,Z x≠0) (hFm : @Measurable Ω ℂ mΩ _ F)
    (hFb : ∀ x,‖F x‖ ≤ 1) (hZb : ∀ᵐ x∂P,‖Z x‖ ≤ 1)
    {k : ℝ} (hk : k≠0)
    (h : P[fun x=>Z x*(k:ℂ)*F x*(D x:ℂ)|G]=ᵐ[P] fun x=>Z x*(E x:ℂ))
    (hF : P[F|G]=ᵐ[P] fun _=>((k⁻¹:ℝ):ℂ)) :
    P[fun x=>F x*((D x-E x:ℝ):ℂ)|G]=ᵐ[P] 0 := by
  let W (x : Ω) := F x*(D x:ℂ)
  let V (x : Ω) := F x*(E x:ℂ)
  let L (x : Ω) := Z x*(k:ℂ)
  have hWi : Integrable W P := hD.ofReal.bdd_mul hFm.aestronglyMeasurable (ae_of_all _ hFb)
  have hVi : Integrable V P := hE.ofReal.bdd_mul hFm.aestronglyMeasurable (ae_of_all _ hFb)
  have hLm : StronglyMeasurable[G] L := hZm.mul_const _
  have hLi : Integrable (fun x=>L x*W x) P := hWi.bdd_mul (hLm.mono hG).aestronglyMeasurable
    (c:=|k|) (hZb.mono fun x hx=>by
      change ‖Z x*(k:ℂ)‖ ≤ |k|
      rw [norm_mul,Complex.norm_real]
      exact mul_le_of_le_one_left (abs_nonneg _) hx)
  have hmul := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hLm.aestronglyMeasurable hLi hWi
  have heq : (fun x=>Z x*(k:ℂ)*F x*(D x:ℂ))=fun x=>L x*W x := by funext x;dsimp [L,W];ring
  rw [heq] at h
  have hW : P[W|G]=ᵐ[P] fun x=>(E x:ℂ)*((k⁻¹:ℝ):ℂ) := by
    filter_upwards [hmul,h,hZne] with x hx hy hn
    change P[fun x=>L x*W x|G] x=L x*P[W|G] x at hx
    have hh : L x*P[W|G] x=Z x*(E x:ℂ) := hx.symm.trans hy
    apply mul_left_cancel₀ (mul_ne_zero hn (Complex.ofReal_ne_zero.2 hk))
    change L x*P[W|G] x=_
    rw [hh]
    have hk' : (k:ℂ)≠0 := Complex.ofReal_ne_zero.2 hk
    push_cast
    field_simp
  have hVeq : V=E • F := by
    funext x
    change F x*(E x:ℂ)=(E x:ℂ)*F x
    ring
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m:=G) hEm.aestronglyMeasurable
    (hVeq ▸ hVi) (Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ hFb))
  have hV : P[V|G]=ᵐ[P] fun x=>(E x:ℂ)*((k⁻¹:ℝ):ℂ) := by
    rw [hVeq]
    filter_upwards [hpull,hF] with x hx hy
    change P[E • F|G] x=(E x:ℂ)*_
    rw [hx]
    change (E x:ℂ)*P[F|G] x=_
    rw [hy]
  have hWV : (fun x=>F x*((D x-E x:ℝ):ℂ))=W-V := by
    funext x
    simp only [W,V,Pi.sub_apply,Complex.ofReal_sub]
    ring
  rw [hWV]
  filter_upwards [condExp_sub hWi hVi G,hW,hV] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz,sub_self]
  rfl

end IGBlueprint.Lib.N21_3
