import IGBlueprint.Lib.N22_1ComplCharTransfer
import IGBlueprint.Lib.N22_1CompletedDifferenceStep

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 N21_2 InteractingSLE InteractingSLE.WholeField

/-- A normalized twisted stopped mean difference transfers to the
explicit Brownian continuation and then to every real innovation. -/
theorem completed_twist_innovation_step {Ω Ξ : Type}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ}
    {N D : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} {β : ℝ≥0→Ξ→ℝ}
    (hN : StronglyAdapted F N) (hD : StronglyAdapted F D)
    (hDi : ∀ t,Integrable (D t) P)
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x)))
    (hβ : IsFilteredPreBrownian β G Q) (hβc : ∀ w,Continuous (β · w))
    (hBrown : IsFilteredBrownianReal (prodFiltration F G)
      (complNoise N (fun t x=>min t (T x)) β) (P.prod Q))
    (hMart : ∀ a : ℝ,∀ s t : ℝ≥0,s≤t→
      P[fun x=>cis (a*N t x)*(Real.exp (a^2*(min t (T x):ℝ)/2):ℂ)*(D t x:ℂ)|F s]=ᵐ[P]
      fun x=>cis (a*N s x)*(Real.exp (a^2*(min s (T x):ℝ)/2):ℂ)*(D s x:ℂ)) :
    let B := complNoise N (fun t x=>min t (T x)) β
    let D' (t : ℝ≥0) (z : Ω×Ξ) := D t z.1
    ∀ s t : ℝ≥0,s≤t→
      (P.prod Q)[D' t|prodFiltration F G s⊔observed (fun z=>B t z-B s z)]=ᵐ[P.prod Q] D' s := by
  intro B D' s t hst
  have hD'm (u : ℝ≥0) : StronglyMeasurable[prodFiltration F G u] (D' u) :=
    ((hD u).measurable.comp (measurable_fst : @Measurable (Ω×Ξ) Ω
      (prodFiltration F G u) (F u) Prod.fst)).stronglyMeasurable
  have hD'i (u : ℝ≥0) : Integrable (D' u) (P.prod Q) := (hDi u).comp_fst Q
  apply completed_difference_step hBrown hst (hD'i t) (hD'i s) (hD'm s)
  intro a
  let ℓ (t : ℝ≥0) (x : Ω) := min t (T x)
  let Z (t : ℝ≥0) (x : Ω) :=
    cis (a*N t x)*(Real.exp (a^2*(ℓ t x:ℝ)/2):ℂ)*(D t x:ℂ)
  let W (t : ℝ≥0) (z : Ω×Ξ) :=
    cis (a*B t z)*(Real.exp (a^2*(t:ℝ)/2):ℂ)*(D' t z:ℂ)
  have hZ (u : ℝ≥0) : Measurable[F u] (Z u) := by
    exact ((N21_2.continuous_cis.measurable.comp ((hN u).measurable.const_mul a)).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        (((NNReal.continuous_coe.measurable.comp (hℓ u)).const_mul (a^2)).div_const 2)))).mul
      (Complex.measurable_ofReal.comp (hD u).measurable)
  have hZi (u : ℝ≥0) : Integrable (Z u) P := by
    have hF : Measurable (fun x=>cis (a*N u x)*(Real.exp (a^2*(ℓ u x:ℝ)/2):ℂ)) := by
      exact ((N21_2.continuous_cis.measurable.comp (((hN u).measurable.mono (F.le u) le_rfl).const_mul a)).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((((NNReal.continuous_coe.measurable.comp (hℓ u)).mono (F.le u) le_rfl).const_mul (a^2)).div_const 2))))
    have hDb : Integrable (fun x=>(D u x:ℂ)) P := (hDi u).ofReal
    apply hDb.bdd_mul hF.aestronglyMeasurable (c:=Real.exp (a^2*(u:ℝ)/2))
    exact ae_of_all _ fun x=>by
      rw [norm_mul,IGBlueprint.Lib.norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.2 (min_le_left u (T x))) (sq_nonneg a)) (by norm_num)
  have hWm (u : ℝ≥0) : StronglyMeasurable[prodFiltration F G u] (W u) :=
    (((N21_2.continuous_cis.measurable.comp ((hBrown.2.1 u).const_mul a)).mul_const _).mul
      (Complex.measurable_ofReal.comp (hD'm u).measurable)).stronglyMeasurable
  have hWi (u : ℝ≥0) : Integrable (W u) (P.prod Q) := by
    have h : Integrable (fun z=>(D' u z:ℂ)) (P.prod Q) := (hD'i u).ofReal
    apply h.bdd_mul
      (((N21_2.continuous_cis.measurable.comp (((hBrown.2.1 u).mono ((prodFiltration F G).le u) le_rfl).const_mul a)).mul_const
        (Real.exp (a^2*(u:ℝ)/2):ℂ))).aestronglyMeasurable
      (c:=Real.exp (a^2*(u:ℝ)/2))
    exact ae_of_all _ fun z=>by
      change ‖cis (a*B u z)*(Real.exp (a^2*(u:ℝ)/2):ℂ)‖≤Real.exp (a^2*(u:ℝ)/2)
      rw [norm_mul,IGBlueprint.Lib.norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hFactor (u : ℝ≥0) : (fun z : Ω×Ξ=>Z u z.1*complChar β a u (ℓ u z.1) z.2)=W u := by
    funext z
    unfold Z W complChar B cis complNoise
    simp only [ℓ,D',Complex.ofReal_exp,←min_assoc,min_self]
    rw [mul_assoc, mul_comm (D u z.1 : ℂ),←mul_assoc,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 2
    push_cast
    ring
  have hTw := complChar_twisted_step hβ hβc a hst hℓ
    (fun x=>by change min s (min t (T x))=min s (T x); rw [←min_assoc,min_eq_left hst])
    Z hZ hZi (hMart a s t hst)
    (fun u=>by rw [hFactor];exact hWi u) (by rw [hFactor];exact hWm s)
  rw [hFactor,hFactor] at hTw
  let c (u : ℝ≥0) := Real.exp (a^2*(u:ℝ)/2)
  have hNorm (u : ℝ≥0) : (fun z=>cis (a*B u z)*(D' u z:ℂ))=(c u)⁻¹ • W u := by
    funext z
    simp only [Pi.smul_apply,Complex.real_smul]
    dsimp [W,c]
    let r : ℂ := (Real.exp (a^2*(u:ℝ)/2):ℂ)
    have hr : r≠0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
    change cis (a*B u z)*(D' u z:ℂ)=r⁻¹*(cis (a*B u z)*r*(D' u z:ℂ))
    calc
      _=(r⁻¹*r)*(cis (a*B u z)*(D' u z:ℂ)) := by rw [inv_mul_cancel₀ hr,one_mul]
      _=_ := by ring
  rw [hNorm]
  refine (condExp_smul (μ:=P.prod Q) ((c t)⁻¹) (W t) (prodFiltration F G s)).trans ?_
  filter_upwards [hTw] with z hz
  simp only [Pi.smul_apply,hz,Complex.real_smul]
  change (((c t)⁻¹:ℝ):ℂ)*W s z=_
  have hscalar : (c t)⁻¹*c s=Real.exp (-(a^2*((t:ℝ)-s))/2) := by
    dsimp [c]
    rw [←Real.exp_neg,←Real.exp_add]
    congr 1
    ring
  change (((c t)⁻¹:ℝ):ℂ)*(cis (a*B s z)*(c s:ℂ)*(D' s z:ℂ))=_
  calc
    _=cis (a*B s z)*((((c t)⁻¹:ℝ):ℂ)*(c s:ℂ))*(D' s z:ℂ) := by ring
    _=_ := by rw [←Complex.ofReal_mul,hscalar]

end IGBlueprint.Lib.N22_1
