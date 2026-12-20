import IGBlueprint.Lib.N22_1ComplCharFactor
import InteractingSLE.Spec.Coupling.WholeField5Ext

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.WholeField

/-- A product-filtration martingale test can be checked on measurable
rectangles. This also works for an integrable complex martingale. -/
theorem condExp_eq_of_product_boxes {Ω Ξ : Type}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ} {s : ℝ≥0}
    {f g : Ω×Ξ→ℂ} (hf : Integrable f (P.prod Q)) (hg : Integrable g (P.prod Q))
    (hgm : StronglyMeasurable[prodFiltration F G s] g)
    (hbox : ∀ {A : Set Ω} {B : Set Ξ},MeasurableSet[F s] A→MeasurableSet[G s] B→
      ∫ z in A×ˢB,f z ∂(P.prod Q)=∫ z in A×ˢB,g z ∂(P.prod Q)) :
    (P.prod Q)[f|prodFiltration F G s]=ᵐ[P.prod Q] g := by
  let H := prodFiltration F G
  have hAll (A : Set (Ω×Ξ)) (hA : MeasurableSet[H s] A) :
      ∫ z in A,f z ∂(P.prod Q)=∫ z in A,g z ∂(P.prod Q) := by
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ => ∫ z in A,f z ∂(P.prod Q)=∫ z in A,g z ∂(P.prod Q))
      (@generateFrom_prod Ω Ξ (F s) (G s)).symm (@isPiSystem_prod Ω Ξ (F s) (G s))
      ?_ ?_ ?_ ?_ A hA
    · simp
    · rintro _ ⟨B,hB,C,hC,rfl⟩
      exact hbox hB hC
    · intro A hA hEq
      have hm := H.le s A hA
      have he := hbox (A:=univ) (B:=univ) MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ,Measure.restrict_univ] at he
      have h1 := integral_add_compl hm hf
      have h2 := integral_add_compl hm hg
      rw [hEq,he,←h2] at h1
      exact add_left_cancel h1
    · intro A hd hm hEq
      have hm' (i : ℕ) := H.le s _ (hm i)
      rw [integral_iUnion hm' hd hf.integrableOn,integral_iUnion hm' hd hg.integrableOn]
      exact tsum_congr hEq
  exact (ae_eq_condExp_of_forall_setIntegral_eq (H.le s) hf
    (fun _ _ _=>hg.integrableOn) (fun A hA _=>(hAll A hA).symm) hgm.aestronglyMeasurable).symm

/-- Transfer a twisted stopped martingale identity across the explicit
independent Brownian completion. The conditional tests on the auxiliary
past depend only on the already observed stopped clock. -/
theorem complChar_twisted_step {Ω Ξ : Type}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mΞ} {B : ℝ≥0→Ξ→ℝ}
    (hB : IsFilteredPreBrownian B G Q) (hBc : ∀ w,Continuous fun u=>B u w)
    (a : ℝ) {s t : ℝ≥0} (hst : s≤t)
    {ℓ : ℝ≥0→Ω→ℝ≥0} (hℓ : ∀ u,Measurable[F u] (ℓ u))
    (hmin : ∀ x,min s (ℓ t x)=ℓ s x)
    (Z : ℝ≥0→Ω→ℂ) (hZ : ∀ u,Measurable[F u] (Z u))
    (hZi : ∀ u,Integrable (Z u) P)
    (hmart : P[Z t|F s]=ᵐ[P] Z s)
    (hi : ∀ u,Integrable (fun z : Ω×Ξ=>Z u z.1*complChar B a u (ℓ u z.1) z.2) (P.prod Q))
    (hs : StronglyMeasurable[prodFiltration F G s]
      (fun z : Ω×Ξ=>Z s z.1*complChar B a s (ℓ s z.1) z.2)) :
    (P.prod Q)[fun z : Ω×Ξ=>Z t z.1*complChar B a t (ℓ t z.1) z.2|prodFiltration F G s]=ᵐ[P.prod Q]
      fun z=>Z s z.1*complChar B a s (ℓ s z.1) z.2 := by
  apply condExp_eq_of_product_boxes (hi t) (hi s) hs
  intro A C hA hC
  have hA' := F.le s A hA
  have hC' := G.le s C hC
  let Ψ (v : ℝ≥0) := ∫ w in C,complChar B a s v w ∂Q
  have hBm (u : ℝ≥0) : Measurable (B u) := ((hB.stronglyAdapted u).measurable).mono (G.le u) le_rfl
  have hjoint : Measurable (fun z : ℝ≥0×Ξ=>complChar B a s z.1 z.2) := by
    have hB' := measurable_uncurry_of_continuous_of_measurable
      (u:=fun v w=>B (min s v) w) (fun w=>(hBc w).comp (continuous_const.min continuous_id))
      (fun v=>hBm (min s v))
    unfold complChar
    have h1 := (Complex.measurable_ofReal.comp (((hBm s).comp measurable_snd).sub hB')).const_mul (a:ℂ)
    have h2 : Measurable (fun z : ℝ≥0×Ξ=>(a^2*((s:ℝ)-(min s z.1:ℝ))/2:ℝ)) := by fun_prop
    exact Complex.measurable_exp.comp ((h1.mul_const I).add (Complex.measurable_ofReal.comp h2))
  have hΨm : Measurable Ψ := (hjoint.stronglyMeasurable.integral_prod_right' (ν:=Q.restrict C)).measurable

  have hΨb (v : ℝ≥0) : ‖Ψ v‖≤Real.exp (a^2*(s:ℝ)/2) := by
    unfold Ψ
    apply (norm_integral_le_of_norm_le_const (μ:=Q.restrict C) (C:=Real.exp (a^2*(s:ℝ)/2)) _).trans
    · exact mul_le_of_le_one_right (Real.exp_pos _).le (by simp)
    · exact ae_of_all _ fun w=>by
        rw [complChar,Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp [← Complex.ofReal_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sub_le_self _ (le_min (NNReal.coe_nonneg s) (NNReal.coe_nonneg v))) (sq_nonneg a)) (by norm_num)
  let L (x : Ω) := Ψ (ℓ s x)
  have hLm : StronglyMeasurable[F s] L := (hΨm.comp (hℓ s)).stronglyMeasurable
  have hLmb : ∀ᵐ x∂P,‖L x‖≤Real.exp (a^2*(s:ℝ)/2) := ae_of_all _ fun x=>hΨb _
  have hprod (u : ℝ≥0) : Integrable (fun x=>Z u x*L x) P :=
    (hZi u).mul_bdd (hLm.mono (F.le s)).aestronglyMeasurable hLmb
  have hCE := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hLm.aestronglyMeasurable (show Integrable (fun x=>L x*Z t x) P by simpa only [mul_comm] using hprod t) (hZi t)
  have hEq : P[fun x=>Z t x*L x|F s]=ᵐ[P] fun x=>Z s x*L x := by
    filter_upwards [hCE,hmart] with x hx hy
    change P[fun x=>L x*Z t x|F s] x=L x*P[Z t|F s] x at hx
    simpa only [mul_comm,hy] using hx
  have hout (u : ℝ≥0) (hu : s≤u) (hclock : ∀ x,min s (ℓ u x)=ℓ s x) :
      ∫ z in A×ˢC,Z u z.1*complChar B a u (ℓ u z.1) z.2 ∂(P.prod Q)=
        ∫ x in A,Z u x*L x ∂P := by
    have hI : Integrable (fun z=>Z u z.1*complChar B a u (ℓ u z.1) z.2) ((P.restrict A).prod (Q.restrict C)) := by
      rw [Measure.prod_restrict]
      exact (hi u).restrict
    rw [←Measure.prod_restrict,integral_prod _ hI]
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change (∫ y in C,Z u x*complChar B a u (ℓ u x) y ∂Q)=Z u x*L x
      rw [integral_const_mul,integral_mul_complChar hB a hu _ hC]
      change Z u x*Ψ (ℓ u x)=Z u x*Ψ (ℓ s x)
      congr 1
      rw [←hclock x]
      unfold Ψ
      apply integral_congr_ae
      exact ae_of_all _ fun w=>(complChar_min B a s _ w).symm
  rw [hout t hst hmin,hout s le_rfl (fun x=>by rw [←hmin x,←min_assoc,min_self])]
  rw [←setIntegral_condExp (F.le s) (hprod t) hA]
  exact setIntegral_congr_ae hA' (hEq.mono fun _ h _=>h)

end IGBlueprint.Lib.N22_1
