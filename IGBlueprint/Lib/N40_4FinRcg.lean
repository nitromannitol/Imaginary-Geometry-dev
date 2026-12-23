import IGBlueprint.Lib.N40_4FinCel
import IGBlueprint.Lib.N30_4FinOwHBank
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 40.4: a centred Green field in a random chart

`rand_green`: the residual `D` of a plane field given `F` is read through a chart `f (F x)` on a window `V`, where the chart is
a measurable function of the observation. The result is a centred Green field given `F` on the part of `V` over the domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2Fin LQGMetric

/-- The Green form through a chart onto an open and closed part of the domain. -/
theorem chart_energy {V : Window} {f : ℂ → ℂ} {A : Set ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hA : IsOpen A) (hc : IsOpen (A \ f '' points V)) {ψ : Test V} {χ : Test (⊤ : Window)} (hP : IsPush f V ψ χ)
    (hχ : tsupport (χ : ℂ → ℝ) ⊆ f '' points V) : greenCov A χ χ = greenCov (points V ∩ f ⁻¹' A) ψ ψ := by
  have ho : IsOpen (f '' points V) := N24_3Fin.isOpen_image V.isOpen hd hi
  have hb : BijOn f (points V) (f '' points V) := hi.bijOn_image
  have hrg : IsOpen (points V ∩ f ⁻¹' A) := hd.continuousOn.isOpen_inter_preimage V.isOpen hA
  let U : Window := ⟨f '' points V, ho⟩
  obtain ⟨χ', hχ', -⟩ := exists_push (U := U) (V := V) hd hi hb.mapsTo ψ
  have h1 : (χ : ℂ → ℝ) = χ' := hP.unique hd hi hχ'
  have h2 := N24_3Fin.green_push (U := U) (V := V) (g := f) hd hb hA.isClosed_compl hrg.isClosed_compl
    (fun z hz => ⟨fun h h' => h h'.2, fun h h' => h ⟨hz, h'⟩⟩) hχ' hχ'
  rw [← h1] at h2
  have hreg : points V \ (points V ∩ f ⁻¹' A)ᶜ = points V ∩ f ⁻¹' A := by
    rw [Set.sdiff_compl]; exact inter_eq_right.2 inter_subset_left
  rw [hreg] at h2
  refine Eq.trans ?_ h2
  have h3 : A \ (f '' points V \ Aᶜ) = A \ f '' points V := by
    ext z
    show z ∈ A ∧ ¬ (z ∈ f '' points V ∧ ¬ z ∉ A) ↔ z ∈ A ∧ z ∉ f '' points V
    tauto
  have hsub : f '' points V \ Aᶜ ⊆ A := fun z hz => not_not.1 hz.2
  have h0 : ∀ x ∈ A \ (f '' points V \ Aᶜ), χ x = 0 := fun x hx => by
    rw [h3] at hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hsub).symm (ho.sdiff hA.isClosed_compl) (h3 ▸ hc)
    disjoint_sdiff_right h0 h0

/-- The conditional mean of a function of the observation and a second variable. -/
theorem ce_two {Ω X C : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {D : Ω → C} (hF : AEMeasurable F P) (hD : AEMeasurable D P) {κ : Kernel X C} [IsMarkovKernel κ]
    (hj : (P.map F) ⊗ₘ κ = P.map (fun x => (F x, D x))) {g : X × C → ℂ} (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ 1) :
    P[fun x => g (F x, D x) | readSigma P F] =ᵐ[P] fun x => ∫ k, g (F x, k) ∂κ (F x) := by
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hs : StronglyMeasurable fun y => ∫ k, g (y, k) ∂κ y := hg.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hsb : ∀ y, ‖∫ k, g (y, k) ∂κ y‖ ≤ 1 := fun y =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun k => hb _)).trans (by simp)
  have hm : AEMeasurable (fun x => (F x, D x)) P := hF.prodMk hD
  refine N21_2Fin.CE.condExp hF (Integrable.of_bound (hg.comp_aemeasurable hm).aestronglyMeasurable 1 (ae_of_all _ fun x => hb _))
    hs.measurable (Integrable.of_bound (hs.measurable.comp_aemeasurable hF).aestronglyMeasurable 1 (ae_of_all _ fun x => hsb _)) ?_
  intro A hA
  have e1 : ∫ x in F ⁻¹' A, g (F x, D x) ∂P = ∫ z in A ×ˢ univ, g z ∂(P.map F) ⊗ₘ κ := by
    rw [hj, setIntegral_map (hA.prod .univ) hg.aestronglyMeasurable hm]
    congr 2
    ext x; simp
  have hgi : Integrable g ((P.map F) ⊗ₘ κ) := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hb)
  refine Eq.trans e1 ?_
  rw [Measure.setIntegral_compProd hA .univ hgi.integrableOn]
  simp only [Measure.restrict_univ]
  exact setIntegral_map hA hs.aestronglyMeasurable hF

/-- **A centred Green field in a random chart.** -/
theorem rand_green {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    {D : Ω → PlaneField} {A : Ω → Window} (hF : AEMeasurable F P) (hD : AEMeasurable D P)
    (hA : ∀ᵐ x ∂P, ZBAdmissible (A x) ∧ (points (A x)).Nonempty) (hG : GreenGiven P (readSigma P F) D (fun _ => 0) (points ∘ A))
    {V : Window} {f : X → ℂ → ℂ} (hfm : ∀ w ∈ points V, Measurable fun y => f y w)
    (hfc : ∀ᵐ y ∂P.map F, DifferentiableOn ℂ (f y) (points V) ∧ InjOn (f y) (points V))
    (hc : ∀ᵐ x ∂P, IsOpen (points (A x) \ f (F x) '' points V)) :
    AEMeasurable (fun x => pullAdd V (f (F x)) (fun _ => 0) (D x)) P ∧
      GreenGiven P (readSigma P F) (fun x => pullAdd V (f (F x)) (fun _ => 0) (D x)) (fun _ => 0)
        (fun x => points V ∩ f (F x) ⁻¹' points (A x)) := by
  classical
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  obtain ⟨κ, hκ, hj, hK⟩ := N30_4Fin.given_condF hF hD
  have hchar := N30_4Fin.fib_res (Or.inl rfl) hK (hA.mono fun x hx => ⟨le_top, hx⟩) hG
  obtain ⟨S, hS, hSa, hSc⟩ : ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ y ∂P.map F, y ∈ S) ∧
      ∀ y ∈ S, DifferentiableOn ℂ (f y) (points V) ∧ InjOn (f y) (points V) := by
    obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hfc)
    refine ⟨Nᶜ, h2.compl, measure_eq_zero_iff_ae_notMem.1 h3, fun y hy => ?_⟩
    by_contra hn
    exact hy (h1 hn)
  let f₁ : X → ℂ → ℂ := fun y => if y ∈ S then f y else id
  have hf₁ : ∀ y ∈ S, f₁ y = f y := fun y hy => ite_eq_left hy
  have hf₁' : ∀ y ∉ S, f₁ y = id := fun y hy => ite_eq_right hy
  have hf₁c : ∀ y, DifferentiableOn ℂ (f₁ y) (points V) ∧ InjOn (f₁ y) (points V) := fun y => by
    by_cases hy : y ∈ S
    · rw [hf₁ y hy]; exact hSc y hy
    · rw [hf₁' y hy]; exact ⟨differentiableOn_id, injOn_id _⟩
  have hf₁m : ∀ w ∈ points V, Measurable fun y => f₁ y w := fun w hw => by
    have he : (fun y => f₁ y w) = fun y => if y ∈ S then f y w else w := by
      funext y; by_cases hy : y ∈ S
      · rw [hf₁ y hy, ite_eq_left hy]
      · rw [hf₁' y hy, ite_eq_right hy]; rfl
    rw [he]; exact Measurable.ite hS (hfm w hw) measurable_const
  have hU (y : X) : MapsTo (f₁ y) (points V) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  have hread := N29_2.measurable_pullAdd_chartFamily (U := ⊤) f₁ (fun _ _ => 0) (fun y => (hf₁c y).1) (fun y => (hf₁c y).2) hU hf₁m
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  have hR : Measurable fun q : X × PlaneField => pullAdd V (f₁ q.1) (fun _ => 0) q.2 := hread.comp measurable_swap
  have hSx : ∀ᵐ x ∂P, F x ∈ S := ae_of_ae_map hF hSa
  have hae : (fun x => pullAdd V (f₁ (F x)) (fun _ => 0) (D x)) =ᵐ[P] fun x => pullAdd V (f (F x)) (fun _ => 0) (D x) := by
    filter_upwards [hSx] with x hx
    rw [hf₁ _ hx]
  refine ⟨(hR.comp_aemeasurable (hF.prodMk hD)).congr hae, aemeasurable_const,
    fun B hB => ⟨(fun _ => 0) ⁻¹' B, measurable_const hB, ae_of_all _ fun x => Iff.rfl⟩, fun ψ => ?_⟩
  have hm : Measurable fun q : X × PlaneField => cis (pullAdd V (f₁ q.1) (fun _ => 0) q.2 ψ) :=
    N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply ψ).comp hR)
  have h1 := ce_two hF hD hj hm fun z => (N27_1Fin.norm_cis_one _).le
  have h2 : (fun x => cis (pullAdd V (f (F x)) (fun _ => 0) (D x) ψ)) =ᵐ[P]
      fun x => cis (pullAdd V (f₁ (F x)) (fun _ => 0) (D x) ψ) := hae.symm.mono fun x hx => by
        beta_reduce at hx ⊢; rw [hx]
  refine (condExp_congr_ae h2).trans (h1.trans ?_)
  filter_upwards [hchar, hSx, hc] with x h3 h4 h5
  obtain ⟨hd, hi⟩ := hf₁c (F x)
  obtain ⟨χ, hχ, hχs⟩ := exists_push (U := ⊤) hd hi (hU _) ψ
  have e1 : ∀ k : PlaneField, pullAdd V (f₁ (F x)) (fun _ => 0) k ψ = k χ := fun k => by
    rw [hχ.apply hd hi (hU _) continuousOn_const]; simp
  simp only [e1]
  rw [h3 χ, chart_energy (A := points (A x)) hd hi (A x).isOpen (by rw [hf₁ _ h4]; exact h5) hχ (hχs.trans (image_mono ψ.tsupport_subset)), hf₁ _ h4]
  rfl

end IGBlueprint.Lib.N40_4Fin
