import IGBlueprint.Lib.N77_1FinMixTup

/-!
# Node 77.1: mixtures

`mixStep : MixStep`. For almost every component the equations of `cell` hold in the fibres. They are linear in the law of the pair, so
the mixture has them after integration over Borel sets of first curves (`mix_eq`), and hence in almost every fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_2Fin

variable {p : PairParameters}

/-- A law with the first conditional law has a Borel disintegration with the conditions `Laws`. -/
theorem comp_kernel {P : Measure DirectedPair} [IsProbabilityMeasure P] (h : Conditional P Prod.fst Prod.snd (pairComponents' p)) :
    ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧ Given P Prod.fst Prod.snd K ∧ ∀ᵐ x ∂P, Laws p x.1 (K x.1) := by
  obtain ⟨K,hK,hR⟩ := h
  obtain ⟨K',h1,h2,h3,h4⟩ := given_borel hK
  refine ⟨⟨K',h1⟩,⟨h2⟩,h3,?_⟩
  filter_upwards [h4,ae_of_ae_map measurable_fst.aemeasurable hR] with x h5 h6
  rw [←h5] at h6
  have := h2 x.1
  exact laws_of_comp h6

theorem ordered_ae {P : Measure DirectedPair} [IsProbabilityMeasure P] (h : Conditional P Prod.fst Prod.snd (pairComponents' p)) :
    ∀ᵐ x ∂P, Ordered x := by
  obtain ⟨K,_,hK,hL⟩ := comp_kernel h
  exact ae_of_fibre hK (ana_ordered.null _) (hL.mono fun x hx => hx.ord)

variable {T : ℕ → DirectedPair → Curve} {D : ℕ → Set DirectedPair}

/-- The measure of a set over a set of first curves. -/
theorem rect {P : Measure DirectedPair} {K : Kernel Curve Curve} [IsMarkovKernel K] [IsProbabilityMeasure P]
    (h : Given P Prod.fst Prod.snd K) {S : Set DirectedPair} (hS : MeasurableSet S) {F : Set Curve} (hF : MeasurableSet F) :
    P (Prod.fst ⁻¹' F ∩ S) = ∫⁻ x in Prod.fst ⁻¹' F, K x.1 {B | (x.1,B) ∈ S} ∂P := by
  have hP : P = P.fst ⊗ₘ K := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB,Measure.fst,setLIntegral_map hA (K.measurable_coe hB) measurable_fst]
    exact h.2.2.2.2 A B hA hB
  have hm : Measurable fun A => K A {B | (A,B) ∈ S} := Kernel.measurable_kernel_prodMk_left hS
  conv_lhs => rw [hP]
  rw [Measure.compProd_apply ((measurable_fst hF).inter hS),Measure.fst,
    lintegral_map (Kernel.measurable_kernel_prodMk_left ((measurable_fst hF).inter hS)) measurable_fst,←lintegral_indicator (measurable_fst hF)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x.1 ∈ F
  · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' F from hx)]
    congr 1; ext B; exact ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' F from hx)]
    exact measure_mono_null (fun B hB => hx hB.1) measure_empty

theorem meas_hit (hD : ∀ j, MeasurableSet (D j)) {n : ℕ} (J : Fin n → ℕ) : MeasurableSet (allHit D J) := by
  show MeasurableSet {x | ∀ i, x ∈ D (J i)}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => hD (J i)

theorem meas_tup (hT : ∀ j, Measurable (T j)) {n : ℕ} (J : Fin n → ℕ) : Measurable (tup T J) := Measurable.of_eval fun i => hT (J i)

/-- **The equations of one component**, over a set of first curves. -/
theorem comp_eq {P : Measure DirectedPair} [IsProbabilityMeasure P] (h : Conditional P Prod.fst Prod.snd (pairComponents' p))
    (hT : ∀ j, Measurable (T j)) (hD : ∀ j, MeasurableSet (D j)) (hv : ∀ᵐ x ∂P, ∀ j, trav j x = T j x ∧ (Hit j x ↔ x ∈ D j))
    {n : ℕ} {J : Fin n → ℕ} (hJ : Function.Injective J) {E : Set (Fin n → Curve)} (hE : MeasurableSet E) {F : Set Curve} (hF : MeasurableSet F) :
    P (Prod.fst ⁻¹' F ∩ (allHit D J ∩ tup T J ⁻¹' E)) = prodLaw p n E * P (Prod.fst ⁻¹' F ∩ allHit D J) := by
  obtain ⟨K,_,hK,hL⟩ := comp_kernel h
  have hm : Measurable fun x : DirectedPair => K x.1 {B | (x.1,B) ∈ allHit D J} :=
    (Kernel.measurable_kernel_prodMk_left (meas_hit hD J)).comp measurable_fst
  rw [rect hK ((meas_hit hD J).inter (meas_tup hT J hE)) hF,rect hK (meas_hit hD J) hF,←lintegral_const_mul _ hm]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hL,ae_fibre hK hv] with x h1 h2
  exact cell hT (ae_all_iff.1 h2) h1 hJ hE

/-- **One of the two conditional laws of a mixture.** -/
theorem mix_side (hp : p.good) {η : Measure ℝ} [IsProbabilityMeasure η] {Q : ℝ → Measure DirectedPair} (hQ : Measurable Q)
    (hQp : ∀ β, IsProbabilityMeasure (Q β)) (hc : ∀ β, Conditional (Q β) Prod.fst Prod.snd (pairComponents' p)) :
    Conditional (Measure.bind η Q) Prod.fst Prod.snd (pairComponents' p) ∧ ∀ᵐ x ∂Measure.bind η Q, Ordered x := by
  have : Nonempty Curve := ⟨Curve.const pole⟩
  set P := Measure.bind η Q with hPd
  have hP : IsProbabilityMeasure P := prob_bind hQ hQp
  have a3 : ∀ᵐ x ∂P, Ordered x := null_bind hQ (ana_ordered.null _) (ae_of_all _ fun β => ordered_ae (hc β))
  refine ⟨?_,a3⟩
  obtain ⟨ν,K,_,hK,hd⟩ := N29_8Plane.exists_disint P
  have gP : Given P Prod.fst Prod.snd K := N29_8Plane.given_of_disint (Z := id) measurable_id (by rw [Measure.map_id]; exact hd)
  -- the Borel versions
  choose T hT hTe using fun j => trav_aem j P
  choose D hD hDm hDe using fun j => ((ana_hit j).null P).exists_measurable_superset_ae_eq
  have b1 : ∀ᵐ x ∂P, ∀ j, trav j x = T j x ∧ (Hit j x ↔ x ∈ D j) := ae_all_iff.2 fun j => by
    filter_upwards [hTe j,hDe j] with x h1 h2
    exact ⟨h1,Iff.of_eq h2.symm⟩
  have b2 := Measure.ae_ae_of_ae_bind hQ.aemeasurable b1
  -- the equations of the mixture
  have mix_eq {n : ℕ} {J : Fin n → ℕ} (hJ : Function.Injective J) {E : Set (Fin n → Curve)} (hE : MeasurableSet E) :
      ∀ᵐ x ∂P, K x.1 {B | (x.1,B) ∈ allHit D J ∧ tup T J (x.1,B) ∈ E} = prodLaw p n E * K x.1 {B | (x.1,B) ∈ allHit D J} := by
    have m1 := (meas_hit hDm J).inter (meas_tup hT J hE)
    have m2 := meas_hit hDm J
    have f1 : Measurable fun A => K A {B | (A,B) ∈ allHit D J ∩ tup T J ⁻¹' E} := Kernel.measurable_kernel_prodMk_left m1
    have f2 : Measurable fun A => prodLaw p n E * K A {B | (A,B) ∈ allHit D J} := (Kernel.measurable_kernel_prodMk_left m2).const_mul _
    have f3 : Measurable fun x : DirectedPair => K x.1 {B | (x.1,B) ∈ allHit D J} := (Kernel.measurable_kernel_prodMk_left m2).comp measurable_fst
    have h1 : ∀ᵐ A ∂P.map Prod.fst, K A {B | (A,B) ∈ allHit D J ∩ tup T J ⁻¹' E} = prodLaw p n E * K A {B | (A,B) ∈ allHit D J} := by
      have : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hP
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite f1 f2 fun F hF _ => ?_
      have f4 : Measurable fun β => Q β (Prod.fst ⁻¹' F ∩ allHit D J) := (Measure.measurable_coe ((measurable_fst hF).inter m2)).comp hQ
      rw [setLIntegral_map hF f1 measurable_fst,setLIntegral_map hF f2 measurable_fst,←rect gP m1 hF,
        lintegral_const_mul _ f3,←rect gP m2 hF,hPd,
        Measure.bind_apply ((measurable_fst hF).inter m1) hQ.aemeasurable,Measure.bind_apply ((measurable_fst hF).inter m2) hQ.aemeasurable,
        ←lintegral_const_mul _ f4]
      refine lintegral_congr_ae ?_
      filter_upwards [b2] with β hβ
      have := hQp β
      exact comp_eq (hc β) hT hDm hβ hJ hE hF
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- the conditions of the fibres
  choose C hC hpi hgen using fun n : ℕ => N47_2FinLaw.exists_tests (Fin n → Curve)
  have b3 : ∀ᵐ x ∂P, ∀ (n : ℕ) (J : Fin n → ℕ), Function.Injective J → ∀ q, K x.1 {B | (x.1,B) ∈ allHit D J ∧ tup T J (x.1,B) ∈ C n q} =
      prodLaw p n (C n q) * K x.1 {B | (x.1,B) ∈ allHit D J} := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun J => ?_
    by_cases hJ : Function.Injective J
    · exact (ae_all_iff.2 fun q => mix_eq hJ (hC n q)).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hJ
  have hprob : IsProbabilityMeasure (chordal p.q p.word) := StageLaw.isProbabilityMeasure_chordal (good_nums hp).1 (N3_2.ordered_adj _ _)
  have b4 : ∀ᵐ x ∂P, pairComponents' p x.1 (K x.1) := by
    filter_upwards [b3,ae_fibre gP b1,ae_fibre gP a3] with x h1 h2 h3
    exact comp_of_laws (laws_of_tests hT (ae_all_iff.1 h2) h3 hC hpi hgen hprob h1)
  exact ⟨K,gP,N26_1Fin.ae_push (N24_2Fin.stdAe_std P) measurable_fst.aemeasurable (q := fun A => pairComponents' p A (K A)) b4⟩

theorem swap_good (hp : p.good) : p.swap.good := by
  obtain ⟨h1,h2,h3⟩ := hp
  exact ⟨h1,by show 0 < p.r-p.d; linarith,by show p.r-p.d < p.r; linarith⟩

/-- **Step (B) for mixtures.** -/
theorem mixStep : MixStep := by
  intro p hg Q hQ hp η hη
  obtain ⟨h1,h2⟩ := mix_side hg (η := η) hQ (fun β => (hp β).1) (fun β => (hp β).2.2.1)
  have hs : (Measure.bind η Q).map Prod.swap = Measure.bind η fun β => (Q β).map Prod.swap := by
    ext s hs
    have hm : Measurable fun β => (Q β).map (Prod.swap : DirectedPair → DirectedPair) := (Measure.measurable_map _ measurable_swap).comp hQ
    rw [Measure.map_apply measurable_swap hs,Measure.bind_apply (measurable_swap hs) hQ.aemeasurable,Measure.bind_apply hs hm.aemeasurable]
    exact lintegral_congr fun β => (Measure.map_apply measurable_swap hs).symm
  have h3 := (mix_side (swap_good hg) (η := η) (Q := fun β => (Q β).map (Prod.swap : DirectedPair → DirectedPair))
    ((Measure.measurable_map _ measurable_swap).comp hQ) (fun β => by
      have := (hp β).1; exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance)
    (fun β => cond_map (hp β).2.2.2)).1
  rw [←hs] at h3
  refine ⟨prob_bind hQ fun β => (hp β).1,h2.mono fun x hx => ?_,h1,cond_swap h3⟩
  obtain ⟨a,b,h⟩ := (ordered_iff x).1 hx
  exact ⟨proper_of_lift h.1,proper_of_lift h.2.1⟩

end IGBlueprint.Lib.N77_1Fin
