import IGBlueprint.Lib.N78_1FinEvt

/-!
# Drawing a variable again from what is kept of it

`x` has law `P`, `O x` is kept, `Λ = condDistrib id O P` is the law of `x` given `O x`. If an event `T`, a reading `R` and the kernel `κ` do not change when `x` is
replaced by a point with the same `O`, then in every integral over `T` the point `x` may be replaced by a new one with law `Λ (O x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Muf

variable {X Y Γ V : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Γ]
  [MeasurableSpace V] {P : Measure X} [IsProbabilityMeasure P] {O : X → Y}

/-- The new point keeps `O`, and is good. -/
theorem redraw_same (hO : AEMeasurable O P) {G : Set X} (hG : ∀ᵐ x ∂P, x ∈ G) :
    ∀ᵐ o ∂P.map O, ∀ᵐ y ∂condDistrib id O P o, O y = o ∧ y ∈ G := by
  have hOid : AEMeasurable (fun x => (O x, id x)) P := hO.prodMk aemeasurable_id
  have a := E3.ae_map_code P (fun x => (O x, id x)) hOid id measurable_id (fun z : Y × X => O z.2 = z.1 ∧ z.2 ∈ G) (hG.mono fun x hx => ⟨rfl, hx⟩)
  rw [← compProd_map_condDistrib hO aemeasurable_id] at a
  exact Measure.ae_ae_of_ae_compProd a

/-- On the diagonal, one point and two points with the same `O` give the same. -/
theorem redraw_diag (hO : AEMeasurable O P) {F : X × X → ℝ≥0∞} (hF : Measurable F) {G : Set X} (hG : ∀ᵐ x ∂P, x ∈ G)
    (twin : ∀ x ∈ G, ∀ y ∈ G, O x = O y → ∀ z, F (x, z) = F (y, z)) :
    ∫⁻ x, F (x, x) ∂P = ∫⁻ x, ∫⁻ y, F (x, y) ∂condDistrib id O P (O x) ∂P := by
  set Λ := condDistrib id O P with hΛ
  have hOid : AEMeasurable (fun x => (O x, id x)) P := hO.prodMk aemeasurable_id
  have hd : (P.map O) ⊗ₘ Λ = P.map fun x => (O x, id x) := compProd_map_condDistrib hO aemeasurable_id
  have hin : Measurable fun w : Y × X => ∫⁻ y, F (w.2, y) ∂Λ w.1 :=
    (hF.comp (measurable_fst.snd.prodMk measurable_snd)).lintegral_kernel_prod_right' (κ := Λ.comap Prod.fst measurable_fst)
  have hdg : Measurable fun w : Y × X => F (w.2, w.2) := hF.comp (measurable_snd.prodMk measurable_snd)
  have h1 : ∫⁻ x, F (x, x) ∂P = ∫⁻ o, ∫⁻ x, F (x, x) ∂Λ o ∂P.map O := by
    have a := lintegral_map' hdg.aemeasurable hOid
    rw [← hd, Measure.lintegral_compProd hdg] at a
    exact a.symm
  have h2 : ∫⁻ x, ∫⁻ y, F (x, y) ∂Λ (O x) ∂P = ∫⁻ o, ∫⁻ x, ∫⁻ y, F (x, y) ∂Λ o ∂Λ o ∂P.map O := by
    have a := lintegral_map' hin.aemeasurable hOid
    rw [← hd, Measure.lintegral_compProd hin] at a
    exact a.symm
  rw [h1, h2]
  refine lintegral_congr_ae ((redraw_same hO hG).mono fun o ho => ?_)
  show ∫⁻ y, F (y, y) ∂Λ o = ∫⁻ x, ∫⁻ y, F (x, y) ∂Λ o ∂Λ o
  have h3 : ∀ᵐ x ∂Λ o, ∫⁻ y, F (x, y) ∂Λ o = ∫⁻ y, F (y, y) ∂Λ o := ho.mono fun x hx =>
    lintegral_congr_ae (ho.mono fun y hy => twin x hx.2 y hy.2 (hx.1.trans hy.1.symm) y)
  rw [lintegral_congr_ae h3, lintegral_const, measure_univ, mul_one]

/-- **Drawing again.** -/
theorem redraw_lintegral {κ : Kernel X Γ} [IsMarkovKernel κ] (hO : AEMeasurable O P) {G : Set X} (hG : ∀ᵐ x ∂P, x ∈ G) {T : Set (X × Γ)}
    (hT : NullMeasurableSet T (P ⊗ₘ κ)) {R : X × Γ → V} (hR : AEMeasurable R ((P ⊗ₘ κ).restrict T))
    (twin : ∀ x ∈ G, ∀ y ∈ G, O x = O y → ∀ γ, (x, γ) ∈ T → (y, γ) ∈ T ∧ R (y, γ) = R (x, γ) ∧ κ y = κ x)
    {Ψ : V × X → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ q in T, Ψ (R q, q.1) ∂(P ⊗ₘ κ) = ∫⁻ q in T, ∫⁻ y, Ψ (R q, y) ∂condDistrib id O P (O q.1) ∂(P ⊗ₘ κ) := by
  set Λ := condDistrib id O P with hΛ
  set Pk := P ⊗ₘ κ with hPk
  obtain ⟨T0, -, hT0, hTe⟩ := hT.exists_measurable_superset_ae_eq
  set R0 := hR.mk R with hR0
  set O0 := hO.mk O with hO0
  set F : (X × Γ) × X → ℝ≥0∞ := fun z => T.indicator (fun q => Ψ (R q, z.2)) z.1 with hF
  set F0 : (X × Γ) × X → ℝ≥0∞ := fun z => T0.indicator (fun q => Ψ (R0 q, z.2)) z.1 with hF0
  have fin : ∀ q ∈ T, ∀ y, F (q, y) = Ψ (R q, y) := fun q hq y => indicator_of_mem (f := fun q => Ψ (R q, y)) hq
  have fout : ∀ q ∉ T, ∀ y, F (q, y) = 0 := fun q hq y => indicator_of_notMem (f := fun q => Ψ (R q, y)) hq
  have hF0m : Measurable F0 := by
    have e : F0 = (Prod.fst ⁻¹' T0).indicator fun z : (X × Γ) × X => Ψ (R0 z.1, z.2) := by
      funext z
      by_cases hz : z.1 ∈ T0
      · rw [hF0, indicator_of_mem (show z ∈ Prod.fst ⁻¹' T0 from hz)]; exact indicator_of_mem hz _
      · rw [hF0, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' T0 from hz)]; exact indicator_of_notMem hz _
    rw [e]
    exact (hΨ.comp ((hR.measurable_mk.comp measurable_fst).prodMk measurable_snd)).indicator (measurable_fst hT0)
  have hRe : ∀ᵐ q ∂Pk, q ∈ T → R q = R0 q := (ae_restrict_iff'₀ hT).1 hR.ae_eq_mk
  have hFF : ∀ᵐ q ∂Pk, ∀ y, F (q, y) = F0 (q, y) := by
    filter_upwards [hRe, hTe] with q h1 h2 y
    have h3 : (q ∈ T0) = (q ∈ T) := h2
    by_cases hq : q ∈ T
    · rw [hF, hF0]
      show T.indicator (fun q => Ψ (R q, y)) q = T0.indicator (fun q => Ψ (R0 q, y)) q
      rw [indicator_of_mem hq, indicator_of_mem (h3 ▸ hq), h1 hq]
    · show T.indicator (fun q => Ψ (R q, y)) q = T0.indicator (fun q => Ψ (R0 q, y)) q
      rw [indicator_of_notMem hq, indicator_of_notMem (h3 ▸ hq)]
  set V0 : X × X → ℝ≥0∞ := fun z => ∫⁻ γ, F0 ((z.1, γ), z.2) ∂κ z.1 with hV0
  have hV0m : Measurable V0 := by
    have h1 : Measurable fun w : (X × X) × Γ => F0 ((w.1.1, w.2), w.1.2) :=
      hF0m.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    exact h1.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  have hOae : ∀ᵐ q ∂Pk, O q.1 = O0 q.1 := by
    have h1 : ∀ᵐ x ∂Pk.map Prod.fst, O x = O0 x := by
      rw [show Pk.map Prod.fst = P from Measure.fst_compProd P κ]; exact hO.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hL : ∫⁻ q in T, Ψ (R q, q.1) ∂Pk = ∫⁻ x, V0 (x, x) ∂P := by
    rw [← lintegral_indicator₀ hT]
    have h1 : ∫⁻ q, T.indicator (fun q => Ψ (R q, q.1)) q ∂Pk = ∫⁻ q, F0 (q, q.1) ∂Pk := by
      refine lintegral_congr_ae (hFF.mono fun q hq => ?_)
      show T.indicator (fun q => Ψ (R q, q.1)) q = F0 (q, q.1)
      rw [← hq q.1]
      by_cases hqT : q ∈ T
      · rw [indicator_of_mem hqT, fin q hqT]
      · rw [indicator_of_notMem hqT, fout q hqT]
    rw [h1]
    exact Measure.lintegral_compProd (f := fun q : X × Γ => F0 (q, q.1)) (hF0m.comp (measurable_id.prodMk measurable_fst))
  have hRR : ∫⁻ q in T, ∫⁻ y, Ψ (R q, y) ∂Λ (O q.1) ∂Pk = ∫⁻ x, ∫⁻ y, V0 (x, y) ∂Λ (O x) ∂P := by
    rw [← lintegral_indicator₀ hT]
    have hOq : Measurable fun q : X × Γ => O0 q.1 := hO.measurable_mk.comp measurable_fst
    have hm : Measurable fun q : X × Γ => ∫⁻ y, F0 (q, y) ∂Λ (O0 q.1) :=
      hF0m.lintegral_kernel_prod_right' (κ := Λ.comap (fun q : X × Γ => O0 q.1) hOq)
    have h1 : ∫⁻ q, T.indicator (fun q => ∫⁻ y, Ψ (R q, y) ∂Λ (O q.1)) q ∂Pk = ∫⁻ q, ∫⁻ y, F0 (q, y) ∂Λ (O0 q.1) ∂Pk := by
      refine lintegral_congr_ae ?_
      filter_upwards [hFF, hOae] with q hq hq'
      show T.indicator (fun q => ∫⁻ y, Ψ (R q, y) ∂Λ (O q.1)) q = ∫⁻ y, F0 (q, y) ∂Λ (O0 q.1)
      simp only [← hq, ← hq']
      by_cases hqT : q ∈ T
      · rw [indicator_of_mem hqT]
        exact lintegral_congr fun y => (fin q hqT _).symm
      · rw [indicator_of_notMem hqT]
        exact (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => fout q hqT _)).symm
    rw [h1, Measure.lintegral_compProd hm]
    refine lintegral_congr_ae (hO.ae_eq_mk.mono fun x hx => ?_)
    show ∫⁻ γ, ∫⁻ y, F0 ((x, γ), y) ∂Λ (O0 x) ∂κ x = ∫⁻ y, V0 (x, y) ∂Λ (O x)
    rw [hx]
    exact lintegral_lintegral_swap (hF0m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  rw [hL, hRR]
  have hgood : ∀ᵐ x ∂P, x ∈ {x | x ∈ G ∧ ∀ᵐ γ ∂κ x, ∀ y, F ((x, γ), y) = F0 ((x, γ), y)} := by
    filter_upwards [hG, Measure.ae_ae_of_ae_compProd hFF] with x a b using ⟨a, b⟩
  refine redraw_diag hO hV0m hgood ?_
  rintro x ⟨a1, a2⟩ y ⟨b1, b2⟩ e z
  show ∫⁻ γ, F0 ((x, γ), z) ∂κ x = ∫⁻ γ, F0 ((y, γ), z) ∂κ y
  rw [lintegral_congr_ae (a2.mono fun γ hγ => (hγ z).symm), lintegral_congr_ae (b2.mono fun γ hγ => (hγ z).symm)]
  by_cases hex : ∃ γ, (x, γ) ∈ T ∨ (y, γ) ∈ T
  · have hκ : κ y = κ x := by
      obtain ⟨γ, hγ | hγ⟩ := hex
      · exact (twin x a1 y b1 e γ hγ).2.2
      · exact (twin y b1 x a1 e.symm γ hγ).2.2.symm
    rw [hκ]
    refine lintegral_congr fun γ => ?_
    by_cases hγ : (x, γ) ∈ T
    · obtain ⟨c1, c2, -⟩ := twin x a1 y b1 e γ hγ
      rw [fin _ hγ, fin _ c1, c2]
    · have : (y, γ) ∉ T := fun h => hγ (twin y b1 x a1 e.symm γ h).1
      rw [fout _ hγ, fout _ this]
  · push Not at hex
    rw [lintegral_congr fun γ => fout _ (hex γ).1 z, lintegral_congr fun γ => fout _ (hex γ).2 z, lintegral_zero, lintegral_zero]

end IGBlueprint.Lib.N78_Muf
