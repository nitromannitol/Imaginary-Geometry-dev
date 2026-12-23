import IGBlueprint.Lib.N46_1DiskFixed

/-! # 46.1, piece `disk_at` at a random point independent of the disk field

`disk_fixed` gives the picture at every fixed point of the half plane. The pairs `(z, c)` with a picture
form an analytic set (`N46_1DiskGood`), so by Fubini the picture exists at a random point `z` independent
of the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

attribute [-instance] IGBlueprint.curveTopology

theorem disk_at_law (K : ℝ) (hK : 8 ≤ K)
    (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → HField) (z : Ω → ℂ) (hg : Measurable g) (hz : Measurable z)
    (hlaw : P.map g = (criticalPair K).field K) (hind : IndepFun z g P) :
    ∀ᵐ x ∂P, z x ∈ H → (graphPath K (criticalPair K) (g x)).trace = closure half ∧
      ∃ L R : Curve, ChartPicture (z x) (graphPath K (criticalPair K) (g x)) L R := by
  obtain ⟨hfill, hnn, -⟩ := critical_adjacent_filling hK
  obtain ⟨f, a, b, hf⟩ := IGBlueprint.Lib.N43_3Fin.exists_strip
  have hb : Bornology.IsBounded (points dWin) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    show interior D ⊆ Metric.ball 0 1
    exact interior_subset
  obtain ⟨⟨hconc, hproj, -⟩, -⟩ := h44 K (criticalPair K) dWin a b f hK hfill hnn hb hf
  have hc : Measurable (highFill K (criticalPair K)) := hconc.1.1
  have heq := (hproj.2.2.2 hfill).1
  set F := (criticalPair K).field K with hF
  set c := highFill K (criticalPair K) with hcdef
  haveI : IsProbabilityMeasure F := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map z) := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (F.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hprod : P.map (fun x => (z x, c (g x))) = (P.map z).prod (F.map c) := by
    have hi : IndepFun z (c ∘ g) P := hind.comp measurable_id hc
    have := (indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable (hc.comp hg).aemeasurable).1 hi
    rw [← hlaw, Measure.map_map hc hg]
    exact this
  set G : Set (ℂ × Curve) := {p | p.1 ∈ H → ∃ L R, ChartPicture p.1 p.2 L R} with hG
  have hH : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hGm : NullMeasurableSet G ((P.map z).prod (F.map c)) := by
    have e : G = (Prod.fst ⁻¹' H)ᶜ ∪ {p : ℂ × Curve | ∃ L R, ChartPicture p.1 p.2 L R} := by
      ext p
      exact imp_iff_not_or
    rw [e]
    exact (measurable_fst hH).compl.nullMeasurableSet.union
      (IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ analyticSet_picture)
  have hae : ∀ᵐ p ∂(P.map z).prod (F.map c), p ∈ G := by
    obtain ⟨B, hBs, hBm, hBae⟩ := hGm.compl.exists_measurable_subset_ae_eq
    have h0 : (P.map z).prod (F.map c) B = 0 := by
      rw [Measure.prod_apply hBm]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun w => ?_)
      show F.map c (Prod.mk w ⁻¹' B) = 0
      rw [Measure.map_apply hc (measurable_prodMk_left hBm)]
      by_cases hw : w ∈ H
      · have h1 := disk_fixed K hK h434 h44 w hw
        have h2 : ∀ᵐ γ ∂F, γ ∉ c ⁻¹' (Prod.mk w ⁻¹' B) := by
          filter_upwards [h1, heq] with γ g1 ge hγ
          refine hBs hγ fun _ => ?_
          have ge' : c γ = graphPath K (criticalPair K) γ := ge
          show ∃ L R, ChartPicture w (c γ) L R
          rw [ge']
          exact ⟨_, _, g1.2⟩
        exact measure_eq_zero_iff_ae_notMem.2 h2
      · have : c ⁻¹' (Prod.mk w ⁻¹' B) = ∅ := by
          refine eq_empty_of_forall_notMem fun γ hγ => hBs hγ fun h => absurd h hw
        rw [this, measure_empty]
    rw [ae_iff]
    exact (measure_congr hBae).symm.trans h0
  have h1 : ∀ᵐ x ∂P, (z x, c (g x)) ∈ G := by
    rw [← hprod] at hae
    exact ae_of_ae_map (hz.prodMk (hc.comp hg)).aemeasurable hae
  have htr : ∀ᵐ γ ∂F, (graphPath K (criticalPair K) γ).trace = closure half ∧
      c γ = graphPath K (criticalPair K) γ := by
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    filter_upwards [disk_fixed K hK h434 h44 Complex.I hI, heq] with γ g1 ge
    exact ⟨g1.1, ge⟩
  have h2 : ∀ᵐ x ∂P, (graphPath K (criticalPair K) (g x)).trace = closure half ∧
      c (g x) = graphPath K (criticalPair K) (g x) :=
    ae_of_ae_map hg.aemeasurable (hlaw.symm ▸ htr)
  filter_upwards [h1, h2] with x x1 x2 hx
  exact ⟨x2.1, x2.2 ▸ x1 hx⟩

end IGBlueprint.Lib.N46_1
