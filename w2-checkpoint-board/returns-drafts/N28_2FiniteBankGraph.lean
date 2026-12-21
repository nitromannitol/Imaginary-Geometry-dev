import IGBlueprint.Lib.N28_2LocalBankGraph

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Receiving-bank continuation is valid on each finite-mass
intersection of two recorded observation events. The normalization
only rescales the original law and preserves all null assertions. -/
theorem ae_finite_local_bank_continuation {k v : ℝ} (hk : flowing k) (hv : -2<v)
    {s : Side} {C : Cap} {A B : BankView} (hC : C.valid)
    (hA : A.good C v s) (hB : B.good C v s)
    (hlift : ∀ x∈Ioo C.l C.r,∃ l,
      Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l))
    (hO : hCap 2≤hWin)
    (hAO : MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)))
    (hBO : MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)))
    {J : Measure ((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))} [IsFiniteMeasure J]
    (hJA : J.map Prod.fst≪localReference k A.w)
    (hJB : J.map Prod.snd≪localReference k B.w) :
    ∀ᵐ p∂J,coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
      coordField C.inside (localCoord B.f) B.a (chi k) p.2.2 →
      BankView.agreesPast C A B p.1.1 p.2.1 := by
  by_cases h0 : J=0
  · simp [h0]
  let Q := (J univ)⁻¹ • J
  have hpos : J univ≠0 := Measure.measure_univ_ne_zero.2 h0
  have hfin : J univ≠⊤ := measure_ne_top J _
  letI : IsProbabilityMeasure Q := ⟨by
    change ((J univ)⁻¹ • J) univ=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hpos hfin]⟩
  have hQA : Q.map Prod.fst≪localReference k A.w := by
    dsimp [Q];rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact hJA.smul_left _
  have hQB : Q.map Prod.snd≪localReference k B.w := by
    dsimp [Q];rw [Measure.map_smul _ measurable_snd.aemeasurable]
    exact hJB.smul_left _
  have hgood := ae_local_bank_continuation hk hv hC hA hB hlift hO hAO hBO hQA hQB
  change ∀ᵐ p∂((J univ)⁻¹ • J),_ at hgood
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin)).1 hgood

end IGBlueprint.Lib.N28_2
