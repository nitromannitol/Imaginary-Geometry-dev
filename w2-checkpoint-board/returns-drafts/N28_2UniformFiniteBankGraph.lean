import IGBlueprint.Lib.N28_2UniformLocalBankGraph

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A single conull carrier for two dominated localReference observations
supports every common receiving bank chart, including charts chosen
using those very observations. Only the original full reference
marginals are completed. -/
theorem ae_uniform_finite_bank_continuation {k v : ℝ} (hk : flowing k)
    {s : Side} {w w' : Word} (hw : w.ready) (hw' : w'.ready) (hO : hCap 2≤hWin)
    {J : Measure ((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))} [IsFiniteMeasure J]
    (hJA : J.map Prod.fst≪localReference k w)
    (hJB : J.map Prod.snd≪localReference k w') :
    ∀ᵐ p∂J,∀ C : Cap,∀ A B : BankView,C.valid → A.w=w → B.w=w' →
      A.good C v s → B.good C v s →
      (∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l)) →
      MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)) →
      MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)) →
      coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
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
  have hQA : Q.map Prod.fst≪localReference k w := by
    dsimp [Q];rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact hJA.smul_left _
  have hQB : Q.map Prod.snd≪localReference k w' := by
    dsimp [Q];rw [Measure.map_smul _ measurable_snd.aemeasurable]
    exact hJB.smul_left _
  have h := ae_uniform_local_bank_continuation (v:=v) (s:=s) hk hw hw' hO hQA hQB
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin)).1 h

end IGBlueprint.Lib.N28_2
