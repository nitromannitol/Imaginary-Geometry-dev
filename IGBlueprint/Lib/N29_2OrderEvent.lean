import IGBlueprint.Lib.N29_2C
import IGBlueprint.Lib.N29_1SideEvent

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open N29_1

private theorem above_iff_rational {f g : ℝ → ℂ} (hf : ProperLine f) (hg : Continuous g) :
    Above f g ↔ ∀ q : ℚ, g q ∉ downSet f := by
  constructor
  · exact fun h q hq => Set.disjoint_left.1 hf.disjoint_closure_up hq (h (mem_range_self _))
  · intro h _ hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
    have hn : g t ∉ downSet f := by
      intro ht
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hD.preimage hg) ⟨t, ht⟩
      exact h q hq
    by_cases hm : g t ∈ range f
    · exact (hf.subset_closure_sides hm).1
    · have hs : g t ∈ upSet f ∪ downSet f := by rwa [hcov]
      exact subset_closure (hs.resolve_right hn)

private theorem exists_measurableSet_above {Ω : Type} [MeasurableSpace Ω]
    {f g : Ω → ℝ → ℂ} (hf : ∀ q : ℚ, Measurable fun ω => f ω q)
    (hg : ∀ q : ℚ, Measurable fun ω => g ω q) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → Continuous (g ω) →
      (ω ∈ E ↔ Above (f ω) (g ω)) := by
  choose E hE he using fun q : ℚ => exists_measurableSet_mem_downSet hf (hg q)
  refine ⟨⋂ q, (E q)ᶜ, MeasurableSet.iInter fun q => (hE q).compl, fun ω hfω hgω => ?_⟩
  simp only [mem_iInter, mem_compl_iff, above_iff_rational hfω hgω]
  exact forall_congr' fun q => not_congr (he q ω hfω)

/-- A Borel strict-order test for two jointly observed log lines, correct on the proper pairs. -/
theorem exists_measurableSet_lt_of_rational_evals {Ω : Type} [MeasurableSpace Ω]
    {f g : Ω → ℝ → ℂ} (hf : ∀ q : ℚ, Measurable fun ω => f ω q)
    (hg : ∀ q : ℚ, Measurable fun ω => g ω q) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → ProperLine (g ω) →
      (ω ∈ E ↔ Lt (f ω) (g ω)) := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_above hf hg
  obtain ⟨A, hA, ha⟩ := exists_measurableSet_above hg hf
  refine ⟨E \ A, hE.diff hA, fun ω hfω hgω => ?_⟩
  simp only [mem_diff, he ω hfω hgω.cont, ha ω hgω hfω.cont, Lt]
  refine and_congr_right fun h => ⟨fun hn hr => hn ?_, fun hn hg' => hn (Above.range_eq hfω hgω h hg')⟩
  unfold Above
  rw [hr]
  exact fun z hz => (hgω.subset_closure_sides hz).1

/-- The increasing differences form a Borel set whenever the real-angle family has jointly
measurable rational evaluations and is proper almost surely at each fixed angle. -/
theorem measurableSet_incSet_of_joint_evals {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L : ℝ → Ω → ℝ → ℂ)
    (hm : ∀ q : ℚ, Measurable fun x : ℝ × Ω => L x.1 x.2 q)
    (hprop : ∀ d, ∀ᵐ ω ∂P, ProperLine (L d ω)) : MeasurableSet (incSet L P) := by
  have h0 (q : ℚ) : Measurable fun x : ℝ × Ω => L 0 x.2 q :=
    (hm q).comp (measurable_const.prodMk measurable_snd)
  obtain ⟨E, hE, he⟩ := exists_measurableSet_lt_of_rational_evals h0 hm
  have hEq : incSet L P = {d | P (Prod.mk d ⁻¹' E) = 1} := by
    ext d
    have h : ∀ᵐ ω ∂P, (d, ω) ∈ E ↔ Lt (L 0 ω) (L d ω) := by
      filter_upwards [hprop 0, hprop d] with ω h₀ h₁ using he (d, ω) h₀ h₁
    change (∀ᵐ ω ∂P, Lt (L 0 ω) (L d ω)) ↔ P (Prod.mk d ⁻¹' E) = 1
    exact (Filter.eventually_congr h).symm.trans (mem_ae_iff_prob_eq_one (measurable_prodMk_left hE))
  rw [hEq]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hE) measurable_const

end IGBlueprint.Lib.N29_2
