import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N25_6GivenRelabel
import IGBlueprint.Lib.N25_6PlaneFiberCode

/-! # Node 27.5, exit light: from the fibres over the recorded past back to the whole law

A measurable event that is null in every fibre of a conditional law is null. In the fibre one may
use the property the conditional law was tested against, every almost sure property of the whole
law, and the identification of the recorded past with the conditioning value. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1

theorem exit_fibre_null {U : Window} {P : Measure (ExitPair U)} [IsFiniteMeasure P]
    {τ : PlaneRay → ℝ} (hc : ∀ᵐ x ∂P, x.1 ∈ planeCont)
    {R : ℝ × PlaneRay → Measure (ExitPair U) → Prop}
    (h : Conditional P (fun x => (τ x.1, x.1.absolute (τ x.1))) id R)
    {Q : ExitPair U → Prop} (hQ : ∀ᵐ x ∂P, Q x)
    {B : Set (ExitPair U)} (hB : MeasurableSet B)
    (hfib : ∀ (y : ℝ × PlaneRay) (L : Measure (ExitPair U)), IsProbabilityMeasure L → R y L →
      (∀ᵐ x ∂L, Q x ∧ (τ x.1, x.1.absolute (τ x.1)) = y) → L B = 0) :
    P B = 0 := by
  obtain ⟨K, hK, hR⟩ := h
  by_cases h0 : P = 0
  · simp [h0]
  haveI : Nonempty (ExitPair U) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h0 (Measure.eq_zero_of_isEmpty P)
  let F : ExitPair U → ℝ × PlaneRay := fun x => (τ x.1, x.1.absolute (τ x.1))
  obtain ⟨κ, hκ, hκK, -⟩ := N1_1.map_pair_eq_compProd hK
  have hKκ : Given P F id κ := N20_0.given_kernel_congr hK (hκK.mono fun _ h => h.symm)
  have hRκ : ∀ᵐ y ∂P.map F, R y (κ y) := by
    filter_upwards [hR, hκK] with y h e
    rw [e]
    exact h
  have hpast : ∀ x : ExitPair U, x.1 ∈ planeCont → (F x).2 ∈ planeCont := fun x hx =>
    ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),
      hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  let C := fun x : ExitPair U => N25_6.historyCode (F x)
  have hrec : N25_6.historyDecode ∘ C =ᵐ[P] F :=
    hc.mono fun x hx => N25_6.historyDecode_code (hpast x hx)
  have hCg : Given P C id (κ.comap N25_6.historyDecode N25_6.measurable_historyDecode) :=
    N25_6.given_relabel κ hKκ N25_6.measurable_historyCode N25_6.measurable_historyDecode
      (ae_of_all _ fun _ => rfl) hrec
  have h1 := ae_of_ae_map hCg.1 (N25_6.given_record_support_ae hCg)
  have h2 := ae_of_ae_map hCg.1 (N25_6.given_ae_fiber_ae hCg (hQ.and hc))
  have hzero : ∀ᵐ ω ∂P, κ (F ω) B = 0 := by
    filter_upwards [h1, h2, ae_of_ae_map hKκ.1 hRκ, hrec] with ω h1 h2 h3 h4
    have hL : κ.comap N25_6.historyDecode N25_6.measurable_historyDecode (C ω) = κ (F ω) := by
      rw [Kernel.comap_apply]
      exact congrArg κ h4
    rw [hL] at h1 h2
    refine hfib (F ω) (κ (F ω)) inferInstance h3 ?_
    filter_upwards [h1, h2] with x hx hq
    refine ⟨hq.1, ?_⟩
    change F x = F ω
    rw [← N25_6.historyDecode_code (hpast x hq.2), ← h4]
    exact congrArg N25_6.historyDecode hx
  have hrect := hKκ.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ, true_and, id_eq, setOf_mem_eq, preimage_univ, Measure.restrict_univ] at hrect
  rw [hrect]
  exact (lintegral_congr_ae hzero).trans lintegral_zero

end IGBlueprint.Lib.N27_5
