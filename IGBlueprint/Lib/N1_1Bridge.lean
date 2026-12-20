import IGBlueprint.Lib.N1_1TestBounds

/-! For smooth cutoffs it suffices to verify the two conditional moments up to
the first downcrossing on each deterministic interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {X : Ω → ℝ → ℝ}

private theorem increment_setIntegral {N : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 N) (hc : ∀ ω, Continuous (N · ω))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ t, ‖N t ω‖ ≤ C) {u v : ℝ≥0}
    {H : Ω → ℝ≥0} (hH : IsStoppingTime 𝓕 (fun ω => (H ω : WithTop ℝ≥0)))
    (hv : ∀ ω, H ω ≤ v) {D : Set Ω}
    (hstep : ∀ f : Ω → ℝ, Measurable f → Integrable f P →
      f = (fun ω => N (H ω) ω - N u ω) → (∫ ω in D, f ω ∂P) = 0) :
    (∫ ω in D, N (H ω) ω ∂P) = ∫ ω in D, N u ω ∂P := by
  have hm : Measurable fun ω => N (H ω) ω := by
    have hh := ((adapted_min hH ha hc v).mono (𝓕.le v)).measurable
    simpa only [min_eq_right (hv _)] using hh
  have hm' := ((ha u).mono (𝓕.le u)).measurable
  have hi : Integrable (fun ω => N (H ω) ω) P :=
    Integrable.of_bound hm.aestronglyMeasurable C (hb.mono fun _ h => h _)
  have hi' : Integrable (N u) P :=
    Integrable.of_bound hm'.aestronglyMeasurable C (hb.mono fun _ h => h _)
  have hz := hstep _ (hm.sub hm') (hi.sub hi') rfl
  simp only [Pi.sub_apply] at hz
  rw [integral_sub hi.integrableOn hi'.integrableOn] at hz
  exact sub_eq_zero.mp hz

theorem cutoff_martingales (b σ x : ℝ) (n k : ℕ)
    (ha : Adapted 𝓕 (fun t ω => X ω t)) (hc : ∀ ω, Continuous (X ω))
    (ha' : Adapted 𝓕 (control X)) (hc' : ∀ ω, Continuous (control X · ω))
    (hg : ∀ᵐ ω ∂P, (∀ s, 0 ≤ X ω s) ∧ X ω 0 = x ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun s => (X ω s)⁻¹) volume 0 t)
    {ε : ℝ} (hε : 0 < ε) (hsmall : (n + 1 : ℝ) * (2 * ε) < 1) :
    let M := fun t ω => correctedTest b σ n (X ω) (cap X k t ω)
    let A := fun t ω => testClock σ n (X ω) (cap X k t ω)
    let Q := fun t ω => M t ω ^ 2 - A t ω
    (∀ u v, u ≤ v → ∀ D, MeasurableSet[𝓕 u] D →
      let τ := hittingBtwn (fun (t : ℝ≥0) ω => X ω t) (Iic ε) u v
      ∀ f : Ω → ℝ, Measurable f → Integrable f P →
        (f = (fun ω => M (τ ω) ω - M u ω) ∨ f = (fun ω => Q (τ ω) ω - Q u ω)) →
        (∫ ω in D, f ω ∂P) = 0) →
    Martingale M 𝓕 P ∧ Martingale Q 𝓕 P := by
  intro M A Q hstep
  obtain ⟨C,R,hbound⟩ := test_bounds b σ x k hc'
  have hb : ∀ᵐ ω ∂P, ∀ t, ‖M t ω‖ ≤ C ∧ ‖Q t ω‖ ≤ R :=
    hg.mono fun ω h => hbound ω h.1 h.2.1 h.2.2 n
  have hs := isStoppingTime_exitT ha' hc' (k : ℝ≥0)
  obtain ⟨hM,hA⟩ := adapted_tests ha hc n b σ
  have hmc : ∀ ω, Continuous (M · ω) := fun ω => (continuous_tests b σ n k ω (hc ω)).1
  have hac : ∀ ω, Continuous (A · ω) := fun ω => (continuous_tests b σ n k ω (hc ω)).2
  have hm : StronglyAdapted 𝓕 M := by
    have hh := adapted_min hs hM (fun ω =>
      ((((smooth_test n).continuous.comp (hc ω)).sub continuous_const).sub
        (continuous_primitive0 ((continuous_generator n b σ).comp (hc ω)))).comp
          NNReal.continuous_coe)
    simpa only [M,cap,NNReal.coe_min] using hh
  have hA' : StronglyAdapted 𝓕 A := by
    have hh := adapted_min hs hA (fun ω =>
      (continuous_primitive0 ((continuous_coefficients b σ).2.comp
        ((continuous_const (y := (n + 1 : ℝ))).mul (hc ω)))).comp NNReal.continuous_coe)
    simpa only [A,cap,NNReal.coe_min] using hh
  have hq : StronglyAdapted 𝓕 Q := fun t => ((hm t).pow 2).sub (hA' t)
  have hqc : ∀ ω, Continuous (Q · ω) := fun ω => ((hmc ω).pow 2).sub (hac ω)
  have hxc (ω) := (hc ω).comp NNReal.continuous_coe
  refine ⟨martingale_of_barrier hm hmc C (hb.mono fun _ h t => (h t).1) ha hxc hε ?_
    (fun u v huv D hD => increment_setIntegral hm hmc (C := C) (hb.mono fun _ h t => (h t).1)
      (stopping_barrier ha hxc ε u v) (v := v) (fun _ => hittingBtwn_le _)
      (fun f hf hi he => hstep u v huv D hD f hf hi (.inl he))),
    martingale_of_barrier hq hqc R (hb.mono fun _ h t => (h t).2) ha hxc hε ?_
    (fun u v huv D hD => increment_setIntegral hq hqc (C := R) (hb.mono fun _ h t => (h t).2)
      (stopping_barrier ha hxc ε u v) (v := v) (fun _ => hittingBtwn_le _)
      (fun f hf hi he => hstep u v huv D hD f hf hi (.inr he)))⟩
  · exact Eventually.of_forall fun ω _ _ huv h => (test_flat b σ n k ω (hc ω) hsmall huv h).1
  · refine Eventually.of_forall fun ω u v huv h => ?_
    obtain ⟨he,hf⟩ := test_flat b σ n k ω (hc ω) hsmall huv h
    exact congrArg₂ (fun a c => a^2 - c) he hf

end IGBlueprint.Lib.N1_1.GapCutoff
