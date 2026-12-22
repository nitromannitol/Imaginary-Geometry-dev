import IGBlueprint.Lib.N4_1ImageCont
import IGBlueprint.Lib.N4_1ImageUniq

/-!
# Node 4.1, fact 3: the law of the image

`main : N4_1Parts.ImageLaw`. The image driver of an evolution of the word of `A` is, under an
equivalent law, an evolution of the word of `B` up to the end, continued after it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

section Stops

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {s : Ω → ℝ≥0 → ℝ≥0}
  {f : Ω → ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → Ω → ℝ} {E : Set Ω}

/-- **The clock carries the stops.** -/
theorem Fam.stops (H : Fam q N A B l r K P 𝓗 X Y σ s f β E) {Q : Measure Ω}
    (hQ : MathFin.IsEquivProbMeasure P Q) (hτ : ∀ u, IsStoppingTime 𝓗 (invClock (clk s σ) u))
    (hmono : ∀ u v, u ≤ v → ∀ ω, invClock (clk s σ) u ω ≤ invClock (clk s σ) v ω)
    {T T' : Ω → ℝ≥0} (hT : Measurable T) (hT' : Measurable T')
    (h : ∀ᵐ ω ∂P, T ω ≤ σ ω ∧ T' ω = s ω (T ω)) :
    IsStoppingTime 𝓗 (fun ω => (T ω : WithTop ℝ≥0)) ↔
      IsStoppingTime (timeChangeFilt 𝓗 hτ hmono) fun ω => (T' ω : WithTop ℝ≥0) := by
  have hC := H.clock
  have h0 : ∀ D, MeasurableSet D → Q D = 0 → MeasurableSet[timeChangeFilt 𝓗 hτ hmono 0] D :=
    fun D hD h => hC.null_tc hτ hmono (H.null D hD (hQ.ac' h)) 0
  have he : ∀ᵐ ω ∂Q, (clk s σ ω (T ω)).toNNReal = T' ω := by
    filter_upwards [hQ.ac.ae_le h] with ω ⟨h1, h2⟩
    rw [clk, min_eq_left h1, sub_self, add_zero, Real.toNNReal_coe, h2]
  have hm : Measurable fun ω => (clk s σ ω (T ω)).toNNReal :=
    (measurable_eval (Y := fun t ω => clk s σ ω t) hC.cont
      (fun t => (hC.meas t).mono (𝓗.le t) le_rfl) hT).real_toNNReal
  rw [hC.stop_tc hτ hmono]
  exact ⟨stop_congr h0 hT' he, stop_congr h0 hm (he.mono fun _ h => h.symm)⟩

end Stops

/-- **Fact 3 of node 4.1: the image driver is an evolution of the word of `B` under an equivalent
law.** -/
theorem main : IGBlueprint.Lib.N4_1Parts.ImageLaw := by
  intro q N A B l r K hq hN hA hB hAB hlr hin Ω mΩ P F X β σ Y s f hX hF
  obtain ⟨X', Y', σ', s', f', β', E, H, hE⟩ := exists_fam hq hN hA hB hAB hlr hX hF
  obtain ⟨T₁, hT₁, hT₁0, hT₁σ⟩ := exists_inner_stop hq hN hA hX hF.at_stop
  have hEP : ∀ᵐ ω ∂P, ω ∈ E := ae_iff.2 H.Ep
  have hT₁σ' : ∀ᵐ ω ∂P, T₁ ω < σ' ω := by
    filter_upwards [hT₁σ, hEP] with ω h1 hω
    rwa [(hE ω hω).2.2.1]
  obtain ⟨Q, hQ, hτ, hmono, γ, hγ, hγc, hγe⟩ := H.tilt
  obtain ⟨Z, hZg, hZW, hZη, hZ⟩ := H.continue_ hB.1.1 hQ hγ hγc hγe hT₁ hT₁0 hT₁σ'
  have hpick : ∀ᵐ ω ∂Q, StopAt N A (X' ω) (σ' ω) ∧
      ∃ T₀, Pick q N A B l r K (X' ω) (Y' ω) (σ' ω) (s' ω) (f' ω) (β' · ω) (Z ω) (γ · ω) T₀ := by
    filter_upwards [hQ.ac.ae_le hEP, hQ.ac.ae_le hF.image, hQ.ac.ae_le hF.at_stop, hZg.reg,
      hZg.evol.2.2.2.2.2, hZ] with ω hω himg hst hreg hp ⟨T₀, h1, h2, h3⟩
    obtain ⟨e1, e2, e3, e4, -⟩ := hE ω hω
    refine ⟨by rw [e1, e3]; exact hst, T₀, ?_⟩
    exact
      { smp := H.smp ω hω
        S0 := H.pos ω hω
        bg := by rw [e2]; exact himg.2.2
        bl := by rw [e2, e3, e4]; exact himg.1
        eq := hγe ω hω
        zg := hreg.2
        zW := hZW ω
        zη := hZη ω
        pz := hp
        T0 := h1
        Tl := h2
        ag := h3 }
  refine ⟨Q, timeChangeFilt _ hτ hmono, Z, γ, hQ.ac, hQ.ac', hZg, ?_, ?_, fun T T' hT hT' h => ?_⟩
  · filter_upwards [hpick, hQ.ac.ae_le hEP] with ω ⟨hst, T₀, hp⟩ hω
    obtain ⟨-, -, e3, e4, -⟩ := hE ω hω
    rw [← e3, ← e4]
    exact hp.stopAt hst
  · filter_upwards [hpick, hQ.ac.ae_le hEP] with ω ⟨_, T₀, hp⟩ hω
    obtain ⟨e1, -, e3, e4, e5⟩ := hE ω hω
    rw [← e1, ← e3, ← e4, ← e5]
    exact hp.chart
  · unfold Stops
    rw [H.clock.aug_tc hτ hmono fun D hD h0 => H.null D hD (hQ.ac' h0)]
    refine H.stops hQ hτ hmono hT hT' ?_
    filter_upwards [h, hEP] with ω h1 hω
    obtain ⟨-, -, e3, e4, -⟩ := hE ω hω
    rw [e3, e4]
    exact h1

end IGBlueprint.Lib.N4_1Image
