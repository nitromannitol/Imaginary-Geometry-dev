import IGBlueprint.Lib.N27_3_StopProper
import IGBlueprint.Lib.N27_3_StopPlane

/-! Node 27.3, slit reading: the opening tests of `OwnTests` with the rational clock replaced by
the first exit from the complement of a closed set after `r₀`, truncated at `s₀`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- **`OwnTests` at a disk stop.** The code of the curve is the one of `OwnTests`. -/
theorem stop_tests {k : ℝ} (hk : flowing k) (N : Nest) (hN : N.valid) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      (∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
        ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (d : Background) (P : Measure Ω') (z : Fin 2 → ℂ)
        (θ : Fin 2 → ℝ) (h : Ω' → Fld d.U) (γ : Ω' → Fin 2 → Ray),
        OrdinaryFamily d k P z θ h γ → ∀ (i : Fin 2) (Kc : Set ℂ), IsClosed Kc →
        ∀ (r₀ s₀ : ℝ) (j : ℕ) (w : ℂ) (r x : ℝ) (T : Set (Curve × Fld N.middle.inside)),
          (∀ᵐ y ∂baseLaunch.experiment N k, y ∈ T) → ∀ᵐ ω ∂P,
            let U := around d.U (z i)
            let p := Seed.flow k 0 0
            let e := γ ω i j
            let σ := diskStop Kc r₀ s₀ (exhauster U j) e
            let o : Opening := ⟨e.lifted p.ρ σ, w, r, x⟩
            let y := o.fromExit N p σ (e, moveField U (z i) (θ i * p.σ) (h ω))
            σ < Ray.endTime U (γ ω i) j → o.usable N → o.unforced →
              baseLaunch.matchesOn N k o.model →
              MapsTo (localCoord (e.inv σ) ∘ o.f) (closure (points N.outer.inside))
                (points (exhauster U j)) →
              G y.2 = y.1 ∧ y ∈ T := by
  obtain ⟨G, hG, huniv, hcore⟩ := own_core hk hN
  refine ⟨G, hG, huniv, ?_⟩
  intro Ω' _ d P z θ h γ hfam i Kc hKc r₀ s₀ j w r x T hT
  obtain ⟨T', hT', hgood, hown₀⟩ := hcore T hT
  have hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → baseLaunch.matchesOn N k o.model → o.tested N k J → ∀ᵐ y ∂J, y ∈ T' :=
    fun o e ρ s J hρ ha hu hm ht => hown₀ o e ρ s J hρ ha hu (Or.inr hm) ht
  obtain ⟨-, hfit, hP, hlaw, hray, -⟩ := hfam
  obtain ⟨hzU, -, hcase⟩ := hray i
  dsimp only at hcase ⊢
  by_cases htop : d.U = ⊤
  · rw [if_pos htop] at hcase
    obtain ⟨e, hl, hal⟩ := hcase
    have hU : around d.U (z i) = ⊤ := by
      unfold around
      rw [if_pos htop]
    have hpl := stop_sample hk hN hT' hown (γ := fun ω => γ ω i) hl hal hKc r₀ s₀ j w r x
    rw [hU]
    filter_upwards [hpl] with ω hω
    intro hs hu hun hm hmaps
    exact hgood _ (hω hs _ rfl hu hun hm hmaps)
  · rw [if_neg htop] at hcase
    have hU : properData (around d.U (z i))
        (fun v => d.m (v + z i) + θ i * (Seed.flow k 0 0).σ) :=
      N25_1.properData_around hfit.1 hfit.2.1 htop hzU _
    have hprop := stop_proper hk hN hU hT' hown hKc r₀ s₀ j w r x
    rw [← hcase.2] at hprop
    filter_upwards [ae_of_ae_map hcase.1 hprop] with ω hω
    intro hs hu hun hm hmaps
    exact hgood _ (hω hs _ rfl hu hun hm hmaps)

end IGBlueprint.Lib.N27_3
