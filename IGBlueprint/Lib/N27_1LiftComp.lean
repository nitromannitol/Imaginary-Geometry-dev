import IGBlueprint.Lib.N27_1ForcePersist

/-! Node 27.1 (board draft, igc-c2): **the arg chain rule for lifts.**

The term identity of (G2-id) (G2Reduce) is the χ·arg chain rule for the composed chart
`c.g ∘ unzip t`. In Lib the chain rule for lifts is `N14_1.lift_comp_on`. That module reaches
`S27Arrival` through other owners' helpers, so it cannot be imported here (DIGEST, I-c). This draft
proves the same statement independently, from the definitions `Lift` and `ArgOf`:
`lift_comp : Lift U f a → Lift D g b → Lift D (f ∘ g) (a ∘ g + b)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace LiftComp

/-- **Lifts of argument derivatives compose additively.** -/
theorem lift_comp {D U : Set ℂ} (hD : IsOpen D) (hU : IsOpen U) {f g : ℂ → ℂ} {a b : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g D) (hm : MapsTo g D U)
    (ha : Lift U f a) (hb : Lift D g b) : Lift D (f ∘ g) (fun z => a (g z) + b z) := by
  refine ⟨(ha.1.comp hg.continuousOn hm).add hb.1, ?_⟩
  intro z hz
  have hd : HasDerivAt (f ∘ g) (deriv f (g z) * deriv g z) z :=
    ((hf (g z) (hm hz)).differentiableAt (hU.mem_nhds (hm hz))).hasDerivAt.comp z
      ((hg z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
  rw [hd.deriv]
  obtain ⟨hfa, hea⟩ := ha.2 (g z) (hm hz)
  obtain ⟨hgb, heb⟩ := hb.2 z hz
  refine ⟨mul_ne_zero hfa hgb, ?_⟩
  rw [norm_mul, ForcePersist.cis_add]
  conv_lhs => rw [hea, heb]
  push_cast
  ring

/-- **Two lifts of the same argument derivative differ by a constant** on a preconnected set
(a multiple of `2π`, by continuity and discreteness). -/
theorem lift_sub_const {V : Set ℂ} (hV : IsPreconnected V) {F : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ}
    (h₁ : Lift V F a₁) (h₂ : Lift V F a₂) {z₀ z : ℂ} (hz₀ : z₀ ∈ V) (hz : z ∈ V) :
    a₁ z - a₂ z = a₁ z₀ - a₂ z₀ := by
  set d : ℂ → ℝ := fun w => (a₁ w - a₂ w) / (2 * Real.pi) with hd
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hdc : ContinuousOn d V := (h₁.1.sub h₂.1).div_const _
  have hint : MapsTo d V (range ((↑) : ℤ → ℝ)) := by
    intro w hw
    obtain ⟨hne, e1⟩ := h₁.2 w hw
    obtain ⟨-, e2⟩ := h₂.2 w hw
    have hn : ((‖deriv F w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hne)
    have hc : cis (a₁ w) = cis (a₂ w) := mul_left_cancel₀ hn (e1.symm.trans e2)
    have h1 : cis (a₁ w - a₂ w) = 1 := by
      rw [ForcePersist.cis_sub, hc]
      exact div_self (Complex.exp_ne_zero _)
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨n, ?_⟩
    have hc' : ((a₁ w - a₂ w : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn']
      push_cast
      ring
    have h' : a₁ w - a₂ w = n * (2 * Real.pi) := by exact_mod_cast hc'
    show (n : ℝ) = (a₁ w - a₂ w) / (2 * Real.pi)
    rw [h', mul_div_cancel_right₀ _ hπ]
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.toIsEmbedding.toIsInducing.isDiscrete_range
  have h := hV.constant_of_mapsTo hdisc hdc hint hz hz₀
  simp only [hd] at h
  exact (div_left_inj' hπ).1 h

end LiftComp

end IGBlueprint.Lib.N27_1
