import IGBlueprint.Lib.PrintedP4CleanZeros

/-!
# Two lines from the singular point: the rule at every common point

`conic_zeros_rule_every`: two lines of one field with a singularity, both started at the singular point.
At every common point the contact rule holds between the second line and the turn of the first line whose
logarithm meets it there. That the two lines stay together once one of them runs along the other is
`theorem_1_9_cone_stretches`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.PrintedIV.Domain IGBlueprint.PrintedP8d

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The contact rule at every common point of two lines from the singular point** `0` of one field, with
angles `θ₁` and `θ₂`: for some number `m` of turns the rule holds, in both orders, between the first line
with its logarithm turned `m` times and the second line. -/
theorem conic_zeros_rule_every (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) [IsProbabilityMeasure P] (h : Ω → Fld b.U) (hl : HasLawOn P h b.law)
    (θ₁ θ₂ : ℝ) (γ₁ γ₂ : Ω → Ray)
    (hr₁ : RaySample b p P 0 θ₁ h γ₁) (hr₂ : RaySample b p P 0 θ₂ h γ₂) :
    ∀ᵐ x ∂P, ∀ s ∈ (Passage.fromRay b.U 0 (γ₁ x) p θ₁ 0).I,
      ∀ t ∈ (Passage.fromRay b.U 0 (γ₂ x) p θ₂ 0).I,
        (Passage.fromRay b.U 0 (γ₁ x) p θ₁ 0).pos s = (Passage.fromRay b.U 0 (γ₂ x) p θ₂ 0).pos t →
          ∃ m : ℤ, deck m (Ray.logPath (around b.U 0) (γ₁ x) s) = Ray.logPath (around b.U 0) (γ₂ x) t ∧
            Meet p.q (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) (Passage.fromRay b.U 0 (γ₂ x) p θ₂ 0) s t ∧
            Meet p.q (Passage.fromRay b.U 0 (γ₂ x) p θ₂ 0) (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) t s := by
  have fine₁ := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr₁
  have fine₂ := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp hk hb hr₂
  filter_upwards [fine₁, fine₂,
    IGBlueprint.Lib.P11Bounce.two_lines_rule_log hp hk hb hl θ₁ θ₂ γ₁ γ₂ hr₁ hr₂] with x f g rule
  have pA : ∀ m : ℤ, IsPath (Passage.fromRay b.U 0 (γ₁ x) p θ₁ m) := fun m => f.isPath
  have pB : IsPath (Passage.fromRay b.U 0 (γ₂ x) p θ₂ 0) := g.isPath
  intro s hs t ht he
  have h1 : Complex.exp (Ray.logPath (around b.U 0) (γ₂ x) t) =
      Complex.exp (Ray.logPath (around b.U 0) (γ₁ x) s) := by
    have h2 : Complex.exp (deck 0 (Ray.logPath (around b.U 0) (γ₁ x) s)) + 0 =
        Complex.exp (deck 0 (Ray.logPath (around b.U 0) (γ₂ x) t)) + 0 := he
    rwa [add_zero, add_zero, IGBlueprint.Lib.N29_1.exp_deck, IGBlueprint.Lib.N29_1.exp_deck,
      eq_comm] at h2
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hm' : deck m (Ray.logPath (around b.U 0) (γ₁ x) s) = Ray.logPath (around b.U 0) (γ₂ x) t := by
    rw [hm, deck]
    congr 1
    simp [fullTurn]
    ring
  have e0 : deck 0 (Ray.logPath (around b.U 0) (γ₂ x) t) = Ray.logPath (around b.U 0) (γ₂ x) t := by
    simp [deck]
  exact ⟨m, hm', rule f g m 0 s t ((pA m).arc s hs) (pB.arc t ht) (hm'.trans e0.symm)⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.conic_zeros_rule_every
