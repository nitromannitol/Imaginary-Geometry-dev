import HitRoot
import RestartGrowDef
import IGBlueprint.Lib.N79_1GivenNull
import IGBlueprint.Lib.N63_1FinCvd

/-!
# `StepTransfer` (L3): from the conditional laws to the almost sure step

Condition on the cut `J₁` of level `x₁`. Given `J₁` the field in `J₁` has the law `J₁.gaussian`, the cut of the level
`x < x₁` is the cut of level `x` of `J₁` (`RestartGrow`), and line 2 of `J₁` begins along an edge line in it (`FirstAE`
and `TailAE` at `J₁`). `TailOfStart` compares that line with line 2 of `I`.

Stated here and not proved: `RestartCut`, `TailNest`, `TailSame` (facts about one field, none about a conditional law) and
`StepMeas` (the event of the step is null measurable).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- **Stated** (line 1 only). The cut of level `x`, read in the cut of level `x₁`, is a cut of `J₁`; line 1 of `I` lands, so
line 1 of `J₁` does. Said for the field given the cut of level `x₁`: an almost sure statement under `I.gaussian` would
speak of the edge lines of `J₁`, which are chosen for each `J₁` up to `J₁.gaussian`-null sets. -/
def RestartCut (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ K, Given (I.gaussian p) (I.unselectedGrowth p x₁) id K →
    ∀ᵐ a ∂(I.gaussian p).map (I.unselectedGrowth p x₁), ∀ᵐ h ∂K a, Lands p I h false →
      ∀ J₁ Φ₁ J Φc Ψ, CutOf p univ I h x₁ J₁ Φ₁ → CutOf p univ I h x J Φc → Between J₁ Φ₁ J Φc Ψ →
      J₁.separated → J = J₁.unselectedGrowth p x (restrictField J₁.window h) →
        Lands p J₁ (restrictField J₁.window h) false ∧
        restrictField J.window (restrictField J₁.window h) = restrictField J.window h ∧
        ∃ A T Φ, J₁.lineBefore p (restrictField J₁.window h) false A ∧ GrownAt J₁ A T J ∧
          Reads J₁ (A.part 0 T) J Φ ∧ Closes J₁ J Φ Ψ

/-- **Stated.** Two stopped lines 2 of `I`, one with a tail in `J₁` and one with a tail in the later cut `J`: the second one
has a tail in `J₁` too, and it begins as the first one does. -/
def TailNest (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p univ I h x₁ J₁ Φ₁ → CutOf p univ I h x J Φc →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ →
      ∀ B C₁ B' C, I.lineBefore p h true B → IsStoppedTail I J₁ Φ₁ B C₁ → I.lineBefore p h true B' →
        IsStoppedTail I J Φc B' C →
        ∃ C₂, IsStoppedTail I J₁ Φ₁ B' C₂ ∧ ∀ E : Curve, (∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₁.part 0 b).subarc E) →
          ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ (C₂.part 0 b).subarc E

/-- **Stated.** If the tail of line 2 of `I` in `J₁` and line 2 of `J₁` are one line as far as both go, then in `J` the tails
of the two begin together. -/
def TailSame (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p univ I h x₁ J₁ Φ₁ → CutOf p univ I h x J Φc →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ →
      ∀ B' C C₂ B'' C'', I.lineBefore p h true B' → IsStoppedTail I J Φc B' C → IsStoppedTail I J₁ Φ₁ B' C₂ →
        J₁.lineBefore p (restrictField J₁.window h) true B'' → IsStoppedTail J₁ J Ψ B'' C'' →
        (C₂.Prefix B'' ∨ B''.Prefix C₂) →
        ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧ (C.part 0 b').subarc (C''.part 0 b)

/-- The event of `StepAE`. -/
def StepGood (p : PairParameters) (X : Set AnnularCut) (Rd : Rdr) (I : AnnularCut) (x x₁ : ℝ) (h : Fld I.window) : Prop :=
  Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p X I h x₁ J₁ Φ₁ → CutOf p X I h x J Φc →
    Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ →
    ∀ B C₁ B' C, I.lineBefore p h true B → IsStoppedTail I J₁ Φ₁ B C₁ → StartsR p Rd J₁ (restrictField J₁.window h) C₁ →
      I.lineBefore p h true B' → IsStoppedTail I J Φc B' C → StartsR p Rd J (restrictField J.window h) C

/-- **Stated** (measurability only). The premises on `p` are needed: without them `unselectedGrowth` is an arbitrary
function. -/
def StepMeas (p : PairParameters) : Prop :=
  p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) → ∀ X Rd, BorelReader X Rd → Agrees p X Rd →
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    NullMeasurableSet {h | StepGood p X Rd I x x₁ h} (I.gaussian p)

/-- A cut of `X` is a cut of the set of all cuts. -/
theorem CutOf.toUniv {p X I h x J Φc} (c : CutOf p X I h x J Φc) : CutOf p univ I h x J Φc :=
  ⟨c.1, mem_univ _, c.2.2⟩

/-- **(L3).** -/
theorem stepTransfer_of (p : PairParameters) (L4 : TailAE BorelReader p) (hR : RestartGrow p) (hC : RestartCut p)
    (hN : TailNest p) (hS : TailSame p) (hM : StepMeas p)
    (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hP : ∀ I : AnnularCut, Good p I → IsProbabilityMeasure (I.gaussian p)) : StepTransfer p := by
  intro T F X Rd hBR hAg I good x x₁ hx0 hxx hx1
  have hx₁ : x₁ ∈ Ioo 0 I.modulus := ⟨hx0.trans hxx, hx1⟩
  have := hP I good
  haveI : Nonempty AnnularCut := ⟨I⟩
  obtain ⟨K, hK, hr⟩ := hR I good.1 good.2.1 good.2.2 x₁ hx₁ x ⟨hx0, hxx⟩
  have nm : NullMeasurableSet (Prod.snd ⁻¹' {h | StepGood p X Rd I x x₁ h} : Set (AnnularCut × Fld I.window))
      ((I.gaussian p).map fun h => (I.unselectedGrowth p x₁ h, id h)) := by
    refine (hM hp hL X Rd hBR hAg I good x x₁ hx0 hxx hx1).preimage ⟨measurable_snd, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hK.1.prodMk aemeasurable_id)]
    exact (Measure.map_id (μ := I.gaussian p)).le.absolutelyContinuous
  suffices main : ∀ᵐ J₁ ∂(I.gaussian p).map (I.unselectedGrowth p x₁), ∀ᵐ h ∂K J₁, StepGood p X Rd I x x₁ h from
    IGBlueprint.Lib.N79_1GivenNull.ae_of_given_null hK nm main
  filter_upwards [hr, fiber_given hK, hC I good x x₁ hx0 hxx hx1 K hK, ae_given hK (hN I good x x₁ hx0 hxx hx1),
    ae_given hK (hS I good x x₁ hx0 hxx hx1), T I good x₁ hx₁ K hK] with J₁ hJ feq rc tn ts tos
  by_cases mem : J₁ ∈ X
  swap
  · filter_upwards [feq] with h hf
    intro _ J₁' Φ₁ J Φc Ψ c₁
    exact absurd ((c₁.1.trans hf) ▸ c₁.2.1) mem
  have gJ := (hAg J₁ mem).1
  obtain ⟨hlaw, hrestart⟩ := hJ
  have back : ∀ {Q : Fld J₁.window → Prop}, (∀ᵐ g ∂J₁.gaussian p, Q g) → ∀ᵐ h ∂K J₁, Q (restrictField J₁.window h) := by
    intro Q hQ
    refine ae_of_ae_map (p := Q) hlaw.1 ?_
    rw [hlaw.2]
    exact hQ
  by_cases hm : J₁.modulus = x₁
  swap
  · filter_upwards [feq] with h hf
    intro _ J₁' Φ₁ J Φc Ψ c₁
    have e : J₁' = J₁ := c₁.1.trans hf
    exact absurd (e ▸ c₁.2.2.2.1) hm
  have hxJ : x ∈ Ioo 0 J₁.modulus := by rw [hm]; exact ⟨hx0, hxx⟩
  have tosm := tos gJ.1 hm hlaw gJ.2.1
  filter_upwards [feq, rc, tn, ts, tosm, hrestart gJ.2.1, back (hAg J₁ mem).2,
    back (F X Rd hBR hAg J₁ gJ x hxJ), back (L4 X Rd hBR hAg J₁ gJ x hxJ)] with h hf hrc htn hts htos hre hrd hfirst htail
  intro hl J₁' Φ₁ J Φc Ψ c₁ c bt ez B C₁ B' C hB hC₁ st₁ hB' hC'
  have e : J₁' = J₁ := c₁.1.trans hf
  subst J₁'
  have cU₁ := c₁.toUniv
  have hJe : J = J₁.unselectedGrowth p x (restrictField J₁.window h) := c.1.trans hre
  obtain ⟨lJ, hrestr, A', T', Φ', hA', hG', hΦ', hcl⟩ :=
    hrc hl J₁ Φ₁ J Φc Ψ cU₁ c.toUniv bt gJ.2.1 hJe
  have cJ : CutOf p X J₁ (restrictField J₁.window h) x J Ψ :=
    ⟨hJe, c.2.1, c.2.2.1.trans c₁.2.2.1.symm, c.2.2.2.1, A', T', Φ', hA', hG', hΦ', hcl⟩
  obtain ⟨C₂, hC₂, same⟩ := htn hl J₁ Φ₁ J Φc Ψ cU₁ c.toUniv bt ez B C₁ B' C hB hC₁ hB' hC'
  have st₂ : StartsOnEdge p J₁ (restrictField J₁.window h) C₂ := by
    obtain ⟨c0, ε, b, ok, b0, b1, sub⟩ := st₁
    rw [hrd c0 ε ok] at sub
    obtain ⟨b', b'0, b'1, sub'⟩ := same _ ⟨b, b0, b1, sub⟩
    exact ⟨c0, ε, b', ok, b'0, b'1, sub'⟩
  obtain ⟨-, -, -, -, A, T₀, Φ, hA, hG, hΦ, hΦ₁⟩ := c₁
  obtain ⟨B'', C'', hB'', hC''⟩ := htail lJ J Ψ cJ
  have comp := htos A T₀ hA hG Φ hΦ hl lJ Φ₁ hΦ₁ B' hB' C₂ hC₂ st₂ B'' hB''
  have first := hfirst lJ J Ψ cJ ez B'' C'' hB'' hC''
  rw [hrestr] at first
  obtain ⟨c0, ε, b, ok, b0, b1, sub⟩ := first
  obtain ⟨b', b'0, b'1, sub'⟩ := hts hl J₁ Φ₁ J Φc Ψ cU₁
    c.toUniv bt ez B' C C₂ B'' C'' hB' hC' hC₂ hB'' hC'' comp b b0 b1
  exact ⟨c0, ε, b', ok, b'0, b'1, IGBlueprint.Lib.N63_1Fin.subarc_trans sub' sub⟩

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.stepTransfer_of
