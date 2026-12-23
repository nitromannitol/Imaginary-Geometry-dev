import LowRoot

/-!
# Root of `SelfSampleB`: restart at an intermediate cut

Line 1 closed the force mark of the grown cut `J` by touching itself. Stop line 1 just after its last earlier visit of that
point: this is a cut `J₁` of a level `s₁` between that of `J` and that of `I`. Seen from `J₁`, the force mark of `J` is a
contact of line 1 with the old edge on the first turn, and line 2 of `J₁` is the stopped tail of line 2 of `I`.

`RestartCut` says that such a cut exists. `SampleAtCut` is the sample statement at the pair `(J₁, J)`. Both speak about the
field of `I`, because `J₁` depends on the field: a statement for the law of the cut `J₁` and its conditional field does not
give them unless the exceptional set is null measurable.

Neither is proved; `Fiber` and `GrowSome` are pieces of `Transport`.
-/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- The force mark of `J`, read in `J₁`, is a contact of line 1 with the old edge of `J₁` on the first turn. -/
def FirstContact (J₁ J : AnnularCut) (Φc : ℂ → ℂ) : Prop :=
  (Φc ((J.force:ℂ)*Complex.I)).re = 0 ∧ Φc ((J.force:ℂ)*Complex.I) ≠ (J₁.force:ℂ)*Complex.I ∧ FirstTurn J₁ J Φc

/-- **Stated lemma** (topology of line 1 and the lines of the intermediate cut): where line 1 closed the force mark of `J`
on itself, some cut of a rational level sees it as a first-turn contact, with the same stopped tail of line 2. -/
def RestartCut (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus, ∃ S : Set ℝ, S.Countable ∧
    ∀ᵐ h ∂I.gaussian p, ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
      ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
        Lands p I h false → Lands p J (restrictField J.window h) false →
        ∀ Φc, Closes I J Φ Φc → ((Φc ((J.force:ℂ)*Complex.I)).re ≠ 0 ∨ ¬ FirstTurn I J Φc) →
          ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C →
            ∃ s₁ ∈ S, s₁ ∈ Ioo s I.modulus ∧
              ∀ J₁ : AnnularCut, J₁ = I.unselectedGrowth p s₁ h →
                Good p J₁ ∧ J₁.modulus = s₁ ∧
                restrictField J.window (restrictField J₁.window h) = restrictField J.window h ∧
                ∃ A₁ T₁ Φ₁ Φ₁c B₁, J₁.lineBefore p (restrictField J₁.window h) false A₁ ∧ GrownAt J₁ A₁ T₁ J ∧
                  Reads J₁ (A₁.part 0 T₁) J Φ₁ ∧ Lands p J₁ (restrictField J₁.window h) false ∧ Closes J₁ J Φ₁ Φ₁c ∧
                  FirstContact J₁ J Φ₁c ∧ J₁.lineBefore p (restrictField J₁.window h) true B₁ ∧ IsStoppedTail J₁ J Φ₁c B₁ C

/-- **Stated lemma** (the first-turn samples at a cut chosen by the field): the sample of line 2 of `J₁`, seen from the force
mark of a further cut `J` of level `s`, where that mark is a first-turn contact. -/
def SampleAtCut (p : PairParameters) : Prop :=
  ∀ U : Set (Word × (Curve × HField)), MeasurableSet U → (∀ w : Word, w.ready → ∀ᵐ z ∂paired p.q w, (w,z) ∈ U) →
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus, ∀ s₁ ∈ Ioo s I.modulus,
    ∀ᵐ h ∂I.gaussian p, ∀ J₁ : AnnularCut, J₁ = I.unselectedGrowth p s₁ h → Good p J₁ → J₁.modulus = s₁ →
      ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
        ∀ A₁ T₁, J₁.lineBefore p (restrictField J₁.window h) false A₁ → GrownAt J₁ A₁ T₁ J →
          ∀ Φ₁, Reads J₁ (A₁.part 0 T₁) J Φ₁ → Lands p J₁ (restrictField J₁.window h) false →
            Lands p J (restrictField J.window (restrictField J₁.window h)) false →
            ∀ Φ₁c, Closes J₁ J Φ₁ Φ₁c → FirstContact J₁ J Φ₁c →
              ∀ B₁, J₁.lineBefore p (restrictField J₁.window h) true B₁ → ∀ C, IsStoppedTail J₁ J Φ₁c B₁ C →
                ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
                  LineSample p U J (restrictField J.window (restrictField J₁.window h)) C c ε

/-- **The root.** -/
theorem selfSampleB_of (p : PairParameters) (hf : Fiber p) (hg : GrowSome p) (H1 : RestartCut p) (H2 : SampleAtCut p) :
    SelfSampleB p := by
  intro U hU hUw I good s hs K hKg
  have grows : I.grows p s (I.unselectedGrowth p s) := by
    letI : Nonempty AnnularCut := ⟨I⟩
    exact Classical.epsilon_spec (hg I good.1 good.2.1 s hs)
  obtain ⟨S, hS, Q1⟩ := H1 I good s hs
  have Q2 : ∀ᵐ h ∂I.gaussian p, ∀ s₁ ∈ S, s₁ ∈ Ioo s I.modulus →
      ∀ J₁ : AnnularCut, J₁ = I.unselectedGrowth p s₁ h → Good p J₁ → J₁.modulus = s₁ →
      ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
        ∀ A₁ T₁, J₁.lineBefore p (restrictField J₁.window h) false A₁ → GrownAt J₁ A₁ T₁ J →
          ∀ Φ₁, Reads J₁ (A₁.part 0 T₁) J Φ₁ → Lands p J₁ (restrictField J₁.window h) false →
            Lands p J (restrictField J.window (restrictField J₁.window h)) false →
            ∀ Φ₁c, Closes J₁ J Φ₁ Φ₁c → FirstContact J₁ J Φ₁c →
              ∀ B₁, J₁.lineBefore p (restrictField J₁.window h) true B₁ → ∀ C, IsStoppedTail J₁ J Φ₁c B₁ C →
                ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
                  LineSample p U J (restrictField J.window (restrictField J₁.window h)) C c ε := by
    refine (ae_ball_iff hS).2 fun s₁ _ => ?_
    by_cases h1 : s₁ ∈ Ioo s I.modulus
    · filter_upwards [H2 U hU hUw I good s hs s₁ h1] with h hh
      exact fun _ => hh
    · exact ae_of_all _ fun _ h => absurd h h1
  filter_upwards [ae_given hKg (Q1.and Q2), hf I good s hs K hKg grows, hKg.2.2.2.1] with J hJ hJf hprob
  intro hm hs' hlaw hsep
  have ho : J.outer = I.outer := by
    have := hprob
    obtain ⟨h, A, -, hc⟩ := hJf.exists
    exact hc.1
  filter_upwards [hJ] with h hh
  intro A T hA hG Φ hΦ hl hlJ Φc hΦc hself B hB C hC c ε hc
  obtain ⟨s₁, hs₁, h1, hdata⟩ := hh.1 J hm ho hs' hsep A T hA hG Φ hΦ hl hlJ Φc hΦc hself B hB C hC
  obtain ⟨g1, m1, hres, A₁, T₁, Φ₁, Φ₁c, B₁, hA₁, hG₁, hR₁, hL₁, hC₁, hF₁, hB₁, hT₁⟩ := hdata _ rfl
  have hlJ₁ := hlJ
  rw [← hres] at hlJ₁
  have key := hh.2 s₁ hs₁ h1 _ rfl g1 m1 J hm ho hs' hsep A₁ T₁ hA₁ hG₁ Φ₁ hR₁ hL₁ hlJ₁ Φ₁c hC₁ hF₁ B₁ hB₁ C hT₁ c ε hc
  rwa [hres] at key

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.selfSampleB_of
