import IGBlueprint.Lib.N79_1DlnTop
import IGBlueprint.Lib.N79_1DlsTop
import IGBlueprint.Lib.N79_1HitStepOpen

/-!
# 79.1: `StepTransfer` (L3) with the corrected words of `TailNest` and `TailSame`, which are proved
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail IGBlueprint.Root79Line2
open scoped NNReal ENNReal Real Classical

/-- **(L3)**, with `TailNestSep` and `TailSameSep` in the place of `TailNest` and `TailSame`; the proof is the one of `Root79Line2.stepTransfer_of`. -/
theorem stepTransfer_of_both (p : PairParameters) (L4 : TailAE BorelReader p) (hR : RestartGrow p) (hC : RestartCut p)
    (hN : IGBlueprint.Lib.N79_1Dln.TailNestSep p) (hS : TailSameSep p) (hM : StepMeas p)
    (hp : p.good) (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (hP : ∀ I : AnnularCut, Good p I → IsProbabilityMeasure (I.gaussian p)) : StepTransfer p := by
  intro T F X Rd hBR hAg I good x x₁ hx0 hxx hx1
  have hx₁ : x₁ ∈ Ioo 0 I.modulus := ⟨hx0.trans hxx, hx1⟩
  have := hP I good
  have : Nonempty AnnularCut := ⟨I⟩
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
  obtain ⟨C₂, hC₂, same⟩ := htn hl J₁ Φ₁ J Φc Ψ cU₁ c.toUniv bt ez gJ.2.1 B C₁ B' C hB hC₁ hB' hC'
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
    c.toUniv bt ez gJ.2.1 (hAg J c.2.1).1.2.1 B' C C₂ B'' C'' hB' hC' hC₂ hB'' hC'' comp b b0 b1
  exact ⟨c0, ε, b', ok, b'0, b'1, IGBlueprint.Lib.N63_1Fin.subarc_trans sub' sub⟩

/-- `StepTransfer` from its two open statements, for good parameters. -/
theorem stepTransfer_of_two (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (hC : RestartCut p) (hM : StepMeas p) :
    StepTransfer p :=
  stepTransfer_of_both p (tailAE_of p (tailRest_proved p hp hL)) (restartGrow_proved p hp) hC
    (IGBlueprint.Lib.N79_1Dln.tailNestSep p hp hL) (tailSameSep p hp hL) hM hp hL
    fun I good => IGBlueprint.QLines.gaussian_prob p I good.1

end IGBlueprint.Lib.N79_1Dls
