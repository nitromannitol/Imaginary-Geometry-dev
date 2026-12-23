import LowRoot
import IGBlueprint.Lib.N79_1FieldCode

/-!
# Root of `HitMoved` by restarting at intermediate cuts, with one edge reader for all cuts

(After ig-max, `ig-79.1-selfsample`.) The lines of a cut are chosen by `epsilon` separately for each cut, so nothing can
be said under `∀ᵐ h ∂I.gaussian` about lines of a cut which depends on `h`. There only the lines of the fixed cut `I`,
cuts, reading maps and ONE reader `Rd` of the edge lines from the force mark occur. The induction along the earlier visits
of line 1 is made for one field, so no statement is restricted by the length of that chain.

The reader is `BorelReader`: `X` Borel and `Rd` jointly Borel in the cut and the code of the field
(`N79_1FieldCode`). `hitMoved_of_reader` holds for any class `M` of readers; `hitMoved_of_pieces` takes `BorelReader`.

Stated here and not proved: the two conditional samples `FirstStart` and `TailOfStart`; `ReaderExists` (L1),
`FirstTransfer` (`FirstStart` gives `FirstAE`, L2), `StepTransfer` (`TailOfStart` and `FirstAE` give `StepAE`, L3),
`TailAE` (L4), `ReachAll` (L5). Both transfers go from conditional to almost sure by `ae_of_given_analytic`: the bad set
has to be analytic in the code, null sections are not enough.
-/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- A reader of the edge lines from the force mark, for all cuts. -/
abbrev Rdr := ℚ × ℚ → (J : AnnularCut) → Fld J.window → Curve

/-- On the cuts of `X` the reader gives the chosen edge lines, for almost every field of each cut. -/
def Agrees (p : PairParameters) (X : Set AnnularCut) (Rd : Rdr) : Prop :=
  ∀ J ∈ X, Good p J ∧ ∀ᵐ h' ∂J.gaussian p, ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) → Rd (c,ε) J h' = forceLine p J h' c ε

/-- `StartsOnEdge` with the reader. -/
def StartsR (p : PairParameters) (Rd : Rdr) (J : AnnularCut) (h' : Fld J.window) (C : Curve) : Prop :=
  ∃ (c ε : ℚ) (b : ℝ), EdgeOk p J true (c,ε,J.force) ∧ 0 < b ∧ b ≤ 1 ∧ (C.part 0 b).subarc (Rd (c,ε) J h')

/-- `J` is the grown cut of level `x` of the field `h`, it lies on line 1 of `I`, and `Φc` reads its closed strip in `I`.
The first condition pins the data of `J` which `GrownAt` and `Reads` leave free. -/
def CutOf (p : PairParameters) (X : Set AnnularCut) (I : AnnularCut) (h : Fld I.window) (x : ℝ) (J : AnnularCut)
    (Φc : ℂ → ℂ) : Prop :=
  J = I.unselectedGrowth p x h ∧ J ∈ X ∧ J.outer = I.outer ∧ J.modulus = x ∧
    ∃ A T Φ, I.lineBefore p h false A ∧ GrownAt I A T J ∧ Reads I (A.part 0 T) J Φ ∧ Closes I J Φ Φc

/-- The force mark of `J`, read in `J₁`, is on the edge on the first turn. The unmoved mark is included. -/
def Easy (J₁ J : AnnularCut) (Ψ : ℂ → ℂ) : Prop :=
  (Ψ ((J.force:ℂ)*Complex.I)).re = 0 ∧ FirstTurn J₁ J Ψ

/-- `Ψ` reads the strip of `J` in the strip of its earlier cut `J₁`. -/
def Between (J₁ : AnnularCut) (Φ₁ : ℂ → ℂ) (J : AnnularCut) (Φc Ψ : ℂ → ℂ) : Prop :=
  ContinuousOn Ψ (closedStrip J.modulus) ∧ MapsTo Ψ (closedStrip J.modulus) (closedStrip J₁.modulus) ∧
    EqOn (Φ₁ ∘ Ψ) Φc (closedStrip J.modulus) ∧ Tendsto Ψ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (J₁.modulus : ℂ))

/-- The cuts reached: those whose force mark is easy in `I`, and those whose force mark is easy in a reached cut of a level
of `S`. -/
inductive Reached (p : PairParameters) (X : Set AnnularCut) (I : AnnularCut) (h : Fld I.window) (S : Set ℝ) :
    ℝ → AnnularCut → (ℂ → ℂ) → Prop
  | easy {x J Φc} : CutOf p X I h x J Φc → Easy I J Φc → Reached p X I h S x J Φc
  | step {x J Φc x₁ J₁ Φ₁ Ψ} : x₁ ∈ S → x < x₁ → CutOf p X I h x J Φc → Reached p X I h S x₁ J₁ Φ₁ →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ → Reached p X I h S x J Φc

/-- A reached cut is a cut. -/
theorem Reached.cut {p X I h S x J Φc} (r : Reached p X I h S x J Φc) : CutOf p X I h x J Φc := by
  cases r with
  | easy c _ => exact c
  | step _ _ c _ _ _ => exact c

variable (M : Set AnnularCut → Rdr → Prop)

/-- **(L1), stated.** One reader serves the cuts of countably many levels. -/
def ReaderExists (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x : ℕ → ℝ, (∀ n, x n ∈ Ioo 0 I.modulus) → ∃ X Rd, M X Rd ∧ Agrees p X Rd ∧
    ∀ n, ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p (x n)), J.separated → J ∈ X

/-- **(L2), stated.** An easy cut: line 2 of `I` goes on from the force mark along an edge line. -/
def FirstAE (p : PairParameters) : Prop :=
  ∀ X Rd, M X Rd → Agrees p X Rd → ∀ I : AnnularCut, Good p I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J Φc, CutOf p X I h x J Φc → Easy I J Φc →
      ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → StartsR p Rd J (restrictField J.window h) C

/-- **(L3), stated.** The step: from a cut to a later cut whose force mark is easy in it. -/
def StepAE (p : PairParameters) : Prop :=
  ∀ X Rd, M X Rd → Agrees p X Rd → ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p X I h x₁ J₁ Φ₁ → CutOf p X I h x J Φc →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ →
      ∀ B C₁ B' C, I.lineBefore p h true B → IsStoppedTail I J₁ Φ₁ B C₁ → StartsR p Rd J₁ (restrictField J₁.window h) C₁ →
        I.lineBefore p h true B' → IsStoppedTail I J Φc B' C → StartsR p Rd J (restrictField J.window h) C

/-- **(L4), stated.** Line 2 of `I` has a stopped tail in every cut. -/
def TailAE (p : PairParameters) : Prop :=
  ∀ X Rd, M X Rd → Agrees p X Rd → ∀ I : AnnularCut, Good p I → ∀ x₁ ∈ Ioo 0 I.modulus,
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁, CutOf p X I h x₁ J₁ Φ₁ →
      ∃ B C₁, I.lineBefore p h true B ∧ IsStoppedTail I J₁ Φ₁ B C₁

/-- **(L5), stated** (topology of line 1 only). Every cut of level `s` is reached through countably many levels. -/
def ReachAll (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus, ∃ S : Set ℝ, S.Countable ∧ S ⊆ Ioo s I.modulus ∧
    ∀ X Rd, M X Rd → Agrees p X Rd →
      (∀ x ∈ insert s S, ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x), J.separated → J ∈ X) →
      ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J Φc, CutOf p X I h s J Φc → Reached p X I h S s J Φc

/-- **The root.** -/
theorem hitMoved_of_reader (p : PairParameters) (hf : Fiber p) (hg : GrowSome p) (L1 : ReaderExists M p)
    (L2 : FirstAE M p) (L3 : StepAE M p) (L4 : TailAE M p) (L5 : ReachAll M p) : HitMoved p := by
  intro I good s hs K hKg
  obtain ⟨S, hSc, hSsub, reach⟩ := L5 I good s hs
  have hT : (insert s S).Countable := hSc.insert s
  have inI : ∀ x ∈ insert s S, x ∈ Ioo 0 I.modulus := by
    rintro x (rfl | hx)
    · exact hs
    · exact ⟨hs.1.trans (hSsub hx).1, (hSsub hx).2⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range (insert_nonempty s S)
  obtain ⟨X, Rd, hM, hAg, hX⟩ := L1 I good e fun n => inI _ (he ▸ mem_range_self n)
  have hXT : ∀ x ∈ insert s S, ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p x), J.separated → J ∈ X := by
    intro x hx
    rw [he] at hx
    obtain ⟨n, rfl⟩ := hx
    exact hX n
  have first : ∀ᵐ h ∂I.gaussian p, ∀ x ∈ insert s S, Lands p I h false → ∀ J Φc, CutOf p X I h x J Φc → Easy I J Φc →
      ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → StartsR p Rd J (restrictField J.window h) C :=
    (ae_ball_iff hT).2 fun x hx => L2 X Rd hM hAg I good x (inI x hx)
  have tails : ∀ᵐ h ∂I.gaussian p, ∀ x₁ ∈ S, Lands p I h false → ∀ J₁ Φ₁, CutOf p X I h x₁ J₁ Φ₁ →
      ∃ B C₁, I.lineBefore p h true B ∧ IsStoppedTail I J₁ Φ₁ B C₁ :=
    (ae_ball_iff hSc).2 fun x hx => L4 X Rd hM hAg I good x (inI x (mem_insert_of_mem _ hx))
  have steps : ∀ᵐ h ∂I.gaussian p, ∀ x ∈ insert s S, ∀ x₁ ∈ S, x < x₁ → Lands p I h false →
      ∀ J₁ Φ₁ J Φc Ψ, CutOf p X I h x₁ J₁ Φ₁ → CutOf p X I h x J Φc → Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ →
      ∀ B C₁ B' C, I.lineBefore p h true B → IsStoppedTail I J₁ Φ₁ B C₁ → StartsR p Rd J₁ (restrictField J₁.window h) C₁ →
        I.lineBefore p h true B' → IsStoppedTail I J Φc B' C → StartsR p Rd J (restrictField J.window h) C := by
    refine (ae_ball_iff hT).2 fun x hx => (ae_ball_iff hSc).2 fun x₁ hx₁ => ?_
    by_cases c : x < x₁
    · filter_upwards [L3 X Rd hM hAg I good x x₁ (inI x hx).1 c (inI x₁ (mem_insert_of_mem _ hx₁)).2] with h hh
      exact fun _ => hh
    · exact ae_of_all _ fun _ c' => absurd c' c
  have all : ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J Φc, CutOf p X I h s J Φc →
      ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → StartsR p Rd J (restrictField J.window h) C := by
    filter_upwards [first, tails, steps, reach X Rd hM hAg hXT] with h h1 h2 h3 h4
    intro hl J Φc hc
    have ind : ∀ x J Φc, Reached p X I h S x J Φc → x ∈ insert s S →
        ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → StartsR p Rd J (restrictField J.window h) C := by
      intro x J Φc r
      induction r with
      | easy c ez => exact fun hx B C hB hC => h1 _ hx hl _ _ c ez B C hB hC
      | step hx₁ lt c r₁ bt ez ih =>
        intro hx B C hB hC
        obtain ⟨B₁, C₁, hB₁, hC₁⟩ := h2 _ hx₁ hl _ _ r₁.cut
        exact h3 _ hx _ hx₁ lt hl _ _ _ _ _ r₁.cut c bt ez B₁ C₁ B C hB₁ hC₁
          (ih (mem_insert_of_mem _ hx₁) B₁ C₁ hB₁ hC₁) hB hC
    exact ind s J Φc (h4 hl J Φc hc) (mem_insert _ _)
  have grows : I.grows p s (I.unselectedGrowth p s) := by
    letI : Nonempty AnnularCut := ⟨I⟩
    exact Classical.epsilon_spec (hg I good.1 good.2.1 s hs)
  haveI : Nonempty AnnularCut := ⟨I⟩
  filter_upwards [ae_given hKg all, hf I good s hs K hKg grows, hKg.2.2.2.1, hXT s (mem_insert _ _), fiber_given hKg]
    with J hJ hJf hprob hJX feqJ
  intro hm hs' hlaw hsep
  have ho : J.outer = I.outer := by
    have := hprob
    obtain ⟨h, A, -, hc⟩ := hJf.exists
    exact hc.1
  have mem : J ∈ X := hJX hsep
  have read : ∀ᵐ h ∂K J, ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) →
      Rd (c,ε) J (restrictField J.window h) = forceLine p J (restrictField J.window h) c ε := by
    refine ae_of_ae_map (p := fun h' => ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) → Rd (c,ε) J h' = forceLine p J h' c ε)
      hlaw.1 ?_
    rw [hlaw.2]
    exact (hAg J mem).2
  filter_upwards [hJ, read, feqJ] with h hh hr feq
  intro A T hA hG Φ hΦ hl _ Φc hΦc _ B hB C hC
  obtain ⟨c, ε, b, ok, b0, b1, sub⟩ := hh hl J Φc ⟨feq.symm, mem, ho, hs', A, T, Φ, hA, hG, hΦ, hΦc⟩ B C hB hC
  rw [hr c ε ok] at sub
  exact ⟨c, ε, b, ok, b0, b1, sub⟩

/-- `X` is a Borel set of cuts and `Rd` is jointly Borel in the cut and the code of its field. -/
def BorelReader (X : Set AnnularCut) (Rd : Rdr) : Prop :=
  MeasurableSet X ∧ ∃ R : ℚ × ℚ → AnnularCut × IGBlueprint.Lib.N79_1Field.Code → Curve, (∀ i, Measurable (R i)) ∧
    ∀ i J h, Rd i J h = R i (J, IGBlueprint.Lib.N79_1Field.code J.window h)

/-- **Stated, conditional.** An easy cut: line 2 of `I`, stopped in `J`, begins along an edge line of `J`. -/
def FirstStart (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → Easy I J Φc →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → StartsOnEdge p J (restrictField J.window h) C

/-- **Stated, conditional.** A stopped tail which begins along an edge line of `J` is line 2 of `J` as far as it goes. -/
def TailOfStart (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Φc B C → StartsOnEdge p J (restrictField J.window h) C →
      ∀ B', J.lineBefore p (restrictField J.window h) true B' → C.Prefix B' ∨ B'.Prefix C

/-- **Stated** (L2): the analytic bad set for an easy cut. -/
def FirstTransfer (p : PairParameters) : Prop := FirstStart p → FirstAE BorelReader p

/-- **Stated** (L3): the analytic bad set for the step. -/
def StepTransfer (p : PairParameters) : Prop := TailOfStart p → FirstAE BorelReader p → StepAE BorelReader p

/-- **`HitMoved`** from the stated pieces. -/
theorem hitMoved_of_pieces (p : PairParameters) (hf : Fiber p) (hg : GrowSome p) (S : FirstStart p)
    (T : TailOfStart p) (L1 : ReaderExists BorelReader p) (A2 : FirstTransfer p) (A3 : StepTransfer p)
    (L4 : TailAE BorelReader p) (L5 : ReachAll BorelReader p) : HitMoved p :=
  hitMoved_of_reader BorelReader p hf hg L1 (A2 S) (A3 T (A2 S)) L4 L5

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.hitMoved_of_pieces

#print axioms IGBlueprint.Root79Line2.hitMoved_of_reader
