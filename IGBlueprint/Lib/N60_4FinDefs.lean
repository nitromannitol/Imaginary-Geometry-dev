import IGBlueprint.S60LapData
import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N60_2FinDefs

/-!
# Node 60.4: the statement, and the steps

Inputs used: 35.3 (through 60.2), 47.2 (the bands of the comparisons), 60.3.

The proof. `X` is the lift of the past in the cover, from the opening `a` to the fresh end `p`, `W_t` the lifted band of a comparison at the
time `t` before the fusion. The cover is moved into the disc by `v ↦ v/(v+i)`, where `X` starts on the circle and stays inside.
* `FillStep`: off a neighbourhood of `p` the filled path does not change after a late cut. (The part of a walk of `W_t` before a point near
  `p` is in a late piece of `X`, because the walks run backwards on `X`; then Janiszewski's theorem.)
* `TailStep`: if two filled paths agree off `B`, a tail of a walk off `B` of the longer path is a tail of the walk of the shorter one.
* `LimitStep`: the walks `W_t` have a limit, the band of the whole path.
* `ModelStep`: from the cover to the disc and back.
* `StopStep`: the lifts of the stopped paths are the beginnings of `X`. `lifted` (`N60_4FinCvr`): the band of a comparison lifts (`Lifted`).
* `lapStep` (`N60_4FinLap`): by 60.3 one walk of the limit projects to the perimeter followed by its tail.
* `good_ae` (`N60_4FinRnd`): the random facts; `statement_det` (`N60_4FinAsm`): the deterministic assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (perimeter perimeterWord Γ oldShape oldBanks lateSides oldLap)
export IGBlueprint (radialTarget)
export IGBlueprint.Candidate (represents comparison)
export IGBlueprint.Lib.N47_2Fin (Whole Open35_3)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Fusion (old birthTimes rPlus rMinus oneTurn)
export IGBlueprint.Lib.N60_2Fin (Turn)

/-! ### The statement -/

section Rep

/-- **60.4**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (L : Set Candidate) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H)
    (_hc : L.Countable) (_hl : ∀ c ∈ L, c.valid K w),
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∃ s I T, oldLap d s I T) ∧
        lateSides d (L ∪ radialComparisons K w u)

/-- **60.3** (the same text as `N60_3Fin.Statement`). -/
def Open60_3 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, ∃ s T, perimeterWord (fusedAt K w g u) s T

end Rep

/-! ### A path in the disc with bands at late cuts (deterministic) -/

section Plane

/-- The time `σ` is a cut: the beginning up to `σ` has a band. -/
def Cut (K : ℝ) (X : Curve) (σ : ℝ) : Prop := ∃ W : BankPair, W.bandLaw K (X.part 0 σ)

/-- The path starts on the circle, stays inside, comes to a fresh end point, and its cuts are dense. -/
structure Fresh (K : ℝ) (X : Curve) : Prop where
  start : X.start ∉ disc
  start_cl : X.start ∈ closure disc
  sub : X.trace ⊆ insert X.start disc
  once : X.times X.finish = {1}
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ σ ∈ Ioo a b, Cut K X σ

/-- **The filled path does not change away from the end after a late cut.** -/
def FillStep : Prop := ∀ (K : ℝ) (X : Curve), Fresh K X → ∀ O : Set Sph, IsOpen O → X.finish ∈ O →
  ∃ σ₀ ∈ Ico (0 : ℝ) 1, X.run '' Icc σ₀ 1 ⊆ O ∧ ∀ σ ∈ Ioo σ₀ 1, Cut K X σ → ∀ τ ∈ Icc σ 1,
    planarFill (X.part 0 τ).trace \ O ⊆ planarFill (X.part 0 σ).trace

/-- **A tail of a walk of the longer path is a tail of the walk of the shorter path.** -/
def TailStep : Prop := ∀ (K : ℝ) (X Y : Curve) (Z W : BankPair) (B : Set Sph), X.start ∉ disc → X.trace ⊆ insert X.start disc →
  Y.Prefix X → Z.bandLaw K X → W.bandLaw K Y → IsClosed B → X.trace \ B = Y.trace \ B →
    planarFill X.trace \ B = planarFill Y.trace \ B → Y.finish ∈ B →
      ∀ s, ∀ θ ∈ Ioo (0 : ℝ) 1, (∀ r ∈ Icc θ 1, (Z s).run r ∉ B) → ((Z s).part θ 1).suffixOf (W s)

/-- **The whole path has a band.** -/
def LimitStep : Prop := ∀ (K : ℝ) (X : Curve), narrow K → Fresh K X → ∃ Z : BankPair, Z.bandLaw K X

end Plane

/-! ### The cover and the disc (deterministic) -/

section Cover

/-- Multiplication by `a` on the sphere. -/
def turnBy (a : ℂ) : SphereMap := atInfinity (fun z => a * z)

/-- `v ↦ v/(v+i)`: the closed half-plane goes into the open unit disc, except infinity, which goes to `1`. -/
def toModel : SphereMap := turnBy (-1) ∘ exchange ∘ translate 1 ∘ turnBy (-Complex.I) ∘ exchange

/-- The inverse of `toModel`. -/
def ofModel : SphereMap := exchange ∘ turnBy Complex.I ∘ translate (-1) ∘ exchange ∘ turnBy (-1)

/-- **From the cover to the disc and back.** -/
def ModelStep : Prop := ∀ (K : ℝ) (X : Curve), narrow K → X.trace ⊆ closure half → pt 0 ∉ X.trace →
  (∀ Z : BankPair, Z.encloses X → (Z.projected toModel).bandLaw K (X.map toModel)) ∧
  (∀ Z : BankPair, Z.bandLaw K (X.map toModel) → (Z.projected ofModel).encloses X)

/-- The clock of the lift: the lift of the path up to the time `t` is the beginning of the old lift up to `χ t`. -/
structure Stops (d : Fusion) (χ : ℝ≥0 → ℝ) : Prop where
  cont : Continuous χ
  mono : Monotone χ
  zero : χ 0 = 0
  one : χ (Fusion.time d) = 1
  lt : ∀ t < Fusion.time d, χ t < 1
  stop : ∀ t ≤ Fusion.time d, coverTrace d.u ((Fusion.r d).arc t) = (old d).part 0 (χ t)
  lift : ∀ t ≤ Fusion.time d, (coverTrace d.u ((Fusion.r d).arc t)).liftsFrom d.u ((Fusion.r d).arc t)

/-- The path of a fusion, with its turn. -/
structure Fused (d : Fusion) : Prop where
  pos : d.u ∈ H
  whole : Whole (Fusion.r d)
  zero : (Fusion.r d).tip 0 = cis (2 * d.u.arg)
  disc : ∀ t, ‖(Fusion.r d).tip t‖ ≤ 1
  ne : ∀ t, (Fusion.r d).tip t ≠ 0
  time : 0 < Fusion.time d
  turn : ∀ θ : ℝ → ℂ, ContinuousOn θ (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) →
      Turn (fun t => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) θ

/-- **The stopped lifts.** -/
def StopStep : Prop := ∀ d : Fusion, Fused d → ∃ χ, Stops d χ

/-- `W` is the band of the comparison `c` at the time `t`, lifted to the cover. -/
structure Lifted (d : Fusion) (c : Candidate) (t : ℝ≥0) (W : BankPair) : Prop where
  enc : W.encloses (coverTrace d.u ((Fusion.r d).arc t))
  proj : W.projected (coverDisk d.u) = c.banks d.K d.w d.u d.g
  arm : ∀ s, c.originalArm d.K d.w d.g s = (W s).map (coverIn d.u)
  inj : InjOn (coverDisk d.u) W.closed

end Cover

/-! ### The lap (deterministic) -/

section Lap

/-- The tails of the pair `Z` are tails of all late lifted bands. -/
def LateTails (d : Fusion) (Z : BankPair) : Prop := ∀ s, ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d),
  ∀ c W, represents c d.K d.w d.u d.g t → Lifted d c t W → ((Z s).part θ 1).suffixOf (W s)

end Lap

end IGBlueprint.Lib.N60_4Fin
