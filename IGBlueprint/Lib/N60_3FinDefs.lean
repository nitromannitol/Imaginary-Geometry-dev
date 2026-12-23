import IGBlueprint.S60LapData
import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N60_2FinDefs

/-!
# Node 60.3: the statement, and the steps

Inputs used: 35.3, 47.2, 59.1 (60.1 and 60.2 are proved from these).

The proof. `d` is the fusion of the branch to `u`, `U` its cell, `Φ` its chart, `r` the end of the past, `c` a late comparison.
* `AccessStep` (deterministic): at every real `x` whose image is not a tip after the time of `c`, also over the real line, the chart runs
  along one of the two arms of `c`, in the right direction. In particular the image is not the opening.
* `ArcStep`: on an interval of such `x` it is one arm, because the arms have no common arc.
* `RootStep`: `r` has the access at infinity only. Two accesses give a Jordan curve `J` through `r` in the cell. If the path ends inside
  `J`, its last loop at `r` does not wind about a point of the cell outside `J`, against the one turn of 60.2. If it ends outside, an arc of
  the perimeter inside `J` from `r` to `r` is a part of one simple arm.
* `FinishStep`: so the chart is injective on the closed half-plane. One colour occurs for arbitrarily late comparisons, and by 59.1 their
  arms have the same tail after the perimeter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (perimeter perimeterWord)
export IGBlueprint (radialTarget)
export IGBlueprint.Candidate (represents comparison)
export IGBlueprint.Lib.N47_2Fin (Whole Slit Open35_3)
export IGBlueprint.Fusion (before)
export IGBlueprint (radialComparisons)
export IGBlueprint.Lib.N60_2Fin (Turn)

/-! ### The statement -/

section Rep

/-- `perimeterWord` for any family `B`. -/
def wordOn (B : Set Candidate) (d : Fusion) (s : Side) (T : Curve) :=
  let I := perimeter d s
  Fusion.marked d ∧ JordanDisk (Fusion.cell d) ∧ InjOn (Fusion.chart d) (closure half) ∧
    I.trace = frontier (Fusion.cell d) ∧ InjOn I.run (Ico (0 : ℝ) 1) ∧
    (pt 0 ∈ I.trace → (Fusion.past d).finish = pt 0) ∧
    T.start = (Fusion.past d).finish ∧ T.finish = pt 0 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, ∃ c ∈ B, before d c ∧
      ((I.part t 1).join T).suffixOf (c.originalArm d.K d.w d.g s)) ∧
    ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, (I.part p q).openTrace ∩ half ≠ ∅

theorem word_eq (d : Fusion) : perimeterWord d = wordOn (radialComparisons d.K d.w d.u) d := rfl

/-- **60.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, ∃ s T, perimeterWord (fusedAt K w g u) s T

end Rep

/-! ### The notions of the proof -/

/-- The arm of the side `s` in the parent half-plane, from the tip to the opening. -/
abbrev arm (d : Fusion) (c : Candidate) (s : Side) : Curve := c.originalArm d.K d.w d.g s

/-- The later tips, from the time `t` to the fusion. -/
def later (d : Fusion) (t : ℝ≥0) : Set Sph := (fun s => diskToHalf d.u (pt ((Fusion.r d).tip s))) '' Icc t (Fusion.time d)

/-- The facts on the fusion. -/
structure Fused (d : Fusion) : Prop where
  pos : d.u ∈ H
  marked : Fusion.marked d
  whole : Whole (Fusion.r d)
  sub : frontier (Fusion.cell d) ⊆ (Fusion.past d).trace
  disc : ∀ t, ‖(Fusion.r d).tip t‖ ≤ 1
  turn : ∀ θ : ℝ → ℂ, ContinuousOn θ (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) →
      Turn (fun t => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) θ

/-- The comparison `c` at the time `t` before the fusion. -/
structure Late (d : Fusion) (c : Candidate) (t : ℝ≥0) : Prop where
  valid : c.valid d.K d.w
  lt : t < Fusion.time d
  rep : represents c d.K d.w d.u d.g t
  comp : comparison c d.K d.w d.u d.g
  slit : Slit (c.slit d.K d.w d.g) (c.walks d.K d.w d.g)
  out : pt 0 ∉ planarFill ((Fusion.r d).arc t).trace

/-- The boundary values of `Φ` on `S` run along `A`, forward in the direction of the side `s` (to the left for the right side). -/
def Runs (A : Curve) (s : Side) (Φ : SphereMap) (S : Set ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, (∀ y ∈ S, τ y ∈ Ioo (0 : ℝ) 1 ∧ A.run (τ y) = Φ (realPt y)) ∧ StrictAntiOn (fun y => s.sign * τ y) S

/-! ### The steps -/

/-- **Every access of a late comparison** (deterministic). -/
def AccessStep : Prop := ∀ (d : Fusion) (c : Candidate) (t : ℝ≥0) (x : ℝ), Fused d → Late d c t →
  Fusion.chart d (realPt x) ∉ later d t → ∃ s, ∃ ε > 0, Runs (arm d c s) s (Fusion.chart d) (Ioo (x - ε) (x + ε))

/-- **An interval of accesses lies on one arm** (deterministic). -/
def ArcStep : Prop := ∀ (d : Fusion) (c : Candidate) (t : ℝ≥0) (S : Set ℝ), Fused d → Late d c t → S.OrdConnected → S.Nonempty →
  (∀ x ∈ S, Fusion.chart d (realPt x) ∉ later d t) → ∃ s, Runs (arm d c s) s (Fusion.chart d) S

/-- **The root has one access** (deterministic). -/
def RootStep : Prop := ∀ d : Fusion, Fused d → (∀ t₀ < Fusion.time d, ∃ c, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t) →
  ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish

/-- **One colour and one tail** (deterministic). -/
def FinishStep : Prop := ∀ (d : Fusion) (B : Set Candidate), Fused d →
  (∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t) →
  (∀ c ∈ B, c.available d.K d.w d.g → ∀ e ∈ B, e.available d.K d.w d.g → ∀ s, sameTail d.K d.w d.g c e s) →
  (∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half) →
  (∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish) → ∃ s T, wordOn B d s T

/-- **59.1**, the frozen statement (the same in both trees). -/
def Open59_1 : Prop := ∀ (K : ℝ) (w : Word) (L : Set Candidate) (_hK : 4 < K) (_hw : w.branching K)
    (_hc : L.Countable) (_hl : ∀ d ∈ L, d.valid K w),
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s

/-- **The random facts.** -/
def RandomStep : Prop := Open35_3 → N47_2Fin.Statement → Open59_1 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    let B := radialComparisons K w u
    Fused d ∧ (∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), Late d c t) ∧
      (∀ c ∈ B, c.available d.K d.w d.g → ∀ e ∈ B, e.available d.K d.w d.g → ∀ s, sameTail d.K d.w d.g c e s) ∧
      ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half

/-- **The assembly.** -/
theorem statement_of_steps (hR : RandomStep) (hr : RootStep) (hf : FinishStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h59 : Open59_1) : Statement := by
  intro K w u hK hw hu
  filter_upwards [hR h35 h47 h59 K w u hK hw hu] with g ⟨h1, h2, h3, h4⟩
  obtain ⟨s, T, h⟩ := hf _ _ h1 h2 h3 h4 (hr _ h1 fun t ht => by obtain ⟨c, -, h⟩ := h2 t ht; exact ⟨c, h⟩)
  exact ⟨s, T, h⟩

end IGBlueprint.Lib.N60_3Fin
