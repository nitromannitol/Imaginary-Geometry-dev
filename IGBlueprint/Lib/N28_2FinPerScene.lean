import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2FinRep
import IGBlueprint.Lib.N28_2FinTrackB

/-!
# Node 28.2, persistence: one sample at one contact, and the scene of one sample

`Contact`: a visit `s` of the passage `a` at which it touches its last loop at the time `y`. `Follows`: a representative
`c₀` of `a` near `y`. `Scene`: what holds almost surely for the conical ray and for a list of helpers of all angles.
This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine)

/-- **A contact with the last loop.** The passage is simple and beyond the loop `[u, t]` up to `S > s`; at the closing
time itself the passage was off its past shortly before. -/
structure Contact (a : Passage) (u t S s y : ℝ) : Prop where
  loop : PastLoop a u t S
  mem : s ∈ Ico t S
  old : y ∈ Ico u t
  eq : a.pos s = a.pos y
  first : s = t → y = u ∧ ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q

/-- **The representative** `c₀` follows `a` on `[y₀, y₁]`, in positions, with the clock `σ`, and is fresh there. -/
structure Follows (a c₀ : Passage) (y₀ y₁ : ℝ) (σ : ℝ → ℝ) : Prop where
  sub : Icc y₀ y₁ ⊆ a.I
  cont : ContinuousOn σ (Icc y₀ y₁)
  mono : StrictMonoOn σ (Icc y₀ y₁)
  pos : ∀ r ∈ Icc y₀ y₁, c₀.pos (σ r) = a.pos r
  fresh : c₀.freshInterval (σ y₀) (σ y₁)

/-- The point `z` is in the past of the passage at all times. -/
def Seeded (a : Passage) (z : ℂ) : Prop := ∀ r ∈ a.I, z ∈ a.earlier r

/-- **One sample**: a conical ray `γ` with its field `h` in `O` and the field `g` of `V`; for every sheet index `m` a list
of ordinary rays `ε m` with the angle `φ m` for which their heights are those of the conical ray on this sheet. -/
structure Scene (𝒩 : Set Nest) (k : ℝ) (U V O : Window) (l : Sheet) (p : Seed) (θ : ℝ) (γ : Ray) (h : Fld O) (g : Fld V)
    (z : ℕ → ℂ) (φ : ℤ → ℝ) (ε : ℤ → ℕ → Ray) : Prop where
  le : O ≤ V
  lies : l.over O
  fine : Fine (around U l.z) γ
  fineε : ∀ m i, Fine (around V (z i)) (ε m i)
  angle : ∀ m : ℤ, -θ * p.σ - m * p.r = -φ m * chi k
  field : restrictField O g = h
  self : ∀ m, SelfLand 𝒩 k h (Passage.fromRay U l.z γ p θ m)
  recurs : ∀ m, Recurs (Passage.fromRay U l.z γ p θ m)
  ladder : ∀ m, let a := Passage.fromRay U l.z γ p θ m
    ∀ r ∈ a.I, ∀ T ∈ a.I, r ≤ T → ∃ (w : ℝ) (n : ℕ) (u c : ℕ → ℝ), c 0 < r ∧ Ladder a w T n u c
  recruit : ∀ m, let a := Passage.fromRay U l.z γ p θ m
    ∀ r T, a.freshInterval r T → a.pos '' Icc r T ⊆ points O → l.marked U γ r m →
      ∀ N ∈ 𝓝 (a.pos r), ∃ i, ∃ s ∈ Ioo r T, let c := Passage.ray V (z i) (ε m i) k (φ m)
        ∃ t ∈ c.I, c.fresh t ∧ c.earlier t ⊆ N ∧ c.earlier t ∩ a.pos '' Icc r T ⊆ {a.pos s} ∧ a.matchedOut c k s t
  fresh : ∀ m i s t, let a := Passage.fromRay U l.z γ p θ m; let c := Passage.ray V (z i) (ε m i) k (φ m)
    a.freshAt c s t → a.pos s ∈ points O → l.marked U γ s m → a.matchedIn c k s t → a.matchedOut c k s t
  pair : ∀ q q' : ℤ × ℕ, q ≠ q' → PairLand 𝒩 k g (Passage.ray V (z q.2) (ε q.1 q.2) k (φ q.1))
    (Passage.ray V (z q'.2) (ε q'.1 q'.2) k (φ q'.1))

end IGBlueprint.Lib.N28_2FinPer
