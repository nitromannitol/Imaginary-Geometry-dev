import IGBlueprint.Lib.N14_1FinTrcBweDefs
import IGBlueprint.Lib.N14_1FinTrcFwdGat

/-!
# Node 11.4 for models without returns: the corridors

For a model `Γ` with its box `G` there are fixed cuts of the strip, from the left wall to the right wall, which meet `Γ` only at one
line `re = t` of the box. A cut is given by an arc `β` in the logarithmic coordinate (`re` = level, `im` = angle).

* `Corr`: the arc `β`. It starts on the left wall, comes to the box on the side `ε`, goes across the box along the line `re = t`, then
  on the other side to the angle `3 θ / 2`, and goes down at the level `ℓ` to the right wall. Outside the gate it has the
  distance `σ` from `Γ` and from the core of the box; also in the gate it has this distance from everything which is not
  next to the line `re = t`. It stays between the levels `-17 a / 16` and `17 a / 16`.
* `Corridors`: such arcs exist for all `t` between `-3` and `4` and all levels `ℓ` between `-a` and `a`; the side `ε` which leads to
  the left wall is the same for all of them.
* `Slices`: the exterior part of the model is below the level `17 a / 16`, the part after `v` is above the level `-17 a / 16`.
* `CutFn`, `AngFn`: the test functions `u`, `v` of the gate lemma `N14_1FinTrcFwd.CutL`.

Use. *Backward* (the output is near `Γ`, the input `Y` in the sector): `t ∈ (-3, -1)`, `ℓ ∈ (θ / 16, a)`, the piece of `β` from the left wall
to the first visit of `Y`. *Forward* (the output is in the sector, the input `X` near `Γ`): `t ∈ (1 / 2, 3 / 2)`, `ℓ ∈ (-3 θ / 32, -θ / 32)`, the piece
of `β` from the right wall back to the first visit of `X`, which is in the gate. The function `v` separates the two banks in both cases.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [-instance] curveTopology

/-- The core of the box. The crossings of the tests are in it. -/
def boxCore (G : EndBox) : Region := G.F '' {z ∈ EndBox.frame | z.re ∈ Icc (-(7 / 2)) (9 / 2) ∧ |z.im| ≤ 2}

/-- The part of the box next to the line `re = t`. -/
def boxGate (G : EndBox) (t : ℝ) : Region := G.F '' {z ∈ EndBox.frame | |z.re - t| < 1 / 2}

/-- **A corridor** from the left wall through the line `re = t` of the box to the right wall at the level `ℓ`. -/
structure Corr (a θ : ℝ) (G : EndBox) (Γ : Curve) (ε t ℓ σ : ℝ) (β : ℝ → ℂ) : Prop where
  cont : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : (β 0).im = Real.pi
  stop : β 1 = ⟨ℓ, 0⟩
  strip : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (β s).im ∧ (β s).im < Real.pi
  lev : ∀ s ∈ Icc (0 : ℝ) 1, |(β s).re| < 17 * a / 16
  ray : ∀ s ∈ Icc (0 : ℝ) 1, (β s).im ≤ 3 * θ / 2 → (β s).re = ℓ
  gate : ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ s₁ < s₂ ∧ s₂ < 1 ∧
    (∀ s ∈ Icc s₁ s₂, logPoint (β s) = G.F ⟨t, ε * (3 - 6 * ((s - s₁) / (s₂ - s₁)))⟩) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Γ.trace ∪ boxCore G, s ∉ Ioo s₁ s₂ ∨ p ∉ boxGate G t → σ ≤ sdist p (logPoint (β s))

/-- **The corridors**, for the models without returns in both windows. -/
def Corridors : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-3 : ℝ) 4, ∀ ℓ : ℝ, |ℓ| ≤ a →
    ∃ (σ : ℝ) (β : ℝ → ℂ), 0 < σ ∧ Corr a θ G (turn e γ) ε t ℓ σ β

/-- **The slices of levels.** Above `17 a / 16` there is nothing of the exterior part of the model, below `-17 a / 16` nothing of the part
after the line `v`; also with a margin. -/
def Slices : Prop := ∀ a θ : ℝ, 1 ≤ a → 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
  ∃ σ : ℝ, 0 < σ ∧ ∀ ζ : ℂ, (17 * a / 16 ≤ ζ.re → logPoint ζ ∉ nbr σ (G.toV (turn e γ))) ∧
    (ζ.re ≤ -(17 * a / 16) → logPoint ζ ∉ nbr σ (G.fromV (turn e γ)) ∧ logPoint ζ ∉ nbr σ (G.fromW (turn e γ)))

/-- **The function `u` of the gate lemma**: `1` on a compact set of finite points and `0` at the distance `σ` from it. -/
def CutFn : Prop := ∀ (K : Set ℂ) (σ : ℝ), IsCompact K → 0 < σ → ∃ (u : ℂ → ℝ) (E : ℝ), N14_1FinTrcFwd.Tfn u E ∧
  (∀ z ∈ K, N9_3Fin.ext u (pt z) = 1) ∧ (∀ q : Sph, (∀ z ∈ K, σ ≤ sdist q (pt z)) → N9_3Fin.ext u q = 0) ∧ ∀ q, N9_3Fin.ext u q ∈ Icc (0 : ℝ) 1

/-- **The function `v` of the gate lemma**: between the levels `-b` and `b` it is `0` up to the angle `α` and `1` from the angle `α'`. -/
def AngFn : Prop := ∀ b α α' : ℝ, 0 < b → 0 ≤ α → α < α' → α' ≤ Real.pi → ∃ (v : ℂ → ℝ) (E B ρ : ℝ), N14_1FinTrcFwd.Tfn v E ∧
  (∀ z, ‖fderiv ℝ v z‖ ≤ B) ∧ (∀ z ∈ tsupport v, ‖z‖ ≤ ρ) ∧ ∀ ζ : ℂ, |ζ.re| ≤ b → 0 ≤ ζ.im → ζ.im ≤ Real.pi →
    (ζ.im ≤ α → N9_3Fin.ext v (logPoint ζ) = 0) ∧ (α' ≤ ζ.im → N9_3Fin.ext v (logPoint ζ) = 1)

end IGBlueprint.Lib.N14_1FinTrc
