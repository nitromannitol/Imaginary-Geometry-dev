import IGBlueprint.Lib.N52_1FinDefs

/-!
# Node 52.1, step 5: the pieces of `Law`

`Cell`: what a gate pair in a box around a contact of the lines `a`, `b` says about the contacts in the box, in the logarithmic
plane. `LawCell`: a box gives a cell. `LawDim`: the dimension of the contacts, from cells of every size. `LawNull`: the contacts
are not seen from above `a` or from below `b`, from cells of every size. `law_from`: `Law` from these three.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- The curves `c`, `e` with the contacts `C`, moved by `φ`, are the projections of `a` on `(s₀, s₁]` and of `b` on `(t₀, t₁]`. -/
structure Cell (D : ℝ) (a b : ℝ → ℂ) (s t δ : ℝ) (c e : ℝ → ℂ) (C : Set (ℝ × ℝ)) (V : Set ℂ) (φ : ℂ → ℂ) (s₀ s₁ t₀ t₁ : ℝ)
    (τ σ : ℝ → ℝ) : Prop where
  op : IsOpen V
  hol : DifferentiableOn ℂ φ V
  inj : InjOn φ V
  s₀l : s - δ < s₀
  s₀s : s₀ < s
  ss₁ : s < s₁
  s₁l : s₁ < s + δ
  t₀l : t - δ < t₀
  t₀t : t₀ < t
  tt₁ : t < t₁
  t₁l : t₁ < t + δ
  cτ : ContinuousOn τ (Icc s₀ s₁)
  mτ : StrictMonoOn τ (Icc s₀ s₁)
  cσ : ContinuousOn σ (Icc t₀ t₁)
  mσ : StrictMonoOn σ (Icc t₀ t₁)
  first : ∀ r ∈ Ioc s₀ s₁, c (τ r) ∈ V ∧ φ (c (τ r)) = Complex.exp (a r)
  second : ∀ r ∈ Ioc t₀ t₁, e (σ r) ∈ V ∧ φ (e (σ r)) = Complex.exp (b r)
  con : ∀ r ∈ Ioc s₀ s₁, ∀ r' ∈ Ioc t₀ t₁, ((τ r, σ r') ∈ C ↔ c (τ r) = e (σ r'))
  eq : ∀ p ∈ C, c p.1 = e p.2
  up : dimH (c '' (Prod.fst '' C)) ≤ ENNReal.ofReal D
  low : ∃ r ∈ Ioc s₀ s, ∃ r' ∈ Ioc t₀ t, ∀ δ' > 0,
    ENNReal.ofReal D ≤ dimH (c '' (Prod.fst '' Near C (τ r, σ r') δ'))
  blind₁ : (∃ q ∈ C, q.1 < τ s) → Blind C c e (τ s, σ t)
  blind₂ : (∃ q ∈ C, q.1 < τ s) → Blind (Prod.swap '' C) e c (σ t, τ s)
  off₁ : ∃ᶠ r in 𝓝 t, b r ∉ range a
  off₂ : ∃ᶠ r in 𝓝 s, a r ∉ range b

def HasCell (D : ℝ) (a b : ℝ → ℂ) (s t δ : ℝ) : Prop := ∃ c e C V φ s₀ s₁ t₀ t₁ τ σ, Cell D a b s t δ c e C V φ s₀ s₁ t₀ t₁ τ σ

/-- A box gives a cell. -/
def LawCell (k : ℝ) : Prop :=
  ∀ a b : Passage, a.line → b.line → Below a.pos b.pos → a.offset - b.offset < 2 * lp k → ∀ s t, a.pos s = b.pos t → ∀ δ > 0,
    ∀ T : GatePair → Set HField, (∀ g, T g ⊆ fineTest k g ∩ {_h | g.height k = b.offset - a.offset}) →
      Box k T (a.project 0) (b.project 0) s t .left δ → HasCell (contactDimension k (a.offset - b.offset)) a.pos b.pos s t δ

/-- The dimension of the contacts. -/
def LawDim : Prop :=
  ∀ (D : ℝ) (a b : ℝ → ℂ), ProperLine a → ProperLine b → Below a b → (∀ s t, a s = b t → ∀ δ > 0, HasCell D a b s t δ) →
    ∀ I J : Set ℝ, IsOpen I → IsOpen J → (a '' I ∩ b '' J).Nonempty →
      dimH (Complex.exp '' (a '' I ∩ b '' J)) = ENNReal.ofReal D

/-- The contacts are not seen from above `a` or from below `b`. -/
def LawNull : Prop :=
  ∀ (D : ℝ) (a b : ℝ → ℂ), ProperLine a → ProperLine b → Below a b → (∀ s t, a s = b t → ∀ δ > 0, HasCell D a b s t δ) →
    ∀ (U : Region) (f : SphereMap), Extended f half U → (U ⊆ pt '' upSet a ∨ U ⊆ pt '' downSet b) →
      volume {x : ℝ | f (realPt x) ∈ pt '' (range a ∩ range b)} = 0

/-- **Step 5 from its pieces.** -/
theorem law_from {k : ℝ} (h1 : LawCell k) (h2 : LawDim) (h3 : LawNull) : Law k := by
  intro a b la lb hB hD hbox
  have ha : ProperLine a.pos := ⟨la.2.1, la.2.2.1, la.2.2.2.1, la.2.2.2.2⟩
  have hb : ProperLine b.pos := ⟨lb.2.1, lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2⟩
  have hc : ∀ s t, a.pos s = b.pos t → ∀ δ > 0, HasCell (contactDimension k (a.offset - b.offset)) a.pos b.pos s t δ :=
    fun s t hst δ hδ => by
      obtain ⟨T, hT, hB'⟩ := hbox s t hst δ hδ
      exact h1 a b la lb hB hD s t hst δ hδ T hT hB'
  have h4 := h3 _ _ _ ha hb hB hc
  refine ⟨fun U f hf hU => h4 U f hf ?_, fun U f hf hU => h4 U f hf ?_, fun h => absurd hD (not_lt.2 h),
    fun _ I J hI hJ hne => h2 _ _ _ ha hb hB hc I J hI hJ hne⟩
  · exact hU.imp id fun h => h.trans (image_mono hB.1)
  · exact hU.imp (fun h => h.trans (image_mono hB.2)) id

end IGBlueprint.Lib.N52_1Fin
