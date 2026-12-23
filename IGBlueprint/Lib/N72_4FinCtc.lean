import IGBlueprint.Lib.N72_4FinBxC
import IGBlueprint.Lib.N52_1FinHeiTop
import IGBlueprint.Lib.N52_1FinSor

/-!
# Node 72.4, `SeenStep`: the contact of two lifted lines is seen by a gate pair

`contact_box`: at a contact of two sheets with different offsets there are small gate pairs whose first line is the sheet with the lower offset and whose
second line is the other sheet, on the right side of the first one; the height is the difference of the offsets (the heights and the order of 52.1).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N52_1Fin (Rail)
open IGBlueprint.Lib.N27_5Fin (GateFacts GoodLine)

/-- The pair with its lines exchanged. -/
def flipP (g : GatePair) : GatePair := ⟨g.steps, g.y, g.x, g.β, g.α⟩

theorem flip_valid {g : GatePair} {k : ℝ} (h : g.valid k) : (flipP g).valid k := ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩

theorem flip_height (g : GatePair) (k : ℝ) : (flipP g).height k = -g.height k := by
  show (g.β - g.α) * chi k = -((g.α - g.β) * chi k); ring

theorem flip_ordered {g : GatePair} {k : ℝ} (h : g.ordered k .left) : (flipP g).ordered k .right := by
  refine ⟨flip_valid h.1, ?_, ?_⟩
  · have h1 : 0 < (-1 : ℝ) * (g.y - g.x) := h.2.1
    show 0 < (1 : ℝ) * (g.x - g.y); linarith
  · have h1 : 0 < (-1 : ℝ) * g.height k := h.2.2
    rw [flip_height]; show 0 < (1 : ℝ) * _; linarith

theorem flip_typical {k : ℝ} {T : GatePair → Set HField} (hT : Typical k T) : Typical k fun g => T (flipP g) :=
  fun g hg => hT (flipP g) (flip_valid hg)

/-- A small gate pair with the field `h`: the first line is a piece of `b`, the second line a piece of `a`, on the right side. -/
def Seen (k : ℝ) (T : GatePair → Set HField) {O : Window} (h : Fld O) (b a : Passage) (t s d δ : ℝ) : Prop :=
  d < 2 * lam k - π * chi k ∧ ∃ (g : GatePair) (G : HField) (C : GateChart) (t₀ t₁ s₀ s₁ : ℝ) (τ σ : ℝ → ℝ),
    g.ordered k .right ∧ g.height k = d ∧ G ∈ T g ∧ GoodLine (g.first k G) g.x ∧ GoodLine (g.second k G) g.y ∧ C.good O ∧
      coordField C.cap C.map C.arg (chi k) h = restrictField C.cap G ∧
      t - δ < t₀ ∧ t₀ < t ∧ t < t₁ ∧ t₁ < t + δ ∧ s - δ < s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ < s + δ ∧
      Rail C b (g.first k G) τ t₀ t₁ ∧ Rail C a (g.second k G) σ s₀ s₁

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}

/-- **The contact of two lifted lines.** -/
theorem contact_box (hp : p.good) (hq : p.q < 4) (hg : conicPair p P θ h γ) (T : GatePair → Set HField) (hT : Typical p.q T) :
    ∀ᵐ x ∂P, ∀ (i j : ℤ), θ 0 * p.σ + i * p.r < θ 1 * p.σ + j * p.r → ∀ s t : ℝ,
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      let A := a.project 0
      let B := b.project 0
      a.pos s = b.pos t → ∃ bN : Fin 2 × ℤ, A.pos s ∈ points (sheetWin bN.1) ∧
        (sheetAt bN.1 bN.2).marked (Background.plane p.r).U (γ x 0) s i ∧
        ∀ δ > 0, Seen p.q T ((sheetAt bN.1 bN.2).field (sheetWin bN.1) p (h x)) B A t s (a.offset - b.offset) δ := by
  filter_upwards [boxesF hp hq hg _ (flip_typical hT), N52_1Fin.sorted hp hq P θ h γ hg] with x x1 x2 i j hij s t a b A B hst
  obtain ⟨la, lb, hB⟩ := x2 i j hij
  have hoff : 0 < a.offset - b.offset := by
    show 0 < (-θ 0 * p.σ - i * p.r) - (-θ 1 * p.σ - j * p.r)
    linarith
  have hH := N52_1Fin.heights p.q a b la lb rfl rfl hB s t hst
  obtain ⟨bN, k1, k2, -, hr, hbox⟩ := x1 i j s t hst
  refine ⟨bN, k1, k2, fun δ hδ => ?_⟩
  have hnot : ¬ A.sameIn B s t := fun h6 => hoff.ne' (sub_eq_zero.2 (hH.1 (hr.1 h6).1))
  obtain ⟨-, ⟨e, d, hsg⟩, hr2, -⟩ := hr.2.1 hnot
  obtain ⟨rfl, rfl⟩ := hH.2 e d hsg
  obtain ⟨c0, -, -, -, c5⟩ := hr2 _ _ hsg
  have e1 : Side.sign .left * (b.offset - a.offset) = a.offset - b.offset := by
    show -1 * _ = _; ring
  rw [e1] at c5
  have hup : a.offset - b.offset < 2 * lam p.q - π * chi p.q := e1 ▸ c0.2
  obtain ⟨g, G, C, s₀, s₁, t₀, t₁, σ, τ, h1, h2, h3, h4, h5, a1, a2, a3, a4, b1, b2, b3, b4, R, R', hs⟩ :=
    hbox hnot .left (c5.1 hoff).1 (c5.1 hoff).2 δ hδ
  have h6 : g.height p.q = b.offset - a.offset := (hH.2 _ _ hs).2
  exact ⟨hup, flipP g, G, C, t₀, t₁, s₀, s₁, τ, σ, flip_ordered h1, by rw [flip_height, h6]; ring, h2, h3.line₂, h3.line₁, h4, h5,
    b1, b2, b3, b4, a1, a2, a3, a4, R', R⟩

end IGBlueprint.Lib.N72_4Fin
