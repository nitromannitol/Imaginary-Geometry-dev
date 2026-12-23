import IGBlueprint.Lib.N72_4FinVieSmp

/-!
# Node 72.4, the wall seen as a chord: the typical fields

`exists_typ`: a typical set of fields for which each finite part of the two lines of a gate pair is seen in a window with the field of the pocket (`ChdPane`).
`one_height`: for a full family the field of a sample of `Word.one .left 0 h` has the height `fh k h` on the negative line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N52_1Fin (Ride)
open IGBlueprint.Lib.N62_8Fin (Reads)

theorem cum_one {l x : ℝ} (hx : 0 < x) : (Word.one .left 0 l).cum .left x = l := by
  simp only [Word.cum, Word.one, Word.atSide, Side.select]
  show ∑ i : Fin 1, _ = l
  rw [Fin.sum_univ_one]
  simp [hx.le]

/-- **A full family whose samples of the chord word have the flat height on the left.** -/
theorem one_height {k : ℝ} (hk : 0 < k) : ∃ S : TestFamily, Full k S ∧ ∀ (h : ℝ) (c : Curve) (F : HField), (Word.one .left 0 h, c, F) ∈ S →
    boundaryValue F (Iio 0) (fh k h) := by
  obtain ⟨S, ⟨h1, h2, h3⟩, h4⟩ := N62_8Fin.exists_read_carrier hk
  refine ⟨S, ⟨h1, h3⟩, fun h c F hp => ?_⟩
  have h5 := h4 _ hp .left (Iio 0) h ⟨isOpen_Iio, isConnected_Iio, fun x hx => by simpa [Side.ray, Side.sign] using hx,
    fun x hx => cum_one (abs_pos.2 (ne_of_lt hx))⟩
  have e : Side.left.sign * lam k * (1 + h) = fh k h := by unfold fh; simp [Side.sign]
  rwa [e] at h5

/-- What the windows say about one field, for one gate pair. -/
def Seen4 (k : ℝ) (U : TestFamily) (g : GatePair) (G : HField) : Prop := ∀ s t, (g.first k G).gateArc s → (g.second k G).gateArc t →
  ∃ (O : Set ℂ) (Γ Δ : ℝ≥0 → ℂ) (τ σ : ℝ → ℝ≥0), IsOpen O ∧ ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k G) Γ τ s₁ ∧ Ride g.y (g.second k G) Δ σ t₁ ∧
    (∀ u ∈ Ioc 0 s, (g.first k G).pos u ∈ O) ∧ (∀ u ∈ Ioc 0 t, (g.second k G).pos u ∈ O) ∧
    ((∃ s t, Γ s = Δ t) → ∃ s₀ t₀, ChdPane k (g.height k / lam k - 2) U g.β g.y O G Γ Δ s₀ t₀)

/-- **The typical fields.** -/
theorem exists_typ {k : ℝ} (hk : flowing k) {U : TestFamily} (hU : Full k U) : ∃ T' : GatePair → Set HField, Typical k T' ∧
    ∀ g G, g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → G ∈ T' g → Seen4 k U g G := by
  refine ⟨fun g => {G | g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → Seen4 k U g G}, fun g _ => ?_, fun g G h1 h2 h3 => h3 h1 h2⟩
  by_cases h1 : g.ordered k .right
  swap
  · exact Eventually.of_forall fun G h => absurd h h1
  by_cases h2 : g.height k / lam k - 2 < k/2 - 2
  swap
  · exact Eventually.of_forall fun G _ h => absurd h h2
  have e : N27_4Fin.gateM g k .right = g.height k / lam k - 2 := by unfold N27_4Fin.gateM; simp [Side.sign]
  obtain ⟨V, Γ, Δ, hV, hae⟩ := exists_chd_looks hk hU h1 (by rw [e]; exact h2)
  filter_upwards [hae] with G hG _ _ s t hs ht
  obtain ⟨j, τ, σ, s₁, h3, t₁, h4, h5, h6, h7, h8, h9⟩ := hG s t hs ht
  rw [e] at h9
  exact ⟨V j, Γ j G, Δ j G, τ, σ, hV j, s₁, h3, t₁, h4, h5, h6, h7, h8, h9⟩

end IGBlueprint.Lib.N72_4Fin.Mg
