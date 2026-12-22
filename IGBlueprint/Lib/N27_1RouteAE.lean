import IGBlueprint.Lib.N27_1Route

/-! Node 27.1 (board draft, igc-c2): **the corridor positivity route with a.e.-measurable step
maps.**

The cap-step decoder is a Borel function only where the read charts are admissible (valid
prefixes). `positive_of_chain_ae` and `positive_of_corridor_ae` weaken the measurability of
`Φ₀`, `Φ n` in `positive_of_chain` / `Route.positive_of_corridor_coupled_state` to
a.e.-measurability under the **sum** of the two input laws (ray side and chordal side). They pass to
measurable modifications (`AEMeasurable.mk`), which still satisfy the chain identities a.s. on both
sides. So the step maps only need to be measurable on a set that is conull for both laws. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

section ChainAE

variable {Ω₁ Ω₂ Y Z : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- **Chain positivity with a.e.-measurable step maps** (under the sum of the two input laws). -/
theorem positive_of_chain_ae {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Ω₁ → Y} {F₂ : Ω₂ → Y}
    {X₁ : Ω₁ → ℕ → Z} {X₂ : Ω₂ → ℕ → Z} {Φ₀ : Y → Z} {Φ : ℕ → Y × Z → Z}
    (hF₁ : AEMeasurable F₁ P₁) (hF₂ : AEMeasurable F₂ P₂)
    (hΦ₀ : AEMeasurable Φ₀ (P₁.map F₁ + P₂.map F₂))
    (hX₁ : ∀ n, AEMeasurable (fun ω => X₁ ω n) P₁) (hX₂ : ∀ n, AEMeasurable (fun ω => X₂ ω n) P₂)
    (hΦ : ∀ n, AEMeasurable (Φ n)
      (P₁.map (fun ω => (F₁ ω, X₁ ω n)) + P₂.map (fun ω => (F₂ ω, X₂ ω n))))
    (h₁0 : ∀ᵐ ω ∂P₁, X₁ ω 0 = Φ₀ (F₁ ω)) (h₁s : ∀ n, ∀ᵐ ω ∂P₁, X₁ ω (n + 1) = Φ n (F₁ ω, X₁ ω n))
    (h₂0 : ∀ᵐ ω ∂P₂, X₂ ω 0 = Φ₀ (F₂ ω)) (h₂s : ∀ n, ∀ᵐ ω ∂P₂, X₂ ω (n + 1) = Φ n (F₂ ω, X₂ ω n))
    (hac : P₂.map F₂ ≪ P₁.map F₁) {B : Set (ℕ → Z)} (hB : MeasurableSet B)
    (hpos : 0 < P₂ (X₂ ⁻¹' B)) : Positive P₁ (X₁ ⁻¹' B) := by
  have e0 : ∀ᵐ y ∂(P₁.map F₁ + P₂.map F₂), Φ₀ y = hΦ₀.mk Φ₀ y := hΦ₀.ae_eq_mk
  rw [ae_add_measure_iff] at e0
  have es : ∀ n, (∀ᵐ ω ∂P₁, Φ n (F₁ ω, X₁ ω n) = (hΦ n).mk (Φ n) (F₁ ω, X₁ ω n)) ∧
      ∀ᵐ ω ∂P₂, Φ n (F₂ ω, X₂ ω n) = (hΦ n).mk (Φ n) (F₂ ω, X₂ ω n) := fun n => by
    have e : ∀ᵐ y ∂(P₁.map (fun ω => (F₁ ω, X₁ ω n)) + P₂.map (fun ω => (F₂ ω, X₂ ω n))),
        Φ n y = (hΦ n).mk (Φ n) y := (hΦ n).ae_eq_mk
    rw [ae_add_measure_iff] at e
    exact ⟨ae_of_ae_map (hF₁.prodMk (hX₁ n)) e.1, ae_of_ae_map (hF₂.prodMk (hX₂ n)) e.2⟩
  refine positive_of_chain hΦ₀.measurable_mk (fun n => (hΦ n).measurable_mk) hF₁ hF₂ ?_ ?_ ?_ ?_
    hac hB hpos
  · filter_upwards [h₁0, ae_of_ae_map hF₁ e0.1] with ω a b
    rw [a, b]
  · intro n
    filter_upwards [h₁s n, (es n).1] with ω a b
    rw [a, b]
  · filter_upwards [h₂0, ae_of_ae_map hF₂ e0.2] with ω a b
    rw [a, b]
  · intro n
    filter_upwards [h₂s n, (es n).2] with ω a b
    rw [a, b]

end ChainAE

/-- **The corridor positivity route with a.e.-measurable step maps** (as
`positive_of_corridor_coupled_state`). -/
theorem positive_of_corridor_ae {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {Z : Type}
    [MeasurableSpace Z]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Z} {Φ : ℕ → Fld C.obs × Z → Z} {X₁ : Ω → ℕ → Z}
    {X₂ : Stage × HField → ℕ → Z}
    (hΦ₀ : AEMeasurable Φ₀ (L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) +
      (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2)))
    (hX₁ : ∀ n, AEMeasurable (fun x => X₁ x n) L)
    (hX₂ : ∀ n, AEMeasurable (fun x => X₂ x n) (coupled k w))
    (hΦ : ∀ n, AEMeasurable (Φ n)
      (L.map (fun x => (coordField C.obs C.f C.a (chi k) (R x), X₁ x n)) +
      (coupled k w).map (fun x : Stage × HField => (restrictField C.obs x.2, X₂ x n))))
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂coupled k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Z)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.coupled_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain_ae hF₁.aemeasurable hF₂.aemeasurable hΦ₀ hX₁ hX₂ hΦ h10 h1s h20 h2s hac hB
    hpos

end IGBlueprint.Lib.N27_1
