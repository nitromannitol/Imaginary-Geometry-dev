import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1CommonReader

/-! Node 27.1 (board draft, igc-c2): **the corridor positivity route from cross-side fibre
uniqueness.**

`positive_of_corridor_reader` replaces the step maps `Φ₀`, `Φ n` of
`positive_of_corridor_coupled_state` by **measurable fibre-unique supports**:
* a measurable set `S₀` of (observed field, initial state);
* for each `n`, a measurable set `S n` of ((observed field, state `n`), state `n + 1`).
On each, the later coordinate is a function of the earlier one, and both the ray law and the
chordal law put their pairs a.s. in it. The common Borel step maps then come from
`CommonReader.common_reader`. Both the field space (`LQGMetric` `standardBorelSpace_distOn`) and the
state space are standard Borel.

So the cap decoder is needed only to prove **fibre uniqueness** (the next state is a function of
the observed field and the state). It need not be measurable. This is the exact (G2) content
left for h1s/h2s. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RouteReader

/-- A standard Borel space has measurable equality. -/
theorem measurableEq_of_standardBorel (α : Type) [MeasurableSpace α] [StandardBorelSpace α] :
    MeasurableEq α := by
  letI := upgradeStandardBorel α
  infer_instance

/-- **The corridor positivity route from measurable fibre-unique supports.** -/
theorem positive_of_corridor_reader {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {L : Measure Ω} [IsFiniteMeasure L] {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V}
    (hR : Measurable R) (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m)
    {C : Corridor} {w : Word} [IsFiniteMeasure (coupled k w)] (hfits : C.fits V)
    (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {X₁ : Ω → ℕ → Z} {X₂ : Stage × HField → ℕ → Z}
    (hX₁ : ∀ n, Measurable fun x => X₁ x n) (hX₂ : ∀ n, Measurable fun x => X₂ x n)
    {S₀ : Set (Fld C.obs × Z)} (hS₀ : MeasurableSet S₀)
    (hU₀ : ∀ z ∈ S₀, ∀ z' ∈ S₀, z.1 = z'.1 → z.2 = z'.2)
    (h10 : ∀ᵐ x ∂L, (coordField C.obs C.f C.a (chi k) (R x), X₁ x 0) ∈ S₀)
    (h20 : ∀ᵐ x ∂coupled k w, (restrictField C.obs x.2, X₂ x 0) ∈ S₀)
    {S : ℕ → Set ((Fld C.obs × Z) × Z)} (hS : ∀ n, MeasurableSet (S n))
    (hU : ∀ n, ∀ z ∈ S n, ∀ z' ∈ S n, z.1 = z'.1 → z.2 = z'.2)
    (h1s : ∀ n, ∀ᵐ x ∂L,
      ((coordField C.obs C.f C.a (chi k) (R x), X₁ x n), X₁ x (n + 1)) ∈ S n)
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, ((restrictField C.obs x.2, X₂ x n), X₂ x (n + 1)) ∈ S n)
    {B : Set (ℕ → Z)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  haveI : Nonempty (Fld C.obs) := ⟨0⟩
  haveI : MeasurableEq (Fld C.obs) := measurableEq_of_standardBorel _
  letI : StandardBorelSpace (Fld C.obs × Z) := StandardBorelSpace.prod
  haveI : MeasurableEq (Fld C.obs × Z) := measurableEq_of_standardBorel _
  obtain ⟨g₀, hg₀, e₁0, e₂0⟩ := CommonReader.common_reader hF₁ (hX₁ 0) hF₂ (hX₂ 0) hS₀ h10 h20 hU₀
  have hex : ∀ n, ∃ g : Fld C.obs × Z → Z, Measurable g ∧
      (∀ᵐ x ∂L, g (coordField C.obs C.f C.a (chi k) (R x), X₁ x n) = X₁ x (n + 1)) ∧
      ∀ᵐ x ∂coupled k w, g (restrictField C.obs x.2, X₂ x n) = X₂ x (n + 1) := fun n =>
    CommonReader.common_reader (hF₁.prodMk (hX₁ n)) (hX₁ (n + 1)) (hF₂.prodMk (hX₂ n))
      (hX₂ (n + 1)) (hS n) (h1s n) (h2s n) (hU n)
  choose g hg e₁s e₂s using hex
  exact positive_of_corridor_coupled_state hk hR hlaw hharm hfits hw hmatch hcoord hg₀ hg
    (e₁0.mono fun _ h => h.symm) (fun n => (e₁s n).mono fun _ h => h.symm)
    (e₂0.mono fun _ h => h.symm) (fun n => (e₂s n).mono fun _ h => h.symm) hB hpos

end RouteReader

end IGBlueprint.Lib.N27_1
