import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N78_1SideSame

/-! Root of the uniqueness of the turn of a chamber (w3). The words are in HeldMean. Proved here: two arguments of one
derivative differ by a constant multiple of `2π`, the assembly, and the uniqueness of the turn read on the bank. Open,
geometry of the chamber and of the side domain:
* `side_lower`: only the lower lift can carry an arc of the positive side (orientation of the chamber chart).
* `side_same`: the direction `α ∘ Φ⁻¹` is one function on the chamber (the side domain has one end at infinity, so
  two charts differ by `z ↦ a z + b`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- A chamber at the outer edge has its turn from the side chart. -/
theorem chartTurn_terminal (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) (hE : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ τ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  sorry

theorem pocketTurn_exists (I : AnnularCut) (hI : I.marked) (A : Curve) (hA : HeldPath I A false)
    (right : Bool) (D : Chamber) (hD : Pocket I A right D) : ∃ τ, PocketTurn I D τ := by
  sorry


theorem lift_sub_const {g : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : Lift QuantumZipper.H g τ)
    (h' : Lift QuantumZipper.H g τ') : ∃ k : ℤ, ∀ ζ ∈ QuantumZipper.H, τ' ζ = τ ζ + k * (2 * π) := by
  have hH : IsPreconnected QuantumZipper.H :=
    (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  set f : ℂ → ℝ := fun ζ => (τ' ζ - τ ζ) / (2 * π) with hf
  have hfc : ContinuousOn f QuantumZipper.H := (h'.1.sub h.1).div_const _
  have hint : ∀ ζ ∈ QuantumZipper.H, ∃ n : ℤ, f ζ = n := by
    intro ζ hζ
    obtain ⟨hne, e⟩ := h.2 ζ hζ
    obtain ⟨-, e'⟩ := h'.2 ζ hζ
    have hc : cis (τ' ζ) = cis (τ ζ) := by
      have hn : (‖deriv g ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      exact mul_left_cancel₀ hn (e'.symm.trans e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [hf]
    field_simp
    linarith
  have h0 : Complex.I ∈ QuantumZipper.H := by
    show (0 : ℝ) < Complex.I.im
    simp
  obtain ⟨k, hk⟩ := hint _ h0
  refine ⟨k, fun ζ hζ => ?_⟩
  obtain ⟨n, hn⟩ := hint ζ hζ
  have : n = k := by
    by_contra hne
    have hmid : ∀ a b : ℤ, a < b → ∀ z ∈ QuantumZipper.H, ∀ w ∈ QuantumZipper.H,
        f z = a → f w = b → False := by
      intro a b hab z hz w hw ha hb
      have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      have hm : (a : ℝ) + 1 / 2 ∈ Icc (f z) (f w) := by
        rw [ha, hb]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, hfu⟩ := hH.intermediate_value hz hw hfc hm
      obtain ⟨c, hc⟩ := hint u hu
      have h2 : (2 * c : ℝ) = 2 * a + 1 := by rw [← hc, hfu]; ring
      have h3 : 2 * c = 2 * a + 1 := by exact_mod_cast h2
      omega
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hmid n k hl ζ hζ _ h0 hn hk
    · exact hmid k n hl _ h0 ζ hζ hk hn
  have h2 : (τ' ζ - τ ζ) / (2 * π) = k := by
    rw [← this]
    exact hn
  have h3 := (div_eq_iff (by positivity : (2 * π : ℝ) ≠ 0)).1 h2
  linarith

section
variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

/- Proved by group L's module N78_MxsEnd (their 3d15909e); it comes through their own push to main. -/
theorem side_lower (E : Curve) (hE : E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) (x : ℝ)
    (hx : 0 < x) (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) : E = (I.pieces A second).1 := by
  sorry

theorem turn_unique (τ τ' : ℂ → ℝ)
    (h : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)
    (h' : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ') : EqOn τ τ' QuantumZipper.H := by
  obtain ⟨hτ, E, hE, ⟨x, hx, harc⟩, Φ, α, hS, hall⟩ := h
  obtain ⟨hτ', E', hE', ⟨x', hx', harc'⟩, Φ', α', hS', hall'⟩ := h'
  obtain rfl := side_lower I hI A second hA D hD E hE x hx harc
  obtain rfl := side_lower I hI A second hA D hD E' hE' x' hx' harc'
  obtain ⟨k, hk⟩ := lift_sub_const hτ hτ'
  have h1 := hall x hx harc
  have h1' := hall' x hx harc
  have h2 : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (x : ℂ),
      τ' ζ - α' (invFunOn Φ' QuantumZipper.H (localCoord D.chart ζ)) -
        (τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ))) = k * (2 * π) := by
    refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
    rw [hk ζ hζ, side_same I hI A second hA D hD Φ Φ' α α' hS hS' ζ hζ]
    ring
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  have h3 := (h1'.sub h1).congr' h2
  have h4 : (k : ℝ) * (2 * π) = 0 - 0 := tendsto_nhds_unique tendsto_const_nhds h3
  intro ζ hζ
  rw [hk ζ hζ, h4]
  ring

end

theorem pocketTurn_unique (I : AnnularCut) (D : Chamber) (τ τ' : ℂ → ℝ) (h : PocketTurn I D τ)
    (h' : PocketTurn I D τ') : EqOn τ τ' QuantumZipper.H := by
  obtain ⟨hτ, ⟨x, hx, harc⟩, hall⟩ := h
  obtain ⟨hτ', -, hall'⟩ := h'
  obtain ⟨k, hk⟩ := lift_sub_const hτ hτ'
  have h2 : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (x : ℂ), τ' ζ - τ ζ = k * (2 * π) := by
    refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
    rw [hk ζ hζ]
    ring
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  have h3 := ((hall' x hx harc).sub (hall x hx harc)).congr' h2
  have h4 : (k : ℝ) * (2 * π) = -(π / 2) - -(π / 2) := tendsto_nhds_unique tendsto_const_nhds h3
  intro ζ hζ
  rw [hk ζ hζ, h4]
  ring

theorem heldTurn_unique (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) (τ τ' : ℂ → ℝ)
    (h : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)
    (h' : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ') : EqOn τ τ' QuantumZipper.H := by
  rcases h with h | ⟨hn, h⟩ <;> rcases h' with h' | ⟨hn', h'⟩
  · exact turn_unique I hI A second hA D hD τ τ' h h'
  · exact (hn' h.sideReached).elim
  · exact (hn h'.sideReached).elim
  · exact pocketTurn_unique I D τ τ' h h'

end IGBlueprint.E3
