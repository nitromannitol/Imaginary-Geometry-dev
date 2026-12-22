import IGBlueprint.Lib.N28_2FinPerPull
import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2P7Def

/-!
# Node 28.2, persistence: two ordinary rays seen in the reference gate

`GateNice`: all facts of one sample of the reference gate which are used for the landing of ordinary rays. `Seen`: two
cut rays seen through one chart `Φ` in the reference gate with the second root on the side `e`. `SeenAll`: almost surely
every frame of two ordinary rays is seen from both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Lead GateFacts regions)
open IGBlueprint.Lib.N28_2Fin (ratC)

/-- **The facts of one sample of the reference gate**, for the family `E D` of domains and the base points `u i`. -/
structure GateNice (𝒩 : Set Nest) (k α β : ℝ) (e : Side) (E : Set ℂ → Set ℂ) (u : ℚ × ℚ → ℂ) (h : HField) : Prop where
  facts : GateFacts k (gateOf k 0 e.sign α β) h
  /-- Near an interior point the closed first line is a compact piece of the line. -/
  near : ∀ s ∈ Ioo (0 : ℝ) 1, ((gateOf k 0 e.sign α β).first k h).pos s ∈ H → ∀ S ∈ Ioo s 1,
    ∀ᶠ z in 𝓝 (((gateOf k 0 e.sign α β).first k h).pos s), z ∈ ((gateOf k 0 e.sign α β).first k h).earlier 1 →
      ∃ r ∈ Ioo (0 : ℝ) S, ((gateOf k 0 e.sign α β).first k h).pos r = z
  /-- From `N28_2P7.GateFirst`. -/
  first : let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, a.pos t = b.pos τ →
      (∃ S ∈ Ioo t 1, ∀ v ∈ Ico 0 τ, ∀ s ∈ Icc 0 S, a.pos s ≠ b.pos v) →
      (∃ f : Flattening, f.straight a t ∧ f.fromSide e b τ) →
      ∀ (D : Set ℂ) (w : ℂ) (N : Nest) (E' : Side) (χ : ℂ → ℂ), IsOpen D → D ⊆ H → N.valid →
        Lands D (a.earlier 1 ∪ b.earlier τ) w N E' b.pos τ χ →
          (gateOf k 0 e.sign α β).ordered k e ∧ E' = e.opp
  /-- From `GateSide`. -/
  side : (gateOf k 0 e.sign α β).ordered k e →
    let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
      ∀ (D : Set ℂ) (w : ℂ) (N : Nest) (E' : Side) (χ : ℂ → ℂ), IsOpen D → D ⊆ H → N.valid →
        Lands D (a.earlier 1 ∪ b.earlier τ) w N E' b.pos τ χ → E' = e.opp
  /-- From `GateLand`. -/
  land : (gateOf k 0 e.sign α β).ordered k e → ∀ D ∈ regions, ∀ N ∈ 𝒩, ∀ i : ℚ × ℚ,
    let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
      ∀ (χ : ℂ → ℂ) (ω : ℂ → ℝ), Lands (E D) (a.earlier 1 ∪ b.earlier τ) (u i) N e.opp b.pos τ χ →
        Lift H χ ω → ∃ τ' ∈ Ioo (0 : ℝ) 1, LandRead k N e.opp χ ω h b.pos τ τ'
  /-- From `GateAhead`. -/
  ahead : ∀ D ∈ regions, ∀ N ∈ 𝒩, ∀ i : ℚ × ℚ,
    let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, a.pos t = b.pos τ →
      (∃ S ∈ Ioo t 1, ∀ v ∈ Ico 0 τ, ∀ s ∈ Icc 0 S, a.pos s ≠ b.pos v) →
      (∃ f : Flattening, f.straight a t ∧ f.fromSide e b τ) →
      ∀ (E' : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ),
        Ahead (E D) (a.earlier 1 ∪ b.earlier τ) (u i) N E' b.pos τ χ a.pos t → Lift H χ ω →
        Banked k N E' χ ω h → Lands (E D) (a.earlier 1 ∪ b.earlier τ) (u i) N E' b.pos τ χ

/-- **Two cut passages seen through one chart `Φ` in the reference gate**, with the second root on the side `e`: for
every compact subset of the half-plane there is a sample of a gate whose field is the field of the rays near it. -/
structure Seen (𝒩 : Set Nest) (k : ℝ) {U : Window} (h : Fld U) (a c : Passage) (e : Side) (s₀ s₁ t₀ t₁ : ℝ)
    (Φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ H
  inj : InjOn Φ H
  isOpen : IsOpen (Φ '' H)
  maps : MapsTo Φ H (points U)
  arc : a.pos '' Ioc s₀ s₁ ⊆ Φ '' H
  arc' : c.pos '' Ioc t₀ t₁ ⊆ Φ '' H
  read : ∀ L ⊆ H, IsCompact L → ∃ (α β : ℝ) (C : GateChart) (h₀ : HField) (τ₀ τ₁ : ℝ → ℝ) (m n : ℤ),
    C.map = Φ ∧ L ⊆ points C.cap ∧ points C.cap ⊆ H ∧ Lift H C.map C.arg ∧ IsChart C.map C.turn ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap h₀ ∧
    Lead k C a ((gateOf k 0 e.sign α β).first k h₀) τ₀ s₀ s₁ m ∧
    Lead k C c ((gateOf k 0 e.sign α β).second k h₀) τ₁ t₀ t₁ n ∧
    GateNice 𝒩 k α β e (pre Φ) (fun i => back Φ (ratC i)) h₀

/-- **Almost surely every frame of two ordinary rays is seen in the reference gate from both sides.** -/
def SeenAll (k : ℝ) : Prop :=
  ∀ 𝒩 : Set Nest, 𝒩.Countable → (∀ N ∈ 𝒩, N.valid) →
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), N27_3K1.Dom U m → OrdinaryFamily (.proper U m) k P z θ h γ →
    ∀ᵐ x ∂P, let a := Passage.ray U (z 0) (γ x 0) k (θ 0); let c := Passage.ray U (z 1) (γ x 1) k (θ 1)
      ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → closure D₀ ⊆ points U → ∀ s₀ s₁ t₀ t₁ : ℚ, Frm D₀ a c s₀ s₁ t₀ t₁ →
        ∀ e : Side, ∃ Φ, Seen 𝒩 k (h x) a c e s₀ s₁ t₀ t₁ Φ

end IGBlueprint.Lib.N28_2FinPer
