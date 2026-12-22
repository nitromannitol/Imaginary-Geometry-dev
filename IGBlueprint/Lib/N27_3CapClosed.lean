import IGBlueprint.Lib.N27_3ArmOwn
import IGBlueprint.Lib.N27_3_CapReading

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! The cap reading of node 27.3 (part E), closed with the own arm lemma. -/

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem capReading (hk : flowing k) (hf : FlatTransition) (ho : OwnTests k) (hb : CollarTest)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) :
    ∃ 𝒯 : Set (Window × Set (Store d.U × HField)), 𝒯.Countable ∧
      (∀ t ∈ 𝒯, t.1 ≤ hWin ∧ IsConnected (points t.1) ∧ IsCompact (closure (points t.1)) ∧
        MeasurableSet t.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ),
            (∀ i, PreTrack H (fun w => K.m (R x, w)) (spot sw i)
              (Passage.ray d.U (z i) (γ x i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) →
            ∃ t ∈ 𝒯, NearSpots t.1 sw ρ' ∧
              (∀ i, MapsTo (p i) (Ioc ((c i).1 : ℝ) (e i)) (points t.1)) ∧
              (∀ᵐ H' ∂(armGate k sw θ j).steps.law, (R x, H') ∈ t.2) ∧
              ∀ H', (R x, H') ∈ t.2 →
                restrictField t.1 H' = coordField t.1 (fun w => K.m (R x, w))
                  (fun w => K.arg (R x, w)) (chi k) (restrictField V (h x)) →
                (initialArc (p 0) ((c 0).1 : ℝ) (e 0)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).x
                      (armGate k sw θ j).α H') ∧
                  (initialArc (p 1) ((c 1).1 : ℝ) (e 1)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).y
                      (armGate k sw θ j).β H') :=
  capReading_of_ownArm hk ho d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw pole hpole K j
    (own_arm hk hf d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw pole hpole K j)

end IGBlueprint.Lib.N27_3
